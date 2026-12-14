use crate::token::Keyword;
use crate::token::LitKind;
use crate::token::Operator;
use crate::token::Token;
use crate::Error;
use crate::LexicalToken;

use std::fs;
use std::path::Path;
use std::path::PathBuf;
use std::str::FromStr;

use anyhow::Result;
use unic_ucd_category::GeneralCategory;

#[derive(Default)]
pub struct Scanner {
    pos: usize,      // Unicode scalar offset used by the AST
    byte_pos: usize, // UTF-8 offset used to slice the source
    semicolon: bool,
    lines: Vec<usize>, // Line starts in character offsets, beginning with line 2
    source: String,
    path: PathBuf,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Checkpoint {
    pos: usize,
    byte_pos: usize,
    semicolon: bool,
    lines: usize,
}

impl Scanner {
    pub(crate) fn from<S: AsRef<str>>(s: S) -> Self {
        Self {
            path: "<input>".into(),
            source: s.as_ref().to_owned(),
            ..Default::default()
        }
    }

    pub(crate) fn from_file<P: AsRef<Path>>(path: P) -> Result<Self> {
        let mut source = fs::read_to_string(&path)?;
        if source.starts_with('\u{feff}') {
            source.remove(0);
        }
        Ok(Self {
            path: path.as_ref().into(),
            source,
            ..Default::default()
        })
    }

    pub(crate) fn path(&self) -> PathBuf {
        self.path.clone()
    }

    pub(crate) fn position(&self) -> usize {
        self.pos
    }

    pub(crate) fn byte_position(&self) -> usize {
        self.byte_pos
    }

    fn remaining(&self) -> &str {
        &self.source[self.byte_pos..]
    }

    pub(crate) fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            pos: self.pos,
            byte_pos: self.byte_pos,
            semicolon: self.semicolon,
            lines: self.lines.len(),
        }
    }

    pub(crate) fn restore(&mut self, saved: Checkpoint) {
        self.pos = saved.pos;
        self.byte_pos = saved.byte_pos;
        self.semicolon = saved.semicolon;
        self.lines.truncate(saved.lines);
    }

    pub(crate) fn line_info(&self, pos: usize) -> (usize, usize) {
        if let Some(&start) = self.lines.last() {
            if pos >= start {
                return (self.lines.len() + 1, pos - start);
            }
        }
        match self.lines.binary_search(&pos) {
            Ok(index) => (index + 2, 0),
            Err(0) => (1, pos),
            Err(index) => {
                let start_at = self.lines[index - 1];
                (index + 1, pos - start_at)
            }
        }
    }

    fn add_line(&mut self, line_start: usize) {
        self.lines.push(line_start);
    }

    fn error<S: AsRef<str>>(&self, reason: S) -> anyhow::Error {
        self.error_at(self.pos, reason)
    }

    #[cold]
    fn error_at<S: AsRef<str>>(&self, pos: usize, reason: S) -> anyhow::Error {
        Error::Else {
            path: self.path(),
            location: self.line_info(pos),
            reason: reason.as_ref().into(),
        }
        .into()
    }

    #[rustfmt::skip]
    fn try_insert_semicolon(tok: &Token) -> bool {
        matches!(
            tok,
            | &Token::Literal(..)
            | &Token::Operator(Operator::Inc)
            | &Token::Operator(Operator::Dec)
            | &Token::Operator(Operator::ParenRight)
            | &Token::Operator(Operator::BraceRight)
            | &Token::Operator(Operator::BarackRight)
            | &Token::Keyword(Keyword::Break)
            | &Token::Keyword(Keyword::Return)
            | &Token::Keyword(Keyword::Continue)
            | &Token::Keyword(Keyword::FallThrough)
        )
    }

    fn line_ended(&self) -> bool {
        let mut chars = self.remaining().chars().peekable();
        loop {
            match chars.next() {
                None | Some('\n') => return true,
                Some(c) if c.is_whitespace() => continue,
                Some('/') => match chars.next() {
                    Some('/') => return true,
                    Some('*') => loop {
                        match chars.next() {
                            None | Some('\n') => return true,
                            Some('*') if chars.next_if_eq(&'/').is_some() => break,
                            _ => continue,
                        }
                    },
                    _ => return false,
                },
                _ => return false,
            }
        }
    }

    fn skip_whitespace(&mut self) {
        while let Some(ch) = self.remaining().chars().next() {
            if !ch.is_whitespace() {
                break;
            }
            self.byte_pos += ch.len_utf8();
            self.pos += 1;
            if ch == '\n' {
                self.add_line(self.pos);
            }
        }
    }

    pub(crate) fn next_token(&mut self) -> Result<Option<(usize, Token)>> {
        if self.semicolon && self.line_ended() {
            self.semicolon = false;
            return Ok(Some((self.pos, Token::Operator(Operator::SemiColon))));
        }

        self.skip_whitespace();
        if self.byte_pos == self.source.len() {
            return Ok(None);
        }

        let start = self.pos;
        let (tok, bytes) = self.scan_token()?;
        self.byte_pos += bytes;
        match &tok {
            Token::Comment(text) if text.starts_with("/*") => self.advance_multiline(text),
            Token::Literal(LitKind::String, text) if text.starts_with('`') => {
                self.advance_multiline(text);
            }
            Token::Comment(text)
            | Token::Literal(LitKind::Ident | LitKind::String | LitKind::Char, text) => {
                self.pos += text.chars().count();
            }
            _ => self.pos += bytes,
        }
        self.semicolon = Self::try_insert_semicolon(&tok);
        Ok(Some((start, tok)))
    }

    fn advance_multiline(&mut self, text: &str) {
        for line in text.split_inclusive('\n') {
            self.pos += line.chars().count();
            if line.ends_with('\n') {
                self.add_line(self.pos);
            }
        }
    }

    pub(crate) fn tokenize(mut self) -> Result<Vec<LexicalToken>> {
        let mut tokens = Vec::new();
        while let Some((start, token)) = self.next_token()? {
            let end = self.position();
            if start < end {
                tokens.push(LexicalToken { start, end, token });
            }
        }
        Ok(tokens)
    }

    /// Scan one token and return its length in bytes.
    fn scan_token(&self) -> Result<(Token, usize)> {
        let source = self.remaining();
        let bytes = source.as_bytes();
        let first = source.chars().next().unwrap();
        let (kind, len) = match first {
            '0'..='9' => return self.scan_lit_number(),
            '.' if matches!(bytes.get(1), Some(b'0'..=b'9')) => return self.scan_lit_number(),
            '\'' => (LitKind::Char, self.scan_lit_rune()?),
            '"' | '`' => (LitKind::String, self.scan_lit_string()?),
            '/' if source.starts_with("//") => {
                let len = memchr::memchr(b'\n', bytes).unwrap_or(bytes.len());
                return Ok((Token::Comment(source[..len].to_owned()), len));
            }
            '/' if source.starts_with("/*") => {
                let len = self.scan_general_comment()?;
                return Ok((Token::Comment(source[..len].to_owned()), len));
            }
            ch if is_letter(ch) => {
                let mut len = ch.len_utf8();
                for c in source[len..].chars() {
                    if !is_letter(c) && !is_unicode_digit(c) {
                        break;
                    }
                    len += c.len_utf8();
                }
                if let Ok(word) = Keyword::from_str(&source[..len]) {
                    return Ok((Token::Keyword(word), len));
                }
                (LitKind::Ident, len)
            }
            _ => {
                // Only operators made of ASCII bytes can match. A candidate
                // ending in the middle of a UTF-8 character is skipped.
                let max = match first {
                    '<' | '>' | '&' | '.' => 3,
                    '+' | '-' | '*' | '/' | '%' | '|' | '^' | '=' | '!' | ':' => 2,
                    _ => 1,
                };
                for n in (1..=max).rev() {
                    if let Some(s) = source.get(..n) {
                        if let Ok(op) = Operator::from_str(s) {
                            return Ok((op.into(), n));
                        }
                    }
                }
                return Err(self.error(format!("unresolved character {first:?}")));
            }
        };
        Ok((Token::Literal(kind, source[..len].to_owned()), len))
    }

    fn scan_general_comment(&self) -> Result<usize> {
        self.remaining()[2..]
            .find("*/")
            .map(|i| i + 4)
            .ok_or_else(|| self.error("comment no termination '*/'"))
    }

    // Validate an escape without decoding or copying its source spelling.
    fn scan_escape(&self, source: &str, quote: char) -> Result<usize> {
        let mut chars = source[1..].chars();
        let next = chars
            .next()
            .ok_or_else(|| self.error("literal not terminated"))?;
        let (radix, count, mut value) = match next {
            'x' => (16, 2, 0),
            'u' => (16, 4, 0),
            'U' => (16, 8, 0),
            '0'..='7' => (8, 2, next as u32 - '0' as u32),
            ch if is_escaped_char(ch, quote) => return Ok(2),
            _ => return Err(self.error("unknown escape sequence")),
        };
        for _ in 0..count {
            let ch = chars
                .next()
                .ok_or_else(|| self.error("literal not terminated"))?;
            let digit = ch
                .to_digit(radix)
                .ok_or_else(|| self.error("illegal rune literal"))?;
            value = value * radix + digit;
        }
        if radix == 8 && value > u8::MAX.into() {
            return Err(self.error("octal escape value exceeds 255"));
        }
        char::from_u32(value).ok_or_else(|| self.error("invalid Unicode code point"))?;
        Ok(2 + count)
    }

    fn scan_lit_rune(&self) -> Result<usize> {
        let source = self.remaining();
        let len = match source[1..].chars().next() {
            Some('\\') => self.scan_escape(&source[1..], '\'')?,
            Some('\n') => return Err(self.error("unexpected character")),
            Some(ch) => ch.len_utf8(),
            None => return Err(self.error("literal not terminated")),
        };
        match source.as_bytes().get(1 + len) {
            Some(b'\'') => Ok(len + 2),
            Some(_) => Err(self.error("rune literal expect termination")),
            None => Err(self.error("rune literal not termination")),
        }
    }

    fn scan_lit_string(&self) -> Result<usize> {
        let source = self.remaining();
        let bytes = source.as_bytes();
        if bytes[0] == b'`' {
            if let Some(i) = memchr::memchr(b'`', &bytes[1..]) {
                return Ok(i + 2);
            }
        } else {
            let mut pos = 1;
            while let Some(i) = memchr::memchr3(b'"', b'\\', b'\n', &bytes[pos..]) {
                pos += i;
                match bytes[pos] {
                    b'"' => return Ok(pos + 1),
                    b'\\' => pos += self.scan_escape(&source[pos..], '"')?,
                    _ => return Err(self.error("unexpected character")),
                }
            }
        }

        Err(self.error_at(
            self.pos + source.chars().count(),
            "string literal not terminated",
        ))
    }

    fn scan_lit_number(&self) -> Result<(Token, usize)> {
        let source = self.remaining();
        let bytes = source.as_bytes();
        let radix = match bytes {
            [b'0', b'b' | b'B', ..] => 2,
            [b'0', b'o' | b'O', ..] => 8,
            [b'0', b'x' | b'X', ..] => 16,
            _ => 10,
        };
        let prefix = if radix == 10 { 0 } else { 2 };
        let int_end = scan_digits(bytes, prefix, radix);
        let underscore_error = "'_' must separate successive digits";
        if bytes[..int_end].ends_with(b"_") {
            return Err(self.error_at(self.pos + int_end, underscore_error));
        }

        let mut end = int_end;
        let fraction = bytes.get(end) == Some(&b'.');
        if fraction {
            if matches!(radix, 2 | 8) {
                return Err(self.error_at(self.pos + end, "invalid radix point"));
            }
            end = scan_digits(bytes, end + 1, radix);
            if bytes[int_end..end].starts_with(b"._") || bytes[..end].ends_with(b"_") {
                return Err(self.error_at(self.pos + int_end, underscore_error));
            }
        }
        if prefix != 0 && end == prefix + usize::from(fraction) {
            return Err(self.error_at(self.pos + end, "mantissa has no digits"));
        }
        if matches!(radix, 2 | 8) && matches!(bytes.get(end), Some(b'0'..=b'9')) {
            return Err(self.error_at(self.pos + end, "invalid digit for numeric base"));
        }

        let exponent = match bytes.get(end) {
            Some(b'e' | b'E') if radix != 10 => {
                return Err(self.error_at(self.pos + end, "E exponent requires decimal mantissa"));
            }
            Some(b'p' | b'P') if radix != 16 => {
                return Err(
                    self.error_at(self.pos + end, "P exponent requires hexadecimal mantissa")
                );
            }
            Some(b'e' | b'E' | b'p' | b'P') => true,
            _ => false,
        };
        if exponent {
            end += 1;
            if matches!(bytes.get(end), Some(b'+' | b'-')) {
                end += 1;
            }
            let start = end;
            end = scan_digits(bytes, start, 10);
            let digits = &bytes[start..end];
            if digits.is_empty() || digits == b"_" {
                return Err(self.error_at(self.pos + end, "exponent has no digits"));
            }
            if digits.starts_with(b"_") || digits.ends_with(b"_") {
                return Err(self.error_at(self.pos + end, underscore_error));
            }
        } else if radix == 16 && fraction {
            return Err(self.error_at(self.pos + end, "mantissa has no digits"));
        }

        let kind = if bytes.get(end) == Some(&b'i') {
            end += 1;
            LitKind::Imag
        } else if fraction || exponent {
            LitKind::Float
        } else {
            if radix == 10
                && bytes[0] == b'0'
                && bytes[..end].iter().any(|b| matches!(b, b'8' | b'9'))
            {
                return Err(self.error_at(self.pos + end, "invalid digit in octal literal"));
            }
            LitKind::Integer
        };
        Ok((Token::Literal(kind, source[..end].to_owned()), end))
    }
}

fn scan_digits(bytes: &[u8], mut end: usize, radix: u32) -> usize {
    let mut underscore = false;
    while let Some(&b) = bytes.get(end) {
        if b == b'_' {
            if underscore {
                break;
            }
        } else if !(b as char).is_digit(radix) {
            break;
        }
        underscore = b == b'_';
        end += 1;
    }
    end
}

fn is_unicode_letter(c: char) -> bool {
    if c.is_ascii() {
        return c.is_ascii_alphabetic();
    }

    GeneralCategory::of(c).is_letter()
}

fn is_unicode_digit(c: char) -> bool {
    if c.is_ascii() {
        return c.is_ascii_digit();
    }

    matches!(GeneralCategory::of(c), GeneralCategory::DecimalNumber)
}

fn is_letter(c: char) -> bool {
    c == '_' || is_unicode_letter(c)
}

fn is_escaped_char(c: char, quote: char) -> bool {
    ['a', 'b', 'f', 'n', 'r', 't', 'v', '\\'].contains(&c) || c == quote
}

#[cfg(test)]
mod tests {
    use super::Scanner;
    use crate::token::Keyword;
    use crate::token::LitKind;
    use crate::token::Operator;
    use crate::token::Token;

    fn scan_tokens(source: &str) -> Vec<(usize, Token)> {
        let mut scanner = Scanner::from(source);
        let mut tokens = vec![];
        while let Some(token) = scanner.next_token().expect("source should scan") {
            tokens.push(token);
        }
        tokens
    }

    #[test]
    fn restore_replays_semicolon_and_multiline_comment() {
        let source = "\n名 /*文\r\n*/ 末";
        let mut scanner = Scanner::from(source);
        let next = |s: &mut Scanner| s.next_token().unwrap().unwrap();
        assert_eq!(
            next(&mut scanner),
            (1, Token::Literal(LitKind::Ident, "名".into()))
        );
        let saved = scanner.checkpoint();
        while scanner.next_token().unwrap().is_some() {}

        scanner.restore(saved);
        assert_eq!((scanner.position(), scanner.byte_position()), (2, 4));
        assert_eq!(
            next(&mut scanner),
            (2, Token::Operator(Operator::SemiColon))
        );
        assert_eq!(next(&mut scanner), (3, Token::Comment("/*文\r\n*/".into())));
        assert_eq!(
            next(&mut scanner),
            (11, Token::Literal(LitKind::Ident, "末".into()))
        );
        assert_eq!(scanner.byte_position(), source.len());
        assert_eq!(scanner.lines, [1, 8]);
    }

    #[test]
    fn line_ended() {
        let ended = |s| Scanner::from(s).line_ended();

        assert!(!ended("1"));
        assert!(!ended("/**/123"));
        assert!(ended("//"));
        assert!(ended("/**/"));
        assert!(ended("/*\n*/"));
        assert!(ended("/**/ //"));
    }

    #[test]
    fn insert_semicolon() {
        const SEMI: Token = Token::Operator(Operator::SemiColon);

        let mut scan = Scanner::from("return//\nreturn");
        let mut next = move || scan.next_token();

        assert!(!matches!(next(), Ok(Some((_, SEMI)))));
        assert!(matches!(next(), Ok(Some((_, SEMI)))));
        assert!(!matches!(next(), Ok(Some((_, SEMI)))));

        let mut scan = Scanner::from("a\nb\nc");
        let mut next = move || scan.next_token();

        assert!(!matches!(next(), Ok(Some((_, SEMI)))));
        assert!(matches!(next(), Ok(Some((_, SEMI)))));
        assert!(!matches!(next(), Ok(Some((_, SEMI)))));
        assert!(matches!(next(), Ok(Some((_, SEMI)))));
        assert!(!matches!(next(), Ok(Some((_, SEMI)))));
    }

    #[test]
    fn insert_semicolon_after_all_trigger_tokens() {
        for source in [
            "name",
            "1",
            "1.5",
            "1i",
            "'x'",
            r#""x""#,
            "break",
            "continue",
            "fallthrough",
            "return",
            "x++",
            "x--",
            "(x)",
            "x[0]",
            "struct{}",
        ] {
            let tokens = scan_tokens(&format!("{source}\n+"));
            let semicolons = tokens
                .iter()
                .filter(|(_, token)| *token == Token::Operator(Operator::SemiColon))
                .count();
            assert_eq!(semicolons, 1, "{source:?}");
        }
    }

    #[test]
    fn do_not_insert_semicolon_after_non_trigger_tokens() {
        for source in [
            "case",
            "chan",
            "const",
            "default",
            "defer",
            "else",
            "for",
            "func",
            "go",
            "goto",
            "if",
            "import",
            "interface",
            "map",
            "range",
            "select",
            "struct",
            "switch",
            "type",
            "var",
            "+",
            "(",
            "[",
            "{",
            ",",
            ".",
            ":",
        ] {
            let tokens = scan_tokens(&format!("{source}\n+"));
            assert!(
                tokens
                    .iter()
                    .all(|(_, token)| *token != Token::Operator(Operator::SemiColon)),
                "{source:?}"
            );
        }
    }

    #[test]
    fn do_not_insert_semicolon_after_package_keyword() {
        let tokens = scan_tokens("package\n+");
        assert!(tokens
            .iter()
            .all(|(_, token)| *token != Token::Operator(Operator::SemiColon)));
    }

    #[test]
    fn scan_text() {
        assert_eq!(
            scan_tokens("'一', '二', '三'"),
            vec![
                (0, Token::Literal(LitKind::Char, "'一'".into())),
                (3, Token::Operator(Operator::Comma)),
                (5, Token::Literal(LitKind::Char, "'二'".into())),
                (8, Token::Operator(Operator::Comma)),
                (10, Token::Literal(LitKind::Char, "'三'".into())),
                (13, Token::Operator(Operator::SemiColon)),
            ]
        );

        assert_eq!(
            scan_tokens("n%9"),
            vec![
                (0, Token::Literal(LitKind::Ident, "n".into())),
                (1, Token::Operator(Operator::Rem)),
                (2, Token::Literal(LitKind::Integer, "9".into())),
                (3, Token::Operator(Operator::SemiColon)),
            ]
        );
    }

    #[test]
    fn scan_identifiers_and_keywords() {
        assert_eq!(
            scan_tokens("alpha β2 _x9"),
            vec![
                (0, Token::Literal(LitKind::Ident, "alpha".into())),
                (6, Token::Literal(LitKind::Ident, "β2".into())),
                (9, Token::Literal(LitKind::Ident, "_x9".into())),
                (12, Token::Operator(Operator::SemiColon)),
            ]
        );

        let keywords = [
            ("break", Keyword::Break),
            ("case", Keyword::Case),
            ("chan", Keyword::Chan),
            ("const", Keyword::Const),
            ("continue", Keyword::Continue),
            ("default", Keyword::Default),
            ("defer", Keyword::Defer),
            ("else", Keyword::Else),
            ("fallthrough", Keyword::FallThrough),
            ("for", Keyword::For),
            ("func", Keyword::Func),
            ("go", Keyword::Go),
            ("goto", Keyword::Goto),
            ("if", Keyword::If),
            ("import", Keyword::Import),
            ("interface", Keyword::Interface),
            ("map", Keyword::Map),
            ("package", Keyword::Package),
            ("range", Keyword::Range),
            ("return", Keyword::Return),
            ("select", Keyword::Select),
            ("struct", Keyword::Struct),
            ("switch", Keyword::Switch),
            ("type", Keyword::Type),
            ("var", Keyword::Var),
        ];

        for (source, keyword) in keywords {
            let tokens = scan_tokens(source);
            assert_eq!(
                tokens.first(),
                Some(&(0, Token::Keyword(keyword))),
                "{source}"
            );
        }
    }

    #[test]
    fn scan_all_operators_and_punctuation() {
        let operators = [
            ("+", Operator::Add),
            ("-", Operator::Sub),
            ("*", Operator::Star),
            ("/", Operator::Quo),
            ("%", Operator::Rem),
            ("&", Operator::And),
            ("|", Operator::Or),
            ("^", Operator::Xor),
            ("<<", Operator::Shl),
            (">>", Operator::Shr),
            ("&^", Operator::AndNot),
            ("+=", Operator::AddAssign),
            ("-=", Operator::SubAssign),
            ("*=", Operator::MulAssign),
            ("/=", Operator::QuoAssign),
            ("%=", Operator::RemAssign),
            ("&=", Operator::AndAssign),
            ("|=", Operator::OrAssign),
            ("^=", Operator::XorAssign),
            ("<<=", Operator::ShlAssign),
            (">>=", Operator::ShrAssign),
            ("&^=", Operator::AndNotAssign),
            ("&&", Operator::AndAnd),
            ("||", Operator::OrOr),
            ("<-", Operator::Arrow),
            ("++", Operator::Inc),
            ("--", Operator::Dec),
            ("==", Operator::Equal),
            ("<", Operator::Less),
            (">", Operator::Greater),
            ("=", Operator::Assign),
            ("!", Operator::Not),
            ("~", Operator::Tiled),
            ("!=", Operator::NotEqual),
            ("<=", Operator::LessEqual),
            (">=", Operator::GreaterEqual),
            (":=", Operator::Define),
            ("...", Operator::DotDotDot),
            ("(", Operator::ParenLeft),
            (")", Operator::ParenRight),
            ("[", Operator::BarackLeft),
            ("]", Operator::BarackRight),
            ("{", Operator::BraceLeft),
            ("}", Operator::BraceRight),
            (",", Operator::Comma),
            (":", Operator::Colon),
            (".", Operator::Dot),
            (";", Operator::SemiColon),
        ];

        for (source, operator) in operators {
            let tokens = scan_tokens(source);
            assert_eq!(
                tokens.first(),
                Some(&(0, Token::Operator(operator))),
                "{source}"
            );
        }
    }

    #[test]
    fn scan_whitespace_positions_and_invalid_characters() {
        assert_eq!(
            scan_tokens("a \t\r\n b"),
            vec![
                (0, Token::Literal(LitKind::Ident, "a".into())),
                (1, Token::Operator(Operator::SemiColon)),
                (6, Token::Literal(LitKind::Ident, "b".into())),
                (7, Token::Operator(Operator::SemiColon)),
            ]
        );

        assert!(Scanner::from("@").next_token().is_err());
    }

    #[test]
    fn scan_lookahead_preserves_utf8_boundaries() {
        for op in ["+", "==", ">>=", "&^=", "...", "<-", "/", "."] {
            let tokens = scan_tokens(&format!("a本{op}字"));
            assert_eq!(tokens[1], (2, Token::Operator(op.parse().unwrap())));
            assert_eq!(
                tokens[2],
                (2 + op.len(), Token::Literal(LitKind::Ident, "字".into()))
            );
        }
    }

    #[test]
    fn scan_lit_number() {
        let numeric = |s: &str| {
            let sc = Scanner::from(s);
            let (n, size) = sc.scan_lit_number()?;
            if size != s.len() {
                return Err(sc.error("scan not finished"));
            }
            Ok(n)
        };

        assert!(numeric("1").is_ok());
        assert!(numeric("42").is_ok());
        assert!(numeric("4_2").is_ok());
        assert!(numeric("0600").is_ok());
        assert!(numeric("0_600").is_ok());
        assert!(numeric("0o600").is_ok());
        assert!(numeric("0O600").is_ok());
        assert!(numeric("0b1010").is_ok());
        assert!(numeric("0B1010").is_ok());
        assert!(numeric("0xBadFace").is_ok());
        assert!(numeric("0xBad_Face").is_ok());
        assert!(numeric("0x_67_7a_2f_cc_40_c6").is_ok());
        assert!(numeric("170141183460469231731687303715884105727").is_ok());
        assert!(numeric("170_141183_460469_231731_687303_715884_105727").is_ok());

        assert!(numeric("42_").is_err());
        assert!(numeric("4__2").is_err());
        assert!(numeric("0_xBadFace").is_err());

        assert!(numeric("0.").is_ok());
        assert!(numeric("1E6").is_ok());
        assert!(numeric(".25").is_ok());
        assert!(numeric("1_5.").is_ok());
        assert!(numeric("72.40").is_ok());
        assert!(numeric("1.e+0").is_ok());
        assert!(numeric("072.40").is_ok());
        // A leading zero does not make a float an invalid legacy octal.
        assert!(numeric("08.5").is_ok());
        assert!(numeric("08e1").is_ok());
        assert!(numeric("2.71828").is_ok());
        assert!(numeric(".12345E+5").is_ok());
        assert!(numeric("0.15e+0_2").is_ok());
        assert!(numeric("6.67428e-11").is_ok());

        assert!(numeric("0x15e").is_ok());
        assert!(numeric("0x1p-2").is_ok());
        assert!(numeric("0x2.p10").is_ok());
        assert!(numeric("0X.8p-0").is_ok());
        assert!(numeric("0x1.Fp+0").is_ok());
        assert!(numeric("0X_1FFFP-16").is_ok());
        assert!(numeric("0x1p1_0").is_ok());

        // A decimal mantissa followed by p/P must fail even when the
        // exponent could otherwise be read as a separate identifier.
        for source in ["1p-2", "1.5p3", ".5p3", ".5p", "1.5P3"] {
            assert!(Scanner::from(source).tokenize().is_err(), "{source}");
        }
        assert!(numeric("1_.5").is_err());
        assert!(numeric("1._5").is_err());
        assert!(numeric("0x.p1").is_err());
        assert!(numeric("1.5_e1").is_err());
        assert!(numeric("1.5e_1").is_err());
        assert!(numeric("1.5e1_").is_err());
        assert!(numeric("1.5e+_1").is_err());
        assert!(numeric("0x1.5e-2").is_err());
        assert!(numeric("0x1p1a").is_err());
        assert!(numeric("0x1.0p1a").is_err());
        assert!(numeric("0X.8Pdead").is_err());

        let numeric_kind = |s: &str| match numeric(s).unwrap() {
            Token::Literal(kind, value) => {
                assert_eq!(value, s);
                kind
            }
            token => panic!("expected numeric literal, got {token:?}"),
        };

        for literal in ["1e5", "2E10", "1e+5", "1e1_0", "0x1p-2", "0X1P+2"] {
            assert_eq!(numeric_kind(literal), LitKind::Float, "{literal}");
        }
        for literal in ["1", "42", "0B1010", "0x15e", "0xdead"] {
            assert_eq!(numeric_kind(literal), LitKind::Integer, "{literal}");
        }
        for literal in ["1e5i", "0x1p-2i"] {
            assert_eq!(numeric_kind(literal), LitKind::Imag, "{literal}");
        }

        assert!(numeric("0i").is_ok());
        assert!(numeric("0.i").is_ok());
        assert!(numeric("1E6i").is_ok());
        assert!(numeric(".25i").is_ok());
        assert!(numeric("0123i").is_ok());
        assert!(numeric("08i").is_ok());
        assert!(numeric("0o123i").is_ok());
        assert!(numeric("0xabci").is_ok());
        assert!(numeric("1.e+0i").is_ok());
        assert!(numeric("2.71828i").is_ok());
        assert!(numeric("0x1p-2i").is_ok());
        assert!(numeric(".12345E+5i").is_ok());
        assert!(numeric("6.67428e-11i").is_ok());
        assert!(numeric("7.7388724745781045e+00i").is_ok());
    }

    #[test]
    fn reject_numeric_base_prefix_without_digits() {
        let invalid = ["0b", "0B", "0o", "0O", "0x", "0X"];
        let accepted: Vec<_> = invalid
            .into_iter()
            .filter(|source| Scanner::from(source).scan_lit_number().is_ok())
            .collect();
        assert!(
            accepted.is_empty(),
            "accepted invalid literals: {accepted:?}"
        );
    }

    #[test]
    fn reject_invalid_digits_for_numeric_base() {
        let invalid = [
            "0b2", "0B9", "0b102", "0o8", "0O9", "08", "09", "0_8", "0128", "0xG",
        ];
        let accepted: Vec<_> = invalid
            .into_iter()
            .filter(|source| Scanner::from(source).scan_lit_number().is_ok())
            .collect();
        assert!(
            accepted.is_empty(),
            "accepted invalid literals: {accepted:?}"
        );
    }

    #[test]
    fn scan_hex_literal_followed_by_identifier() {
        assert_eq!(
            scan_tokens("0x1G"),
            vec![
                (0, Token::Literal(LitKind::Integer, "0x1".into())),
                (3, Token::Literal(LitKind::Ident, "G".into())),
                (4, Token::Operator(Operator::SemiColon)),
            ]
        );
    }

    #[test]
    fn reject_exponents_without_digits() {
        let invalid = ["1e", "1E+", "1e-", "0x1p", "0X1P+", "0x1p-"];
        let accepted: Vec<_> = invalid
            .into_iter()
            .filter(|source| Scanner::from(source).scan_lit_number().is_ok())
            .collect();
        assert!(
            accepted.is_empty(),
            "accepted invalid literals: {accepted:?}"
        );
    }

    #[test]
    fn scan_lit_rune() {
        let rune = |s| Scanner::from(s).scan_lit_rune();
        assert!(rune(r#"''"#).is_err());
        assert!(rune(r#"'a'"#).is_ok());
        assert!(rune(r#"'ä'"#).is_ok());
        assert!(rune(r#"'本'"#).is_ok());
        assert!(rune(r#"'\t'"#).is_ok());
        assert!(rune(r#"'\000'"#).is_ok());
        assert!(rune(r#"'\007'"#).is_ok());
        assert!(rune(r#"'\377'"#).is_ok());
        assert!(rune(r#"'\x07'"#).is_ok());
        assert!(rune(r#"'\xff'"#).is_ok());
        assert!(rune(r#"'\u12e4'"#).is_ok());
        assert!(rune(r#"'\U00101234'"#).is_ok());
        assert!(rune(r#"'\''"#).is_ok());

        assert!(rune(r#"'aa'"#).is_err());
        assert!(rune(r#"'\xa'"#).is_err());
        assert!(rune(r#"'\0'"#).is_err());
        assert!(rune(r#"'\k'"#).is_err());
        assert!(rune(r#"'\uDFFF'"#).is_err());
        assert!(rune(r#"'\U00110000'"#).is_err());
        assert!(rune("'\n'").is_err());
        assert!(rune("'a").is_err());
        assert!(rune("'\\").is_err());
        assert!(rune("'\\x4").is_err());
    }

    #[test]
    fn reject_out_of_range_octal_escape_in_rune() {
        assert!(Scanner::from(r#"'\400'"#).scan_lit_rune().is_err());
    }

    #[test]
    fn reject_double_quote_escape_in_rune() {
        assert!(Scanner::from(r#"'\"'"#).scan_lit_rune().is_err());
    }

    #[test]
    fn scan_lit_string() {
        let lit_str = |s| Scanner::from(s).scan_lit_string();

        assert!(lit_str("``").is_ok());
        assert!(lit_str(r#""""#).is_ok());
        assert!(lit_str("`abc`").is_ok());
        assert!(lit_str(r#""\n""#).is_ok());
        assert!(lit_str(r#""\"""#).is_ok());
        assert!(lit_str(r#""日本語""#).is_ok());
        assert!(lit_str("`\\n\n\\n`").is_ok());
        assert!(lit_str(r#""\xff\u00FF""#).is_ok());
        assert!(lit_str(r#""Hello, world!\n""#).is_ok());
        assert!(lit_str(r#""\u65e5本\U00008a9e""#).is_ok());

        assert!(lit_str(r#""\uD800""#).is_err());
        assert!(lit_str(r#""\U00110000""#).is_err());
        assert!(lit_str(r#""\k""#).is_err());
        assert!(lit_str("\"line\nbreak\"").is_err());
        assert!(lit_str("\"abc").is_err());
        assert!(lit_str(r#""ends in an escaped quote\""#).is_err());
        assert!(lit_str("`abc").is_err());
        assert!(lit_str("\"abc\\").is_err());
        assert!(lit_str("\"\\x4").is_err());
    }

    #[test]
    fn reject_out_of_range_octal_escape_in_string() {
        assert!(Scanner::from(r#""\400""#).scan_lit_string().is_err());
    }

    #[test]
    fn reject_single_quote_escape_in_interpreted_string() {
        assert!(Scanner::from(r#""\'""#).scan_lit_string().is_err());
    }

    #[test]
    fn scan_comment() {
        let mut comments = Scanner::from("// 注释\r\n//123\n/*注释*/");

        let next = comments.next_token();
        assert!(match next {
            Ok(Some((_, Token::Comment(comment)))) => comment == "// 注释\r",
            _ => false,
        });

        let next = comments.next_token();
        assert!(match next {
            Ok(Some((_, Token::Comment(comment)))) => comment == "//123",
            _ => false,
        });

        let next = comments.next_token();
        assert!(match next {
            Ok(Some((_, Token::Comment(comment)))) => comment == "/*注释*/",
            _ => false,
        });

        assert!(Scanner::from("/* */").scan_general_comment().is_ok());
        assert!(Scanner::from("/*").scan_general_comment().is_err());
        assert!(Scanner::from("/*/").scan_general_comment().is_err());
    }

    #[test]
    fn scan_line_info() {
        let code = "package main 代码 \n/*😃\n注释*/\n\n//🎃\n\n";
        let mut scanner = Scanner::from(code);
        while let Ok(Some(..)) = scanner.next_token() {}

        let mut lines = scanner.lines.iter();
        assert_eq!(lines.next(), Some(&17));
        assert_eq!(lines.next(), Some(&21));
        assert_eq!(lines.next(), Some(&26));
        assert_eq!(lines.next(), Some(&27));
        assert_eq!(lines.next(), Some(&31));
        assert_eq!(lines.next(), Some(&32));
        assert_eq!(lines.next(), None);
    }

    #[test]
    fn get_line_info() {
        let mut scanner = Scanner::from("a\n你好\n\nb");
        while scanner.next_token().unwrap().is_some() {}

        assert_eq!(scanner.line_info(0), (1, 0));
        assert_eq!(scanner.line_info(1), (1, 1));
        assert_eq!(scanner.line_info(2), (2, 0));
        assert_eq!(scanner.line_info(3), (2, 1));
        assert_eq!(scanner.line_info(5), (3, 0));
        assert_eq!(scanner.line_info(6), (4, 0));
        assert_eq!(scanner.line_info(7), (4, 1));
    }
}
