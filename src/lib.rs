use std::collections::HashMap;
use std::ffi::OsStr;

mod error;
mod parser;
mod scanner;

pub mod ast;
pub mod token;

pub use error::Error;
pub use parser::Parser;
use token::{Token, TokenKind};

/// A lexical token and its range in the source text.
///
/// `start..end` is a half-open range whose offsets are measured in Unicode
/// scalar values, the same coordinate system used by positions in [`ast`].
/// Scanner-inserted semicolons are omitted because they have no source range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexicalToken {
    pub start: usize,
    pub end: usize,
    pub token: Token,
}

/// A token's kind and two half-open ranges in the original source.
///
/// Use `start..end` to match positions in the [`ast`] and
/// `&source[byte_start..byte_end]` to read the token text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TokenSpan {
    /// Start offset in Unicode scalar values.
    pub start: usize,
    /// Exclusive end offset in Unicode scalar values.
    pub end: usize,
    /// Start offset in UTF-8 bytes.
    pub byte_start: usize,
    /// Exclusive end offset in UTF-8 bytes.
    pub byte_end: usize,
    /// The lexical category of the token.
    pub kind: TokenKind,
}

/// Tokenize Go source and return each token with its source range.
///
/// Whitespace and scanner-inserted semicolons are not returned.
pub fn tokenize_source<S: AsRef<str>>(source: S) -> anyhow::Result<Vec<LexicalToken>> {
    scanner::Scanner::from(source).tokenize()
}

/// parse source code to `ast::File`
pub fn parse_source<S: AsRef<str>>(source: S) -> anyhow::Result<ast::File> {
    parser::Parser::from(source).parse_file()
}

/// Parse Go source into an AST and collect token spans in the same pass.
///
/// Each [`TokenSpan`] has the same kind and Unicode scalar range as the
/// corresponding token from [`tokenize_source`]. Spans appear in source order,
/// including comments and explicit semicolons. Whitespace and automatically
/// inserted semicolons are omitted.
///
/// ```
/// let source = "package café";
/// let (file, spans) = gosyn::parse_source_with_tokens(source)?;
/// let name = spans[1];
/// assert_eq!(name.start, file.pkg_name.pos);
/// assert_eq!(name.start..name.end, 8..12);
/// assert_eq!(name.byte_start..name.byte_end, 8..13);
/// assert_eq!(&source[name.byte_start..name.byte_end], "café");
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn parse_source_with_tokens<S: AsRef<str>>(
    source: S,
) -> anyhow::Result<(ast::File, Vec<TokenSpan>)> {
    Parser::from(source).parse_file_with_tokens()
}

/// parse source code from given path to  `ast::File`
pub fn parse_file<P: AsRef<std::path::Path>>(path: P) -> anyhow::Result<ast::File> {
    parser::Parser::from_file(path)?.parse_file()
}

/// parse a directory to packages
pub fn parse_dir<P: AsRef<std::path::Path>>(
    dir_path: P,
) -> anyhow::Result<HashMap<String, ast::Package>> {
    let go = &OsStr::new("go");
    let mut result = HashMap::new();
    for file in std::fs::read_dir(&dir_path)? {
        let path = file?.path();
        if path.extension() == Some(go) {
            let file = parse_file(&path)?;
            result
                .entry(String::from(&file.pkg_name.name))
                .or_insert(ast::Package {
                    // FIXME: here will be executed in every loop
                    path: dir_path.as_ref().into(),
                    files: vec![],
                })
                .files
                .push(file);
        }
    }

    Ok(result)
}
