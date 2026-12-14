use std::fmt::Write;

use gosyn::ast::{Declaration, Expression, Statement};
use gosyn::token::{LitKind, Operator, Token, TokenKind};
use gosyn::{parse_source_with_tokens, tokenize_source, LexicalToken};

fn token_text(source: &str, token: &LexicalToken) -> String {
    source
        .chars()
        .skip(token.start)
        .take(token.end - token.start)
        .collect()
}

#[test]
fn returns_scalar_ranges_and_filters_scanner_inserted_semicolons() {
    let source = "package café;\nvalue := 1";
    let tokens = tokenize_source(source).unwrap();
    let text = tokens
        .iter()
        .map(|token| token_text(source, token))
        .collect::<Vec<_>>();

    assert_eq!(text, ["package", "café", ";", "value", ":=", "1"]);
    assert_eq!((tokens[1].start, tokens[1].end), (8, 12));
}

#[test]
fn newline_in_block_comment_ends_return_without_a_semicolon_span() {
    let source = "package p\n\
        func f() int { return /*文*/ g() }\n\
        func h() { return /*文\r\n*/ g(); }";
    let (file, spans) = parse_source_with_tokens(source).unwrap();
    let [Declaration::Function(f), Declaration::Function(h)] = file.decl.as_slice() else {
        panic!("expected two functions");
    };
    let [Statement::Return(inline)] = f.body.as_ref().unwrap().list.as_slice() else {
        panic!("expected return g()");
    };
    assert!(matches!(inline.ret.as_slice(), [Expression::Call(_)]));
    let [Statement::Return(bare), Statement::Expr(call)] = h.body.as_ref().unwrap().list.as_slice()
    else {
        panic!("expected a bare return followed by g()");
    };
    assert!(bare.ret.is_empty());
    assert!(matches!(call.expr, Expression::Call(_)));

    let comments_and_semicolons: Vec<_> = spans
        .iter()
        .filter(|span| {
            matches!(
                span.kind,
                TokenKind::Comment | TokenKind::Operator(Operator::SemiColon)
            )
        })
        .map(|span| &source[span.byte_start..span.byte_end])
        .collect();
    assert_eq!(comments_and_semicolons, ["/*文*/", "/*文\r\n*/", ";"]);
}

#[test]
fn token_spans_match_tokenization_across_parser_rollbacks() {
    let source = "// package docs\n\
        package café;\n\
        type Array [N /* length */]int\n\
        type Generic[T /* parameter */ any] []T\n\
        type Constraint interface { T /* union */ | U }\n\
        var greeting = \"你好\" // trailing comment";

    let (file, spans) = parse_source_with_tokens(source).unwrap();
    assert_eq!(file.pkg_name.name, "café");
    assert_eq!(file.decl.len(), 4);

    let tokens = tokenize_source(source).unwrap();
    assert_eq!(spans.len(), tokens.len());
    for (span, token) in spans.iter().zip(&tokens) {
        assert_eq!(span.kind, token.token.kind());
        assert_eq!(span.start..span.end, token.start..token.end);
        let text = &source[span.byte_start..span.byte_end];
        assert_eq!(text, token_text(source, token));
    }
}

#[test]
fn token_spans_track_multibyte_text_through_eof() {
    let source = "// 🦀\npackage café";
    let (file, spans) = parse_source_with_tokens(source).unwrap();
    let name = spans.last().unwrap();
    assert_eq!(name.start, file.pkg_name.pos);
    assert_eq!(name.start..name.end, 13..17);
    assert_eq!(name.byte_start..name.byte_end, 16..source.len());
    assert_eq!(&source[name.byte_start..name.byte_end], "café");
}

#[test]
fn literal_spans_preserve_spelling_and_both_offsets() {
    let literals = [
        (r#""日\n🙂\u65e5\x42\101\"""#, LitKind::String),
        ("`文\n🙂`", LitKind::String),
        ("'界'", LitKind::Char),
        (r"'\U0001F600'", LitKind::Char),
        ("0x1.fp+4i", LitKind::Imag),
        ("0b101_001", LitKind::Integer),
        (".5e-2", LitKind::Float),
    ];
    for (literal, kind) in literals {
        let source = format!("package café\n/* 文\n🙂 */ var 字 = {literal};");
        let (_, spans) = parse_source_with_tokens(&source).unwrap();
        let [.., value, semicolon] = spans.as_slice() else {
            panic!("expected a literal and semicolon");
        };
        assert_eq!(value.kind, TokenKind::Literal(kind), "{literal}");
        assert_eq!(&source[value.byte_start..value.byte_end], literal);
        assert_eq!(value.start, source[..value.byte_start].chars().count());
        assert_eq!(value.end, source.chars().count() - 1);
        assert_eq!(semicolon.start, value.end);
        assert_eq!(semicolon.byte_start, value.byte_end);
        assert_eq!(semicolon.byte_end, source.len());
    }
}

#[test]
fn comment_spans_support_debug_formatting() {
    let (_, spans) = parse_source_with_tokens("// docs\npackage p").unwrap();
    assert!(format!("{:?}", spans[0]).contains("Comment"));
}

#[test]
fn parse_file_strips_utf8_bom() {
    let path = std::env::temp_dir().join(format!("gosyn_bom_{}.go", std::process::id()));
    std::fs::write(&path, "\u{feff}package p\n\nfunc f() {}\n").unwrap();
    let result = gosyn::parse_file(&path);
    let _ = std::fs::remove_file(&path);

    let file = result.expect("source with a BOM should parse");
    assert_eq!(file.pkg_name.name, "p");
}

fn render_tokens(tokens: &[LexicalToken]) -> String {
    let mut rendered = String::new();
    for LexicalToken { start, end, token } in tokens {
        write!(rendered, "{start} {end} ").unwrap();
        match token {
            Token::Keyword(word) => writeln!(rendered, "Keyword {:?}", <&str>::from(*word)),
            Token::Operator(op) => writeln!(rendered, "Operator {:?}", <&str>::from(*op)),
            Token::Literal(kind, text) => writeln!(rendered, "Literal({kind:?}) {text:?}"),
            Token::Comment(text) => writeln!(rendered, "Comment {text:?}"),
        }
        .unwrap();
    }
    rendered
}

#[test]
fn tokenize_testdata_snapshot() {
    let cases = [
        (
            include_str!("testdata/helloworld.go"),
            include_str!("testdata/helloworld.tokens.golden"),
        ),
        (
            include_str!("testdata/docs.go"),
            include_str!("testdata/docs.tokens.golden"),
        ),
        (
            include_str!("testdata/func_docs.go"),
            include_str!("testdata/func_docs.tokens.golden"),
        ),
    ];

    for (source, golden) in cases {
        let tokens = tokenize_source(source).unwrap();
        assert_eq!(render_tokens(&tokens), golden);
    }
}
