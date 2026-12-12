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
fn collected_tokens_match_tokenization_across_parser_rollbacks() {
    let source = "// package docs\n\
        package café;\n\
        type Array [N /* length */]int\n\
        type Generic[T /* parameter */ any] []T\n\
        type Constraint interface { T /* union */ | U }\n\
        var greeting = \"你好\" // trailing comment";

    let (file, tokens) = parse_source_with_tokens(source).unwrap();
    assert_eq!(file.pkg_name.name, "café");
    assert_eq!(file.decl.len(), 4);
    assert_eq!(tokens, tokenize_source(source).unwrap());
}
