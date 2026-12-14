use gosyn::ast::{DeclStmt, Declaration, Expression, Statement, TypeSpec};
use gosyn::{parse_source, Error};

#[test]
fn parses_complex_type_arguments_across_declarations() {
    let arguments = [
        "int",
        "*int",
        "pkg.T",
        "(int)",
        "Box[int]",
        "map[string]int",
        "[]int",
        "[3]int",
        "chan int",
        "<-chan int",
        "chan<- int",
        "func()",
        "func(int) int",
        "struct{}",
        "interface{}",
        "interface{ M() }",
        "**int",
        "*[]int",
        "(*[]int)",
        "Box[func(int)]",
    ];

    for argument in arguments {
        let declarations = [
            format!("func f(Box[{argument}]) {{}}"),
            format!("func f(x Box[{argument}]) {{}}"),
            format!("func f(Box[{argument},]) {{}}"),
            format!("type S struct {{ Box[{argument}] }}"),
            format!("type S struct {{ *Box[{argument}] }}"),
            format!("type S struct {{ pkg.Box[{argument}] }}"),
            format!("func f() Box[{argument}] {{}}"),
            format!("func f() (Box[{argument}]) {{}}"),
            format!("func f(Pair[{argument}, int]) {{}}"),
            format!("func f(Pair[int, {argument}]) {{}}"),
        ];

        for declaration in declarations {
            let source = format!(
                "package p\ntype Box[T any] struct{{}}\ntype Pair[A, B any] struct{{}}\n{declaration}\n"
            );
            parse_source(&source)
                .unwrap_or_else(|error| panic!("failed to parse {declaration}: {error}"));
        }
    }
}

#[test]
fn preserves_generic_structs_with_pointer_constraints() {
    for constraint in [
        "*[]int",
        "**[]int",
        "(*[]int)",
        "*(*[]int)",
        "*int | *[]int",
    ] {
        let source = format!("package p\ntype X[P {constraint}] struct{{}}\n");
        let file = parse_source(&source).unwrap();
        let Declaration::Type(types) = &file.decl[0] else {
            panic!("expected a type declaration: {source}");
        };
        let spec = &types.specs[0];

        assert_eq!(spec.params.list.len(), 1, "{source}");
        assert_eq!(spec.params.list[0].name.len(), 1, "{source}");
        assert_eq!(spec.params.list[0].name[0].name, "P", "{source}");
        assert!(matches!(spec.typ, Expression::TypeStruct(_)), "{source}");
    }
}

#[test]
fn preserves_pointer_constraint_ast() {
    let file = parse_source("package p\ntype X[P **[]int] struct{}\n").unwrap();
    let Declaration::Type(types) = &file.decl[0] else {
        panic!("expected a type declaration");
    };
    let Expression::TypePointer(outer) = &types.specs[0].params.list[0].typ else {
        panic!("expected an outer pointer constraint");
    };
    let Expression::TypePointer(inner) = outer.typ.as_ref() else {
        panic!("expected an inner pointer constraint");
    };
    let Expression::TypeSlice(slice) = inner.typ.as_ref() else {
        panic!("expected a pointer to a slice");
    };
    let Expression::Ident(element) = slice.typ.as_ref() else {
        panic!("expected a named slice element type");
    };

    assert_eq!(element.name, "int");
}

#[test]
fn preserves_nested_function_type_argument_ast() {
    let source = "package p\ntype Box[T any] struct{}\nfunc f(Box[func(Box[func(int)])]) {}\n";
    let file = parse_source(source).unwrap();
    let Declaration::Function(function) = &file.decl[1] else {
        panic!("expected a function declaration");
    };
    assert_eq!(function.typ.params.list.len(), 1);
    assert!(function.typ.params.list[0].name.is_empty());

    let mut typ = &function.typ.params.list[0].typ;
    for _ in 0..2 {
        let Expression::Index(instantiation) = typ else {
            panic!("expected an instantiated type, got {typ:?}");
        };
        let Expression::Ident(name) = instantiation.left.as_ref() else {
            panic!("expected a named generic type");
        };
        assert_eq!(name.name, "Box");

        let Expression::TypeFunction(function) = instantiation.index.as_ref() else {
            panic!("expected a function type argument");
        };
        assert_eq!(function.params.list.len(), 1);
        assert!(function.params.list[0].name.is_empty());
        assert!(function.result.list.is_empty());
        typ = &function.params.list[0].typ;
    }

    let Expression::Ident(parameter) = typ else {
        panic!("expected a named function parameter type");
    };
    assert_eq!(parameter.name, "int");
}

#[test]
fn parses_array_and_slice_constraints_on_type_declarations() {
    for (constraint, length) in [("[2]byte", Some("2")), ("[]byte", None)] {
        let source = format!("package p\ntype A[T {constraint}] struct{{}}\n");
        let file = parse_source(&source).unwrap();
        let Declaration::Type(types) = &file.decl[0] else {
            panic!("expected a type declaration");
        };
        let spec = &types.specs[0];
        assert!(matches!(spec.typ, Expression::TypeStruct(_)));
        let [param] = spec.params.list.as_slice() else {
            panic!("expected one type parameter: {source}");
        };
        assert_eq!(param.name[0].name, "T");
        let element = match (&param.typ, length) {
            (Expression::TypeArray(array), Some(expected)) => {
                let Expression::BasicLit(len) = array.len.as_ref() else {
                    panic!("expected a literal array length");
                };
                assert_eq!(len.value, expected);
                &array.typ
            }
            (Expression::TypeSlice(slice), None) => &slice.typ,
            _ => panic!("unexpected constraint: {:?}", param.typ),
        };
        assert!(matches!(element.as_ref(), Expression::Ident(id) if id.name == "byte"));
    }
}

fn byte_array_length(typ: &Expression) -> &Expression {
    let Expression::TypeArray(array) = typ else {
        panic!("expected an array constraint, got {typ:?}");
    };
    assert!(matches!(array.typ.as_ref(), Expression::Ident(id) if id.name == "byte"));
    &array.len
}

#[test]
fn parses_array_constraints_in_a_union() {
    let source = "package p\ntype Pair[T, U [2]byte | [4]byte,] struct{ A T; B U }\n";
    let file = parse_source(source).unwrap();
    let Declaration::Type(types) = &file.decl[0] else {
        panic!("expected a type declaration");
    };
    let [param] = types.specs[0].params.list.as_slice() else {
        panic!("expected a single group of type parameters");
    };
    assert_eq!(param.name[0].name, "T");
    assert_eq!(param.name[1].name, "U");
    let Expression::Operation(union) = &param.typ else {
        panic!("expected a union constraint");
    };
    assert_eq!(union.op, gosyn::token::Operator::Or);
    let right = union.y.as_deref().expect("expected a right operand");
    for (operand, expected) in [(union.x.as_ref(), "2"), (right, "4")] {
        let Expression::BasicLit(len) = byte_array_length(operand) else {
            panic!("expected a literal array length");
        };
        assert_eq!(len.value, expected);
    }
}

#[test]
fn parses_nested_array_constraints_with_sizeof() {
    fn sizeof_body(spec: &TypeSpec) -> &[Statement] {
        let [param] = spec.params.list.as_slice() else {
            panic!("expected one type parameter");
        };
        let Expression::Call(call) = byte_array_length(&param.typ) else {
            panic!("expected a call as the array length");
        };
        let Expression::Selector(selector) = call.func.as_ref() else {
            panic!("expected unsafe.Sizeof");
        };
        assert!(matches!(selector.x.as_ref(), Expression::Ident(id) if id.name == "unsafe"));
        assert_eq!(selector.sel.name, "Sizeof");
        let [Expression::FuncLit(function)] = call.args.as_slice() else {
            panic!("expected a function literal as the only argument");
        };
        &function.body.list
    }

    // Reduced from Go issue 49439.
    let source = r#"package p
import "unsafe"
type Outer[T [unsafe.Sizeof(func() {
    type Inner[U [unsafe.Sizeof(func() {})]byte] struct{}
})]byte] struct{}
"#;
    let file = parse_source(source).unwrap();
    let [Declaration::Type(outer)] = file.decl.as_slice() else {
        panic!("expected a single top-level type declaration");
    };
    let [Statement::Declaration(DeclStmt::Type(inner))] = sizeof_body(&outer.specs[0]) else {
        panic!("expected the inner type declaration inside the function literal");
    };
    assert_eq!(inner.specs[0].name.name, "Inner");
    assert!(sizeof_body(&inner.specs[0]).is_empty());
}

#[test]
fn rejects_malformed_array_constraints() {
    for params in [
        "T [2]",
        "T []",
        "T [...]byte",
        "T [2,]byte",
        "T [2]byte U any",
    ] {
        let source = format!("package p\ntype A[{params}] struct{{}}\n");
        assert!(parse_source(&source).is_err(), "{source}");
    }
}

#[test]
fn preserves_array_declarations_that_resemble_type_parameters() {
    for length in [
        "N",
        "N + 1",
        "len([...]byte{1, 2})",
        "P * C",
        "P(C)",
        "P * C | Q",
    ] {
        let source = format!("package p\ntype X[{length}] int\n");
        let file = parse_source(&source).unwrap();
        let Declaration::Type(types) = &file.decl[0] else {
            panic!("expected a type declaration: {source}");
        };
        let spec = &types.specs[0];

        assert!(spec.params.list.is_empty(), "{source}");
        assert!(matches!(spec.typ, Expression::TypeArray(_)), "{source}");
    }
}

#[test]
fn trailing_comma_disambiguates_type_parameters_from_array_lengths() {
    let source = "package p\ntype X[P * C | Q] int\ntype Z[P *C | Q,] int\n";
    let file = parse_source(source).unwrap();
    let [Declaration::Type(array), Declaration::Type(generic)] = file.decl.as_slice() else {
        panic!("expected two type declarations");
    };
    let array = &array.specs[0];
    assert!(array.params.list.is_empty());
    assert!(matches!(array.typ, Expression::TypeArray(_)));

    let generic = &generic.specs[0];
    assert_eq!(generic.params.list.len(), 1);
    assert_eq!(generic.params.list[0].name.len(), 1);
    assert_eq!(generic.params.list[0].name[0].name, "P");
    let Expression::Ident(typ) = &generic.typ else {
        panic!("expected a named underlying type");
    };
    assert_eq!(typ.name, "int");
}

#[test]
fn rejects_invalid_interfaces_without_panicking() {
    for body in [
        "interface int }",
        "interface { $ }",
        "interface { \"unterminated }",
    ] {
        let source = format!("package p\ntype I {body}\n");
        assert!(parse_source(&source).is_err(), "{source}");
    }
}

#[test]
fn qualified_type_position_starts_at_the_package_name() {
    let source = "package p\nvar x pkg.T\n";
    let file = parse_source(source).unwrap();
    let Declaration::Variable(vars) = &file.decl[0] else {
        panic!("expected a variable declaration");
    };

    assert_eq!(
        vars.specs[0].typ.as_ref().unwrap().pos(),
        source.find("pkg.T").unwrap()
    );
}

#[test]
fn preserves_error_locations_after_multiline_type_arguments() {
    for source in [
        "package p\nfunc f(Box[\n int,\n]) {\n @\n}\n",
        "package p\ntype G[\n /* 文\n字 */ T any] []T\n @\n",
    ] {
        let error = parse_source(source).unwrap_err();
        let Error::Else { location, .. } = error.downcast_ref::<Error>().unwrap() else {
            panic!("expected a scanner error: {error}");
        };

        assert_eq!(*location, (5, 1), "{source}");
    }
}
