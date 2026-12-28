### Data Types

Pact inherits its data types from AnvilHDL. A data type determines the set of values that a register, variable, or message may hold and the width of those values in bits. All widths are known at compile time.

```
data-type ::= logic | () | $identifier [ < $param-value { , $param-value } > ]
            | ( $data-type , $data-type { , $data-type } )
            | $data-type "[" $width "]"
```

In the grammar above, `"["` and `"]"` denote literal bracket characters, whereas `[` and `]` enclose optional parts of a production.

#### Logic and Arrays

The data type `logic` represents a single bit.

The data type `t[n]` represents an *array* of `n` elements of data type `t`. Its width is `n` times the width of `t`. A bit vector of width `n` has the data type `logic[n]`.

Arrays may be nested. For example, `logic[3][2]` represents an array of three elements, each of data type `logic[2]`:

```
reg grid : logic[3][2];
```

The length of an array may be specified by an integer literal, a constant, an integer parameter, or an arithmetic expression over these using `+`, `-`, and `*`.

```
const WIDTH = 4;
reg wide : logic[WIDTH * 2];
```

#### Tuples and Unit

The data type `(t1, t2, ..., tn)` represents a *tuple* of `n` values of possibly different data types, where `n` is at least two. Its width is the sum of the widths of its components.

```
reg t : (word, logic);
```

Tuple values are described in [Values](values.md#tuples).

The data type `()` is the *unit* type. Its only value is `()`, and its width is zero bits.

#### Type Definitions

A *type definition* introduces a named data type.

```
type-definition ::= type $identifier [ $params ] = $data-type ;
```

For example:

```
type word = logic[8];
```

A named data type is distinct from the data type used in its definition.

Assigning a value to a register of a different data type but of the same width performs a bitwise conversion and produces a compiler warning. With the compiler option `-strict-dtc`, such assignments are rejected.

A value may be explicitly converted to another data type using a *cast* of the form `<(e)::t>`, where `e` is the expression to be converted and `t` is the target data type.

```
set w := <(8'd7)::word>;
```

#### Struct Definitions

A *struct definition* introduces a data type consisting of named components, called *fields*. Each field has a specified data type.

```
struct-definition ::= struct $identifier [ $params ] {
                          $identifier : $data-type
                          { , $identifier : $data-type }
                      }
```

The width of a struct is the sum of the widths of its fields.

Struct values are described in [Values](values.md#structs).

#### Enum Definitions

An *enum definition* introduces a data type with a fixed set of *variants*. Each variant may carry data.

```
enum-definition ::= enum $identifier [ $data-type ] [ $params ] {
                        $variant { , $variant }
                    }

variant ::= $identifier [ ( $data-type { , $data-type } ) ]
          | $identifier = $literal
```

Each variant is identified by a *tag*. By default, the tag of a variant is its position in the definition, starting from zero. A tag may also be specified explicitly as a literal following `=`.

An enum definition may specify an *underlying type* after the name of the enum. The underlying type determines the width of the enum.

```
enum state logic[2] {
    Idle = 2'd0,
    Busy = 2'd1,
    Done = 2'd3
}
```

A variant may specify the data types of the values it carries in parentheses.

```
enum packet {
    Data(word),
    Split(logic[4], logic[4]),
    Empty
}
```

The variant `Data` carries a value of data type `word`, `Split` carries a tuple of two values of data type `logic[4]`, and `Empty` carries no data.

An enum with `k` variants and default tags requires ⌈log₂ k⌉ bits to represent its tags. The minimum width of an enum is the sum of the width required to represent its tags and the width of the largest data carried by any variant.

If an underlying type is specified, its width must be at least this minimum width and determines the width of the enum.

Enum values are described in [Values](values.md#enums).

#### Type Parameters

Type definitions, struct definitions, and enum definitions may be parameterized.

```
params ::= < $param { , $param } >
param ::= $identifier : int | $identifier : type
```

A parameter of kind `int` represents an integer, and a parameter of kind `type` represents a data type.

```
struct pair<t : type> {
    first : t,
    second : t
}

struct counter<n : int> {
    value : logic[n],
    next : logic[n + 1]
}
```

A parameterized data type is instantiated by supplying an argument for each parameter in angle brackets.

```
reg p : pair<word>;
reg c : counter<4>;
```

In a struct literal, the parameters of the struct type are inferred from the data types of the field values.

```
set p := pair::{first = *w; second = *w};
```

Since `*w` has data type `word`, the struct literal has data type `pair<word>`.

The parameters of an enum type are inferred from the expected data type or from the data carried by the variant. Consider the following enum definition:

```
enum option<t : type> {
    Some(t),
    None
}
```

When an enum value is assigned to a register, bound by a `let` with an explicit data type, sent as a message, or explicitly cast, its parameters are determined by the expected data type. Otherwise, its parameters are inferred from the data types of the values carried by the variant.

```
set o := option::None >>
let v = option::Some(*w);
```

Here, the data type of `option::None` is determined by the data type `option<word>` of the register `o`. The data type of `option::Some(*w)` is inferred to be `option<word>` since `*w` has data type `word`.

See [data_types.anvil](../examples/langref/data_types.anvil) for the complete example.
