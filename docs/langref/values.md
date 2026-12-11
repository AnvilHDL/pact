### Values

Pact inherits its value model from AnvilHDL. Every value has a data type that determines its width in bits. The data types are described in [Data Types](data-types.md).

#### Logic and Bit Vectors

A *logic* value represents a single bit and is written as `1'b0` or `1'b1`.

A *bit vector* of width `n` has the data type `logic[n]` and can be written as a bit-vector literal of width `n`, such as `8'hff` or `8'd255`.

The syntax of bit-vector literals is described in [Lexical Conventions](lexical.md#literals).

#### Arrays

An *array* is a fixed-length sequence of values of the same data type. An array literal is written as a comma-separated list of expressions enclosed in brackets:

```
[v1, v2, ..., vn]
```

For example, `[1'b0, 1'b1, 1'b1, 1'b0]` constructs an array of four logic values.

The elements of an array may be of any data type, including structs:

```
set q := [i, j];
```

Here, `i` and `j` are values of the struct type `instr`, and `q` is a register of type `instr[2]`.

#### Tuples

A *tuple* packs values of possibly different data types. A tuple literal is written as a comma-separated list of at least two expressions enclosed in parentheses:

```
(v1, v2, ..., vn)
```

For example, `(byte, bit)` constructs a tuple of data type `(logic[8], logic)`. The components are concatenated with the first component in the most significant bits.

#### Unit

The *unit* value `()` represents the absence of data. It has the data type `()` and a width of zero bits.

#### Structs

A *struct* value consists of named elements, called *fields*. A struct literal specifies a value for each field of a struct type.

```
struct-literal ::= $identifier :: { $identifier = $expression { ; $identifier = $expression } }
```

Consider the following struct type:

```
struct instr {
    op : opcode,
    a : logic[8],
    b : logic[8]
}
```

A value of type `instr` can be constructed as follows:

```
let i = instr::{op = opcode::Add; a = 8'd1; b = 8'd2};
```

The fields may be specified in any order.

A struct value may also be constructed from an existing value of the same struct type by replacing a subset of its fields.

```
struct-update ::= $identifier :: { $expression with $identifier = $expression { ; $identifier = $expression } }
```

For example:

```
let j = instr::{i with op = opcode::Sub};
```

The resulting value `j` differs from `i` only in the field `op`.

#### Enums

An *enum* value consists of a variant of an enum type and, if specified by the variant, an associated value.

```
enum-value ::= $identifier :: $identifier [ ( $expression ) ]
```

A variant without associated data is specified by the name of its enum type followed by `::` and the name of the variant.

Consider the following enum type:

```
enum opcode {
    Add,
    Sub,
    Xor
}
```

The expressions `opcode::Add` and `opcode::Sub` construct values of type `opcode`.

A variant may carry a value of a specified data type.

```
enum result {
    Ok(logic[8]),
    Err
}
```

The associated value is specified in parentheses after the variant name. For example, `result::Ok(8'd3)` constructs a value with the variant `Ok` carrying the value `8'd3`, while `result::Err` constructs a value with the variant `Err` carrying no data.

A variant that carries several values takes a tuple, as in `packet::Split((4'd1, 4'd2))`, where `Split` is declared with `Split(logic[4], logic[4])`.

See [values.anvil](../examples/langref/values.anvil) for the complete example.
