### Expressions

The body of a process is an expression. Pact inherits its expressions from AnvilHDL and introduces additional constructs for communication and annotations for fairness.

The evaluation of an expression may span multiple clock cycles. An expression *completes* when its evaluation finishes and its resulting value is available. Some expressions complete in the cycle in which they start, while others, such as register assignments and blocking message exchanges, may span multiple cycles.

#### Literals, Identifiers, and Grouping

A literal evaluates to the value it denotes. An identifier evaluates to the value bound to it by a `let` binding, a `try` expression, or an offer arm.

Literals and values are described in [Lexical Conventions](lexical.md#literals) and [Values](values.md), respectively.

An integer literal without an explicit width has the minimum width required to represent its value. For example, `1` has data type `logic`, and `2` has data type `logic[2]`. A bit-vector literal specifies its width explicitly.

An expression may be enclosed in parentheses `( )` or braces `{ }` to group it. The expression `()` evaluates to the unit value.

#### Register Reads and Assignments

The expression `*r` reads the current value of the register `r`. An individual element or field of a register may be read using `*r[i]` or `*r.f`, respectively.

```
assign-expression ::= set $lvalue := $expression

lvalue ::= $identifier
         | $lvalue "[" $index "]"
         | $lvalue . $identifier
```

The expression `set r := e` assigns the value of `e` to the register `r`. The new value is available from the next clock cycle. The assignment completes after one clock cycle and evaluates to `()`.

An assignment may also target an individual element or field of a register.

```
set r := 8'd200;
set arr[2] := 8'd7;
set s.a := 8'd9 >>
let x = *r;
```

The three assignments start in the same clock cycle. The subsequent read of `r` binds `x` to `8'd200`.

Registers and the rules governing register reads and assignments are described in [Registers](registers.md).

#### Operators

```
binary-expression ::= $expression $binary-operator $expression
unary-expression ::= $unary-operator $expression
```

The binary operators are listed below.

| Operator | Meaning | Result width or data type |
| --- | --- | --- |
| `+`, `-`, `*` | Addition, subtraction, multiplication | Operand width |
| `&`, `\|`, `^` | Bitwise AND, OR, XOR | Operand width |
| `shl`, `shr` | Logical left and right shift | Operand width |
| `==`, `!=`, `<`, `>`, `<=`, `>=` | Comparison | `logic` |
| `&&`, `\|\|` | Logical AND, OR | `logic` |

Both operands of an arithmetic, bitwise, or shift operator must have the same width. The result has the same width as its operands. Arithmetic wraps around on overflow.

The unary operators are listed below.

| Operator | Meaning | Result width or data type |
| --- | --- | --- |
| `-` | Arithmetic negation | Operand width |
| `~` | Bitwise NOT | Operand width |
| `&` | Reduction AND | `logic` |
| `\|` | Reduction OR | `logic` |

The reduction operators perform the corresponding operation over all bits of their operand.

Consider the following expressions, where `x` is bound to `8'd200`:

```
let sum = x + 8'd100;
let prod = 8'd3 * 8'd5;
let sh = x shr 8'd2;
let any = |x;
let all = &x;
let lt = x < 8'd201 && ~(x == 8'd0);
```

The resulting values are `8'd44`, `8'd15`, `8'd50`, `1'b1`, `1'b0`, and `1'b1`, respectively.

The expression `e in {e1, e2, ..., en}` evaluates to `1'b1` if the value of `e` equals the value of at least one of the listed expressions, and to `1'b0` otherwise.

```
let hit = x in {8'd1, 8'd200};
```

#### Indexing and Fields

```
index-expression ::= $expression "[" $expression "]"
                   | $expression "[" $expression +: $integer "]"

field-expression ::= $expression . $identifier
```

The expression `e[i]` evaluates to the element at index `i` of the array denoted by `e`. Index `0` corresponds to the least significant element.

The expression `e[i +: n]` evaluates to a slice of `n` elements starting at index `i`. The length `n` must be an integer literal.

The expression `e.f` evaluates to the field `f` of the struct value denoted by `e`.

```
let lo = x[0 +: 4];
let bit = x[7];
```

If `x` is `8'b11001000`, `lo` is bound to `4'b1000` and `bit` to `1'b1`.

#### Concatenation

```
concat-expression ::= #{ $expression { , $expression } }
```

The expression `#{e1, e2, ..., en}` concatenates the bit representations of the values of `e1`, `e2`, ..., `en`, in the specified order, with `e1` occupying the most significant bits and `en` occupying the least significant bits.

The result is a bit vector whose width is the sum of the widths of the concatenated values.

```
let c = #{2'b01, 4'b1010};
```

Here, `c` is bound to `6'b011010`.

Concatenation constructs a bit vector, whereas an array literal `[e1, e2, ..., en]` constructs an array of values of the same data type, as described in [Values](values.md#arrays).

#### Casts

```
cast-expression ::= < ( $expression ) :: $data-type >
```

The expression `<(e)::t>` converts the value of `e` to data type `t`.

If the width of `t` is smaller than that of the value of `e`, the value is truncated to its least significant bits. If the width of `t` is larger, the value is zero-extended.

```
let w : logic[4] = <(x)::logic[4]>;
```

If `x` is `8'b11001000`, `w` is bound to `4'b1000`.

A cast to a parameterized data type may end with two consecutive `>` characters, as in `<(e)::option<word>>`.

#### Let Bindings

```
let-expression ::= let $identifier [ : $data-type ] = $expression
```

The construct `let x = e1` binds the resulting value of `e1` to the identifier `x`, which may be referenced in subsequent expressions.

In `let x = e1; e2`, the evaluation of `e2` starts in the same cycle as that of `e1`.

In `let x = e1 >> e2`, the evaluation of `e2` starts after `e1` completes.

The semantics of `;` and `>>` are described in [Cycles, Waits, and Joins](#cycles-waits-and-joins).

A `let` binding may specify a data type explicitly. In this case, the value of the expression must have the specified data type.

A `let` binding cannot be the last expression of a block.

#### Cycles, Waits, and Joins

```
cycle-expression ::= cycle $integer
wait-expression ::= $expression >> $expression
join-expression ::= $expression ; $expression
```

The expression `cycle n` completes `n` clock cycles after it starts and evaluates to `()`. The number of cycles `n` must be an integer literal.

The expression `e1 >> e2` specifies a *wait*: the evaluation of `e2` starts when `e1` completes. The wait completes when `e2` completes and evaluates to the resulting value of `e2`.

For example, `cycle 1 >> cycle 2` is equivalent to `cycle 3`.

The expression `e1; e2` specifies a *join*: the evaluation of both expressions starts in the same clock cycle. The join completes when both expressions have completed and evaluates to the resulting value of `e2`.

For example, `cycle 1; cycle 2` is equivalent to `cycle 2`.

#### Conditionals

```
if-expression ::= [ fair ] if $expression { $expression }
                  [ else ( { $expression } | $if-expression ) ]

match-expression ::= match $expression { $match-arm { , $match-arm } }

match-arm ::= ( $expression | _ ) => $expression
```

The expression `if e1 { e2 } else { e3 }` evaluates `e2` if the value of `e1` is non-zero, and `e3` otherwise.

The value of `e1` must be available when the conditional starts. The conditional evaluates to the resulting value of the selected branch.

The `else` branch may be omitted, in which case it is equivalent to `else { () }`.

```
let v = if *cyc > 8'd3 { 8'd1 } else { 8'd2 };
```

Conditionals may be chained using `else if`.

A `match` expression selects a branch by comparing the value of an expression against a sequence of values.

The expression

```
match e {
    e1 => e1',
    ...,
    en => en',
    _ => e'
}
```

is equivalent to

```
if e == e1 { e1' }
else if ...
else if e == en { en' }
else { e' }
```

The default arm `_ => e'` must occur exactly once.

```
let m = match *n {
    4'd2 => 8'd20,
    _ => 8'd99
};
```

An `if` expression may be annotated with `fair`. The annotation specifies that if the conditional is evaluated infinitely often, each branch is selected infinitely often.

The annotation does not change the hardware generated for the conditional. It changes the inferred communication type from a choice `+` to a fair choice `++`. The compatibility check relies on this fairness annotation when checking liveness.

#### Recursion

```
recursion-expression ::= rec $identifier { $expression }
recurse-expression ::= recurse $identifier
```

The expression `rec X { e }` defines a recursive expression named `X`.

Its evaluation starts by evaluating `e`. Within `e`, the expression `recurse X` restarts the evaluation of the recursive expression. The recursive expression completes when an evaluation of `e` completes without recursing.

The symbol `μ` may be used in place of the keyword `rec`.

```
set n := 4'd0 >>
rec count {
    if *n == 4'd2 {
        dprint "rec done at %d" (*cyc)
    } else {
        set n := *n + 4'd1 >> recurse count
    }
}
```

The recursive expression increments `n` until it reaches `4'd2`.

The expression `recurse` without an identifier restarts a recursive thread, as described in [Processes](processes.md).

#### Generate

```
generate-expression ::= generate
                        ( $identifier : $integer , $integer , $integer )
                        { $expression }

generate-seq-expression ::= generate_seq
                            ( $identifier : $integer , $integer , $integer )
                            { $expression }
```

The expressions `generate` and `generate_seq` generate multiple instances of an expression at compile time.

The expression `generate (i : s, e, k) { body }` generates a copy of `body` for each value of `i` in the sequence `s`, `s + k`, `s + 2k`, ..., not exceeding `e`. In each copy, `i` is a bit-vector literal whose width is sufficient to represent `e`.

The generated expressions are composed using joins (`;`), so their evaluations start in the same clock cycle.

The expression `generate_seq` generates the same sequence of expressions but composes them using waits (`>>`), so each expression starts after the preceding expression completes.

```
generate (i : 0, 2, 1) {
    dprint "par %d at %d" (i, *cyc)
} >>
cycle 1 >>
generate_seq (i : 0, 4, 2) {
    dprint "seq %d at %d" (i, *cyc) >> cycle 1
}
```

The first expression prints `0`, `1`, and `2` in the same clock cycle. The second prints `0`, `2`, and `4` in three consecutive clock cycles.

#### Message Exchange

Processes communicate by exchanging messages over channel endpoints. A message is identified by an endpoint and a message identifier, written as `ep.m`.

Channels, endpoints, and messages are described in [Channels](channels.md).

```
send-expression ::= ( send | isend )
                    $identifier . $identifier ( $expression )

recv-expression ::= ( recv | irecv )
                    $identifier . $identifier
```

##### Blocking Message Exchange

The expression `send ep.m(e)` offers the value of `e` for exchange over the message `ep.m`. It completes when the message is exchanged and evaluates to `()`.

The expression `recv ep.m` offers to receive the message `ep.m`. It completes when the message is exchanged and evaluates to the received value.

Both expressions are *blocking*: they wait until the corresponding message exchange takes place, which may require multiple clock cycles.

##### Instantaneous Message Exchange

The expressions `isend ep.m(e)` and `irecv ep.m` specify *instantaneous* message exchanges.

Unlike blocking message exchanges, an instantaneous message exchange must take place in the clock cycle in which the expression starts. Communication safety requires the corresponding receiver or sender to participate in that cycle.

The compiler checks this requirement when checking the compatibility of components composed in a pool, as described in [Pools](pools.md).

For example, consider a process that sends a message in every clock cycle:

```
loop {
    isend ep.data(*n) >>
    set n := *n + 8'd1
}
```

The receiving process receives the message in every clock cycle:

```
loop {
    let x = irecv ep.data >>
    dprint "sink %d at %d" (x, *cyc) >>
    cycle 1
}
```

The two processes exchange the message `data` in every clock cycle.

See [expr_ready.anvil](../examples/langref/expr_ready.anvil) for the complete example.

#### Try

```
try-expression ::= try $identifier = irecv $identifier . $identifier
                   { $expression } [ else { $expression } ]

                 | try isend $identifier . $identifier ( $expression )
                   { $expression } [ else { $expression } ]
```

A `try` expression attempts an instantaneous message exchange and selects a branch based on whether the exchange takes place.

The expression `try x = irecv ep.m { e1 } else { e2 }` attempts to receive the message `ep.m` in the clock cycle in which it starts.

If the exchange takes place, the received value is bound to `x` and `e1` is evaluated. Otherwise, `e2` is evaluated.

Similarly, `try isend ep.m(e) { e1 } else { e2 }` attempts to send the message with the value of `e`.

The `else` branch may be omitted, in which case it is equivalent to `else { () }`.

```
try x = irecv ep.data {
    dprint "got %d at %d" (x, *cyc)
} else {
    dprint "nothing at %d" (*cyc)
} >>
cycle 1
```

Only instantaneous message exchanges (`isend` and `irecv`) may be used in a `try` expression.

See [expr_try.anvil](../examples/langref/expr_try.anvil) for the complete example.

#### Readiness

```
ready-expression ::= ready $identifier . $identifier
probe-expression ::= probe $identifier . $identifier
```

The expression `ready ep.m` evaluates to `1'b1` if the sender offers the message `ep.m` in the current clock cycle, and to `1'b0` otherwise.

The expression `probe ep.m` evaluates to `1'b1` if the receiver accepts the message `ep.m` in the current clock cycle, and to `1'b0` otherwise.

Neither expression performs a message exchange.

```
let v = ready ep.data;
if v {
    let x = recv ep.data >>
    dprint "watch %d at %d" (x, *cyc)
} else {
    dprint "watch idle at %d" (*cyc)
}
```

#### Conjunctive Offers

A *conjunctive offer* specifies multiple message exchanges, grouped into arms. Multiple arms of a conjunctive offer may be selected in the same clock cycle.

```
offer-expression ::= offer { $offer-arm { , $offer-arm } }
                     [ else { $expression } ]

                   | offer { $offer-arm { , $offer-arm } }
                     match { $offer-case { , $offer-case } }

offer-arm ::= $offer-atom => $expression
            | { $offer-atom { ; $offer-atom } } => $expression

offer-atom ::= ( send | isend )
               $identifier . $identifier ( $expression )

             | $identifier = ( recv | irecv )
               $identifier . $identifier

offer-case ::= $identifier . $identifier
               => $expression

             | { $identifier . $identifier
                 { , $identifier . $identifier } }
               => $expression

             | _ => $expression
```

An *offer atom* specifies a message to send or receive. An *offer arm* consists of one or more offer atoms and an associated expression.

An arm is *enabled* if all the message exchanges specified by its atoms can take place simultaneously.

The expression `offer { a1 => e1, ..., an => en }` selects every enabled arm in the clock cycle in which the offer takes place. The messages of the selected arms are exchanged, and their associated expressions are evaluated concurrently.

An arm containing multiple atoms, written `{ a1; a2 } => e`, is selected only if all its message exchanges can take place in the same clock cycle.

##### Blocking and Instantaneous Offers

A conjunctive offer may be blocking or instantaneous, depending on the message exchange expressions used in its arms.

An offer using `send` and `recv` is blocking. It waits until at least one arm is enabled. A blocking offer cannot specify an `else` branch.

An offer using `isend` and `irecv` is instantaneous. Its arms are selected in the clock cycle in which the offer starts. If no arm is selected, the `else` branch, if specified, is evaluated.

Blocking and instantaneous message exchange expressions cannot be mixed within an offer.

```
offer {
    { x = irecv a.data; y = irecv b.data } =>
        dprint "pair %d %d at %d" (x, y, *cyc)
} else {
    dprint "no pair at %d" (*cyc)
}
```

The arm is selected only if both messages `a.data` and `b.data` can be received in the current clock cycle.

##### Matching Message Exchanges

A conjunctive offer may specify a `match` clause in place of an `else` branch.

After the selected arms have been evaluated, the `match` clause selects a case based on the set of messages exchanged by those arms.

A case specifies the exact set of messages it matches. The default case `_` matches all combinations not specified by another case, including the empty set.

```
offer {
    x = irecv a.data => dprint "a %d at %d" (x, *cyc),
    y = irecv b.data => dprint "b %d at %d" (y, *cyc)
} match {
    a.data => dprint "only a" (),
    b.data => dprint "only b" (),
    {a.data, b.data} => dprint "both" (),
    _ => dprint "none at %d" (*cyc)
}
```

The Unicode symbols `⋀` and `∧` denote conjunctive offers in session types, as described in [Lexical Conventions](lexical.md#unicode-symbols).

#### Exclusive Offers

An *exclusive offer* specifies multiple arms, at most one of which is selected.

```
xoffer-expression ::= [ fair ] xoffer
                      [ [ rotate | tree ] $identifier ]
                      { $offer-arm { , $offer-arm } }
                      [ else { $expression } ]
```

The expression `xoffer { a1 => e1, ..., an => en }` selects one enabled arm. Only the messages specified by the selected arm are exchanged, and only its associated expression is evaluated.

By default, the arms are considered in the order in which they are specified, and the first enabled arm is selected.

The rules governing blocking and instantaneous message exchanges and the `else` branch are the same as for conjunctive offers.

##### Selectors

A *selector* determines the order in which the arms of an exclusive offer are considered.

The expression `xoffer s { ... }`, equivalently `xoffer rotate s { ... }`, considers the arms in cyclic order, starting from arm `s`.

The expression `xoffer tree s { ... }` considers the arms in the order determined by a binary-tree round-robin arbiter, starting from arm `s`.

##### Fair Exclusive Offers

An exclusive offer may be annotated with `fair`. The annotation specifies that each arm that is enabled infinitely often is selected infinitely often.

The annotation does not change the hardware generated for the exclusive offer. The compatibility check relies on the specified fairness property when checking liveness.

```
let sel = *turn;
fair xoffer sel {
    x = irecv a.data => dprint "arb a %d at %d" (x, *cyc),
    y = irecv b.data => dprint "arb b %d at %d" (y, *cyc)
} else {
    dprint "arb idle at %d" (*cyc)
} >>
set turn := ~*turn
```

The register `turn` determines which arm is considered first and is updated after each evaluation of the exclusive offer. This alternates the priority of the two arms.

Without a selector, the arm corresponding to `a.data` would have priority over the arm corresponding to `b.data`.

See [expr_offer.anvil](../examples/langref/expr_offer.anvil) for the complete example.

#### Function Calls

The expression `call f(e1, ..., en)` evaluates the function `f` with the values of `e1`, ..., `en` as arguments.

Functions are described in [Functions](functions.md).

#### Debugging

```
dprint-expression ::= dprint $string-literal
                      ( [ $expression { , $expression } ] )

dfinish-expression ::= dfinish
```

The expression `dprint s (e1, ..., en)` prints the values of `e1`, ..., `en` during simulation, using the format string `s`.

The format specifiers `%d`, `%b`, and `%h` have the same meanings as in SystemVerilog.

The expression `dfinish` terminates the simulation.

Neither expression generates hardware.

#### Precedence and Associativity

The following table lists the operators in decreasing order of precedence. Operators in the same row have the same precedence.

| Operators | Associativity |
| --- | --- |
| Unary `-`, `~`, `&`, `\|`, `in` | None |
| `[ ]` | Left |
| `.` | Left |
| `*` | Left |
| `shl`, `shr` | Left |
| `+`, `-`, `&`, `\|`, `^` | Left |
| `==`, `!=`, `<`, `>`, `<=`, `>=` | Left |
| `&&`, `\|\|` | Left |
| `let`, `set` | Right |
| `>>`, `;` | Right |

Since `+` and `&` have the same precedence and are left-associative, `a + b & c` is equivalent to `(a + b) & c`.

Since `>>` and `;` have the same precedence and are right-associative, the expression

```
e1; e2 >> e3; e4 >> e5
```

is equivalent to

```
e1; (e2 >> (e3; (e4 >> e5)))
```

The complete examples in this chapter are available in [expr_ops.anvil](../examples/langref/expr_ops.anvil), [expr_time.anvil](../examples/langref/expr_time.anvil), [expr_try.anvil](../examples/langref/expr_try.anvil), [expr_ready.anvil](../examples/langref/expr_ready.anvil), and [expr_offer.anvil](../examples/langref/expr_offer.anvil).
