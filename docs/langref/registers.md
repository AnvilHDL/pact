### Registers

A register maintains persistent state across clock cycles.

#### Register Creation

Registers are declared within a process.

```
reg-creation ::= reg $identifier : $data-type ;
```

The declaration `reg r : t;` creates a register with identifier `r` and data type `t`. Registers and channel endpoints within a process must have distinct identifiers.

```
reg r : logic[8];
reg arr : logic[4][8];
reg p : point;
```

Here, `point` is a struct with two fields, `x` and `y`, each of data type `logic[8]`.

Upon reset, all bits of a register are initialized to zero.

#### Register Reads

A register is read using the `*` operator.

```
reg-read-expression ::= * $lval

lval ::= $identifier
       | $lval . $identifier
       | $lval "[" $expression "]"
       | $lval "[" $expression +: {$digit}+ "]"
```

The expression `*r` evaluates to the current value of the register `r` in the cycle in which it starts. The value remains valid until the next write to `r`.

Individual fields, elements, and ranges of a register may be read using expressions such as `*p.x`, `*arr[2]`, and `*r[0+:4]`, respectively. The range `[b+:n]` selects `n` elements starting at index `b`, where `n` is an integer literal.

#### Register Writes

A register is written using the `set` expression.

```
set-expression ::= set $lval := $expression
```

The expression `set r := e` assigns the value of `e` to the register `r`. The value of `e` must be available and valid when the assignment starts. The assignment completes after one clock cycle and evaluates to `()`. The new value of the register is available in the next cycle.

```
set r := *r + 8'd5 >>
dprint "r %d" (*r)
```

The `dprint` expression reads the updated value of `r`.

A write to a field, element, or range of a register leaves the remaining bits unchanged. Writes to distinct registers or disjoint parts of the same register may take place in the same cycle.

```
set p.x := *r;
set p.y := 8'd1;
set arr[2] := 8'd7;
set arr[3][0+:4] := 4'd9
```

Multiple writes to overlapping parts of a register must not take place in the same cycle. Such writes may be sequenced using `>>` or placed in mutually exclusive branches of a conditional.

If the index of a write is determined at run time, the compiler conservatively treats the write as a write to the entire register.

#### Register Stability

Reading a register does not create a copy of its value. Instead, the resulting value depends on the output of the register. The register must therefore remain stable for as long as the value is in use.

The following expression is rejected because `x` is referenced after `r` is updated.

```
let x = *r;
set r := *r + 8'd1 >>
dprint "%d follows %d" (*r, x)
```

The stability requirement applies only to the part of the register that was read. For example, `arr[1]` may be written while a value read from `arr[0]` remains in use.

If the index of a read is determined at run time, as in `*arr[*i]`, the compiler requires the entire register to remain stable.

A value that is needed after its source register is updated may be stored in another register.

```
set last := *r;
set r := *r + 8'd1 >>
dprint "%d follows %d" (*r, *last)
```

Both assignments start in the same cycle. The register `last` stores the value of `r` before its update.

A value sent as a message must remain stable throughout the lifetime of the message, as described in [Channels](channels.md#lifetimes). Any register on which the value depends must remain stable throughout this lifetime.

#### Sharing Registers Between Threads

The registers of a process are shared by all its threads. For example, one thread may maintain a cycle counter that is read by other threads.

```
loop {
    set cyc := *cyc + 8'd1
}
```

The compiler checks register writes and stability requirements within each thread independently. Conflicting register accesses across threads are not checked.

When sharing a register between threads, the designer is responsible for ensuring that writes do not conflict and that register stability requirements are satisfied.

We recommend restricting writes to a shared register to a single thread and using values read by other threads only in the cycle in which they are read.
