### Introduction

#### Purpose

Pact is a hardware description language (HDL) for describing digital circuits at the register-transfer level (RTL). It generalizes the communication model of [AnvilHDL](https://github.com/AnvilHDL/anvil), a timing-safe HDL, to support more expressive communication patterns, such as multiparty communication. This increased expressiveness admits programs that are communication-unsafe. Pact's type system rules out such programs to guarantee *communication safety*.

Communication safety consists of two guarantees:

- **Synchronization safety:** Whenever a component sends a message, the receiving component is ready to receive it, and vice versa.
- **Liveness:** Components composed together do not deadlock or indefinitely prevent one another from making progress.

Pact's type system captures the communication behaviour of each component as a type and checks the compatibility of components upon composition. The formal treatment is presented in our paper [A Type System for Communication-Safe Hardware Design](https://arxiv.org/abs/2610.26599).

Pact has the following design goals, some of which are inherited from AnvilHDL:

- **Communication safety:** Each component specifies its communication behaviour as an *interface*, describing the messages it exchanges, their ordering, and their timing. The compiler checks that each component conforms to its interface and that the interfaces of components composed together are *compatible*.
- **Timing safety:** Values referenced across clock cycles are guaranteed to remain stable and meaningful throughout their use. The compiler prevents errors such as accessing a value before it becomes available or mutating a register while a value that depends on it is required to remain stable.
- **Modularity:** Components can be designed and checked independently. Timing safety is checked against timing contracts associated with channel messages, and communication safety is checked against interfaces. Composing components does not require inspecting their implementations.
- **Expressiveness:** Pact provides these guarantees without abstracting away the fundamental elements of RTL design: registers, wires, and clock cycles. The designer retains explicit control over the timing and resource usage of the design.

#### A First Look

Consider a client that sends a request to a server and receives an acknowledgement one cycle later.

A *channel class* specifies the messages that can be exchanged over a channel, their directions, and their timing contracts. An *interface* specifies the communication behaviour of a component over its channel endpoints.

```
chan req_ch {
    left req : (logic[8]@#1),
    right ack : (logic@#1)
}

interface client_intfc (ep : right req_ch) =
    ep.req ; #1 ; ep.ack ; #1

interface server_intfc (ep : left req_ch) =
    ep.req ; #1 ; ep.ack ; #1
```

The interface `ep.req ; #1 ; ep.ack ; #1` specifies an exchange of `req`, followed by one clock cycle, an exchange of `ack`, and another clock cycle. This behaviour repeats.

Each process declares the interface it implements. The compiler checks that the communication behaviour of the process conforms to its interface.

```
proc client (client_intfc) {
    reg n : logic[8];
    loop {
        send ep.req(*n) >>
        cycle 1 >>
        let ok = recv ep.ack >>
        set n := *n + 8'd1
    }
}

proc server (server_intfc) {
    reg last : logic[8];
    loop {
        let r = recv ep.req >>
        set last := r >>
        send ep.ack(1'b1) >>
        cycle 1
    }
}
```

The server takes one clock cycle to update `last` before sending the acknowledgement. This is captured by the `#1` between `ep.req` and `ep.ack` in its interface.

A *pool* specifies the connectivity between components and the interface of each component.

```
pool handshake_pool {
    c_ep -- s_ep : req_ch;
    c : client_intfc(c_ep),
    s : server_intfc(s_ep)
}
```

A process instantiates a pool and spawns processes corresponding to its members.

```
proc top () {
    pool p : handshake_pool;
    spawn client[p.c];
    spawn server[p.s];
    loop { cycle 1 }
}
```

The compiler checks the compatibility of the interfaces instantiated in the pool.

Suppose the client instead declares and implements an interface that receives `ack` before sending `req`. Both components would wait for a message from the other, resulting in a deadlock. The compiler detects this incompatibility:

```
error: Incompatibility detected between interfaces in pool instance p: Incompatible: no winning strategy from q1P.
  Progress-starvation counterexample: the adversary can eventually prevent $c. This play keeps clocks recurring.
```

See [intro_handshake.anvil](../examples/langref/intro_handshake.anvil) and [intro_handshake_deadlock.anvil](../examples/langref/intro_handshake_deadlock.anvil) for complete examples.

#### Comparison with Other HDLs

##### General-purpose HDLs: SystemVerilog, VHDL, Chisel, SpinalHDL, Bluespec, ...

Pact inherits its timing safety guarantees and concurrent process model from AnvilHDL.

Timing safety is based on the abstraction of *stable and meaningful values*. Consider the following example:

```
let x = *r;
set r2 := x >>
cycle 2 >>
set r3 := x
```

The two uses of `x` require the value of `r` to remain stable across multiple clock cycles. Mutating `r` between these uses violates this requirement and is rejected by the compiler.

```
let x = *r;
set r2 := x >>
cycle 2 >>
set r := 8'd1 >> // rejected: x is still in use
set r3 := x
```

Pact additionally provides communication safety. In conventional HDLs, communication protocols, such as valid/ready handshakes and the ordering of requests and responses, are typically design conventions whose correctness is established through simulation, assertions, or formal verification. In Pact, these protocols are specified as types and checked at compile time.

Pact adopts a concurrent programming model inspired by communicating sequential processes (CSP) and the async-await paradigm. A process explicitly specifies its control flow, the advancement of clock cycles, and its synchronization with other processes. The compiler derives the corresponding control circuitry.

In contrast, conventional RTL descriptions typically express multi-cycle behaviour through explicit state machines and state transitions across clock cycles.

##### HDLs for pipelined designs: Filament, Spade, ...

Pact is a general-purpose HDL and does not specifically target pipelined designs.

Pipelined designs can be expressed by modelling individual pipeline stages as concurrent processes. Alternatively, certain pipelined designs can be expressed more directly using recursive threads.

The following example accepts a request and starts processing it every two clock cycles:

```
recursive {
    let req = recv e.req >>
    {
        set out := req
    };
    cycle 2 >> recurse
}
```

Recursive threads allow successive iterations of a computation to overlap while retaining explicit control over their timing.

##### High-level HDLs: XLS, SystemC, Clash, ...

Pact provides timing and communication safety without abstracting away registers, wires, or clock cycles.

The designer explicitly specifies when values are registered, when registers are updated, when clock cycles advance, and when values are exchanged between processes. This allows precise control over the timing behaviour and resource usage of the resulting circuit.

The examples in this section are available in [intro_stable.anvil](../examples/langref/intro_stable.anvil), [intro_stable_violation.anvil](../examples/langref/intro_stable_violation.anvil), and [intro_pipeline.anvil](../examples/langref/intro_pipeline.anvil).
