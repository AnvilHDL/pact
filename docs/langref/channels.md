### Channels

A *channel* provides communication and synchronization between two processes. Each channel has two endpoints, referred to as the *left endpoint* and the *right endpoint*.

A channel defines a set of messages that can be exchanged between its endpoints. Each message has a direction, a payload type, a lifetime, and a synchronization mode for each endpoint.

Message exchanges are synchronous: a message is exchanged when both the sender and the receiver are ready. The exchange completes at both endpoints in the same clock cycle.

By default, both endpoints signal their readiness through a handshake. Synchronization modes may instead specify statically when an endpoint is ready to exchange a message, eliminating the corresponding handshake signals.

#### Channel Classes

A *channel class* specifies the messages of a channel, together with their directions, payload types, lifetimes, and synchronization modes. A channel class may have type and integer parameters.

```
channel-class-definition ::= chan $identifier [ $params ]
                             "{" $message-definition
                                 { , $message-definition } "}"

message-definition ::= $message-direction $identifier :
                       ( $payload-type @ $lifetime )
                       [ $sync-modes | $handshake-mode ]

message-direction ::= left | right
payload-type ::= $data-type | void
lifetime ::= #{$digit}+ | $identifier [ + {$digit}+ ]
sync-modes ::= @ $sync-mode [ - @ $sync-mode ] | - @ $sync-mode
sync-mode ::= dyn | #{$digit}+ [ ~{$digit}+ ]
            | #$identifier [ + {$digit}+ ]
handshake-mode ::= << | >>
```

In the grammar above, `"{"` and `"}"` denote literal brace characters, whereas `{` and `}` enclose parts of a production that may be repeated.

The direction of a message specifies the endpoint at which it is received. A message declared with `left` is sent from the right endpoint and received at the left endpoint, and vice versa.

The payload type specifies the data type of the value carried by the message. The lifetime specifies how long the value remains valid after the exchange.

The synchronization modes of the left and right endpoints are specified before and after `-`, respectively.

Consider the following channel class:

```
chan simple_ch<T : type, W : int> {
    left  req : (T@req),
    right res : (logic[W]@#1) @dyn - @#1
}
```

The channel class has a type parameter `T` and an integer parameter `W`. It defines two messages:

- `req` is received at the left endpoint, carries a value of data type `T`, and has lifetime `req`.
- `res` is received at the right endpoint, carries a value of data type `logic[W]`, and has lifetime `#1`.

For `res`, the sender uses dynamic synchronization (`@dyn`), while the receiver is ready to receive the message in every clock cycle (`@#1`).

A message carries a single value. Multiple values may be carried as a tuple:

```
left m : ((logic[8], logic)@#1)
```

A message with payload type `void` carries no data. Such a message is sent using `send ep.m(())`, and receiving it evaluates to `()`.

#### Lifetimes

The *lifetime* of a message specifies the duration for which its value remains valid, starting from the cycle in which the message is exchanged.

The sender must keep the value stable throughout its lifetime, and the receiver may reference the value only within its lifetime. The compiler checks both requirements.

| Lifetime | Duration of validity |
| --- | --- |
| `#n` | `n` clock cycles, including the cycle of the exchange |
| `m` | Until the next exchange of message `m` on the same channel |
| `m + n` | Until `n` clock cycles after the next exchange of message `m` on the same channel |

In the channel class `simple_ch`, the value carried by `req` remains valid until the next exchange of `req`. The value carried by `res` remains valid only in the cycle in which it is exchanged.

#### Synchronization Modes

A *synchronization mode* specifies when an endpoint is ready to exchange a message.

Synchronization modes are inherited from AnvilHDL and specify the timing of individual message exchanges. Pact provides a more general mechanism for specifying and checking communication behaviour through interfaces and its communication type system.

For new designs, we recommend specifying communication behaviour through interfaces rather than synchronization modes. Synchronization modes remain supported for compatibility with AnvilHDL designs.

| Mode | Synchronization behaviour |
| --- | --- |
| `@dyn` | Readiness is determined dynamically and signalled through a handshake. |
| `@#n` | The endpoint exchanges the message every `n` clock cycles, starting at cycle `n - 1` of its thread. |
| `@#o~n` | The endpoint exchanges the message every `n` clock cycles, starting at cycle `o` of its thread. |
| `@#m` | The endpoint exchanges the message in the same cycle as message `m`. |
| `@#m + n` | The endpoint exchanges the message `n` clock cycles after message `m`. |

An endpoint for which no synchronization mode is specified uses `@dyn`.

An endpoint with a synchronization mode other than `@dyn` does not have a handshake signal. The compiler checks that the endpoint conforms to its declared synchronization mode and that the other endpoint does not attempt to exchange the message earlier or more frequently than permitted by the mode.

The synchronization modes of the two endpoints must satisfy the following constraints:

- If both endpoints use periodic synchronization (`@#n` or `@#o~n`), their modes must be identical.
- If both endpoints use synchronization relative to another message (`@#m` or `@#m + n`), their modes must be identical.
- If the sender uses synchronization relative to another message, the receiver cannot use `@dyn`.
- A message cannot specify synchronization relative to itself.

Consider the following channel class for an incrementer:

```
chan inc_ch {
    left  req : (logic[8]@#1) @dyn - @#1,
    right res : (logic[8]@#1) @#req - @#req
}
```

The right endpoint sends `req` in every clock cycle, while the left endpoint signals its readiness through a handshake.

Both endpoints exchange `res` in the same cycle as `req`. Neither endpoint requires a handshake signal for `res`.

```
proc incrementer (ep : left inc_ch) {
    loop {
        let x = recv ep.req >>
        send ep.res(x + 8'd1) >>
        cycle 1
    }
}

proc client (ep : right inc_ch) {
    reg n : logic[8];
    loop {
        send ep.req(*n) >>
        let y = recv ep.res >>
        dprint "%d -> %d" (*n, y) >>
        set n := y
    }
}
```

Each iteration of the client's loop takes one clock cycle, satisfying the synchronization mode of `req`. The incrementer sends `res` in the same cycle in which it receives `req`, satisfying the synchronization mode of `res`.

Inserting a register assignment between receiving `req` and sending `res` in `incrementer`, or delaying the sending of `req` in `client`, violates the declared synchronization modes and is rejected by the compiler.

#### Handshake Signals

In the generated SystemVerilog, each message is represented by a set of signals:

- A data signal carrying the value of the message, unless its payload type is `void`.
- A forward handshake signal (`valid`) if the sender uses `@dyn`.
- A reverse handshake signal (`ack` or `ready`) if the receiver uses `@dyn`.

An endpoint with a synchronization mode other than `@dyn` has no corresponding handshake signal.

Pact supports two handshake protocols:

- **Valid/ack:** The sender asserts `valid` and keeps it asserted until the exchange. The receiver responds by asserting `ack`.
- **Valid/ready:** The receiver asserts `ready` and keeps it asserted until the exchange. The sender responds by asserting `valid`.

In both protocols, the message is exchanged in the clock cycle in which both handshake signals are asserted.

##### Handshake Selection

By default, the compiler determines the handshake protocol of a message from its use:

| Message exchange expression | Handshake protocol |
| --- | --- |
| `irecv` | Valid/ready |
| `isend` | Valid/ack |
| `recv` alone in an `offer` arm | Valid/ready |
| Otherwise | Valid/ack |

The handshake protocol may also be specified explicitly in the message definition:

| Annotation | Handshake protocol |
| --- | --- |
| `<<` | Valid/ready |
| `>>` | Valid/ack |

For example:

```
chan stream_ch {
    left data : (logic[8]@#1) <<
}
```

The message `data` uses the valid/ready handshake.

A message with an explicitly specified handshake protocol cannot be used with an expression that requires a different protocol. For example, using `isend` with the message `data` above is rejected by the compiler.

Explicit handshake annotations allow the generated signals to conform to an existing hardware interface.

#### Channel Creation

A channel is instantiated from a channel class within a process. A channel declaration binds its two endpoints to identifiers. The endpoints and registers of a process must have distinct identifiers.

```
channel-creation ::= chan $identifier -- $identifier :
                     $identifier [ $param-vals ]
                     { "[" $size "]" } ;
```

For example:

```
chan ep_le -- ep_ri : simple_ch<logic[8], 1>;
```

The declaration creates a channel of class `simple_ch` with parameter arguments `logic[8]` and `1`. Its left and right endpoints are bound to `ep_le` and `ep_ri`, respectively.

#### Arrays of Channels

A channel declaration may specify an array of channels. Each element of the array is an independent channel instance with its own pair of endpoints.

```
chan arr_le -- arr_ri : inc_ch[2];
```

The declaration creates two channels of class `inc_ch`. Their endpoints are bound as follows:

| Channel index | Left endpoint | Right endpoint |
| --- | --- | --- |
| `0` | `arr_le[0]` | `arr_ri[0]` |
| `1` | `arr_le[1]` | `arr_ri[1]` |

An individual endpoint is referenced by indexing the corresponding array of endpoints.

```
spawn incrementer(arr_le[1]);
spawn client(arr_ri[1]);
```

Arrays of channels may have multiple dimensions, as in `inc_ch[2][4]`.

The size of each dimension may be specified by an integer literal, a constant, an integer parameter of the enclosing process, or an arithmetic expression over these using `+`, `-`, and `*`.
