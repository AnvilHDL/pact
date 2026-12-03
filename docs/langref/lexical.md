### Lexical Conventions

Pact inherits its lexical conventions from AnvilHDL and adds keywords and symbols for session types. Source files are encoded in UTF-8.

#### Whitespace and Comments

Whitespace characters (spaces, tabs, and line breaks) separate identifiers, literals, and keywords and are otherwise ignored, except in string literals.

A *block comment* starts with `/*` and ends with the first following `*/`. It may appear in the middle of a line or span multiple lines. Block comments do not nest. An *inline comment* starts with `//` and extends to the end of the line.

#### Identifiers

An identifier consists of letters, digits, and underscores, and starts with a letter or an underscore. Identifiers are case-sensitive. In the grammars of this reference, non-terminals are preceded by `$`.

```
identifier ::= ( $letter | _ ) { $letter | $digit | _ }
letter ::= a...z | A...Z
digit ::= 0...9
```

#### Keywords

The following identifiers are reserved as keywords and cannot be used as names:

```
call      chan      const     cycle     dfinish   dprint    dyn       else
enum      eternal   extern    F         fair      forall    func      generate
generate_seq        if        import    in        int       interface irecv
isend     left      let       logic     loop      match     not       offer
pool      probe     proc      protocol  ready     rec       recurse   recursive
recv      reg       right     send      set       shl       shr       spawn
struct    try       type      void      with      xoffer
```

The keyword `F` is a single uppercase letter; `f` remains an ordinary identifier.

#### Literals

An *integer literal* is a sequence of decimal digits without a width, such as `8` or `255`. Integer literals denote widths, cycle counts, array sizes, indices, and parameter values.

A *bit-vector literal* specifies its width in bits, followed by `'`, a base, and the digits of its value. The base is `b` (binary), `d` (decimal), or `h` (hexadecimal).

```
bit-vector-literal ::= $binary-literal | $decimal-literal | $hexadecimal-literal
binary-literal ::= { $digit }+ 'b { 0 | 1 }+
decimal-literal ::= { $digit }+ 'd { $digit }+
hexadecimal-literal ::= { $digit }+ 'h { $digit | a...f | A...F }+
```

For example, `4'b1010`, `8'd255`, and `8'hff` are bit-vector literals. A literal with any other base, such as `8'o17`, is rejected.

A *string literal* is enclosed in a pair of `"` and must end on the line where it starts. Within a string literal, `\"` denotes a quotation mark.

```
string-literal ::= " { $string-char } "
```

#### Operators and Punctuation

The following character sequences are operators and punctuation:

```
{  }  [  ]  (  )  ,  :  ;  .  #  *  =  @  ~  $
+  -  &  |  ^  <  >  <=  >=  ==  !=  &&  ||
:=  ::  =>  >>  <<  --  ++  ^^
```

A sequence is always read as the longest operator it forms: `>>` is one operator, not two occurrences of `>`.

#### Unicode Symbols

Session types may be written with Unicode symbols. Each symbol has an ASCII equivalent, and the two spellings may be mixed freely.

| Symbol | ASCII | Meaning |
| --- | --- | --- |
| `⋀`, `∧` | `&` | conjunctive offer |
| `⨁`, `⊕` | `^` | exclusive offer |
| `⨁ᶠ`, `⊕ᶠ` | `^^` | fair exclusive offer |
| `+ᶠ` | `++` | fair choice |
| `∀` | `forall` | quantifier |
| `∈` | `:` | range of a quantifier |
| `̸` | `not` | exclusion from a quantifier range |
| `∑` | `+` | choice over a quantifier |
| `∏` | `\|\|` | parallel composition over a quantifier |
| `μ` | `rec` | recursion |

The exclusion symbol is the combining long solidus overlay (U+0338) and is written after a space, as in `[1..5] ̸ (2,4)`.

The following interfaces are written first with Unicode symbols and then with their ASCII equivalents:

```
interface offer_u (ep : left req_ch) = ⨁(#ep.req : #1, #ep.cancel : #2, *) ; #1
interface offer_a (ep : left req_ch) = ^(#ep.req : #1, #ep.cancel : #2, *) ; #1

interface many_u (ep[4] : left req_ch) = ∀ (i ∈ [0..3]) ∏ { ep[i].req ; #1 }
interface many_a (ep[4] : left req_ch) = forall (i : [0..3]) || { ep[i].req ; #1 }
```

See [lexical_symbols.anvil](../examples/langref/lexical_symbols.anvil) for the complete example.
