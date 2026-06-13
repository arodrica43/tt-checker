# Architecture

This document describes the actual module layout and data flow of **tt-checker** as implemented in version 0.1.0.0.

## Design principle

The MLTT kernel in `Core/` is the only place that pattern-matches on pure MLTT constructors for checking rules. Extensions add `ExtTerm` nodes to the syntax tree and register handlers in a global registry (`Ext.Interface`). The kernel dispatches `ExtTerm` to the registry; extensions call back into `Core.Check.infer` and `Core.Check.check` for subterms.

## Layer 1 — Kernel (`src/Core/`)

| Module | Role |
|--------|------|
| `Core.Name` | Names, de Bruijn indices, levels |
| `Core.Syntax` | AST: `Term`, `ExtTerm`, MLTT forms |
| `Core.Value` | Values and closures for NbE |
| `Core.Eval` | Evaluation `Term → Val` |
| `Core.Quote` | Quotation / normalization |
| `Core.Conv` | Definitional equality on values |
| `Core.Context` | Typing context, extension metadata |
| `Core.Check` | Bidirectional `infer` / `check` |
| `Core.TC` | Reader + fuel + errors monad |
| `Core.Univ` | Predicative universe levels |
| `Core.Error` | Typed error ADT |

**Checking flow:** `runTCWithFuel` → `infer` or `check` → `tickFuel` on each step → `eval` / `conv` as needed → `ExtTerm` → `checkExt` / `inferExt`.

## Layer 2 — Extension interface (`src/Ext/Interface.hs`)

```haskell
data TheoryExtension = TheoryExtension
  { extTag     :: ExtTag
  , extCheck   :: ExtTag -> [Term] -> Val -> TC Term
  , extInfer   :: ExtTag -> [Term] -> TC (Term, Val)
  , extEval    :: ExtTag -> [Val] -> Val
  , extConv    :: Lvl -> ExtTag -> [Val] -> ExtTag -> [Val] -> Bool
  , extQuote   :: Lvl -> ExtTag -> [Term] -> Term
  , extCtxOp   :: CtxOperation -> Ctx -> TC Ctx
  , extPretty  :: ExtTag -> [Doc ann] -> Doc ann
  }
```

Context operations include modal locks (`PushLock` / `PopLock`), cubical interval variables, and opetopic cell variables.

## Layer 3 — Extensions

### Modal (`src/Ext/Modal/`)

- `ModeTheory` — modality graph (S4 box used in tests)
- `Context` — locks and restricted context `Γ|_μ`
- `Syntax` — `modType`, `modIntro`, `modElim`
- `Rules` — checking, β for modal elimination

### Book HoTT (`src/Ext/HoTT/`)

- `Axiomatic` — `Equiv`, `idEquiv`, `ua`, `funext` (opaque)
- `HITs` / `StdHITs` — circle, truncation, suspension scaffolds

### Cubical (`src/Ext/Cubical/`)

- `Interval` — interval algebra, face formulas
- `Face` — face lattice
- `PathType` — `PathP`, path abstraction, `@`
- `Comp` — `hcomp`, `comp`
- `Glue` — Glue types, `ua`
- `Conv` — path β, path η override on `Core.Conv`

### Opetopic (`src/Ext/Opetopic/`)

- `Shape`, `Dim`, `Frame`, `TreeTerm` — finite opetopic shapes
- `Cell` — `Cellₙ` types and introductions
- `Context` — `(Name, dim)` keyed context entries
- `Rules` — formation and checking rules

### Cohesive (`src/Ext/Cohesive/`)

- `ModeTheory` — five cohesive modalities
- `Axioms` — postulated cohesion laws (opaque)
- `DiffCohesive` — dc-HoTT registration glue

## Layer 4 — Theory assemblies (`src/Theories/`)

Each `*Theory` IO action:

1. Clears the extension session (`Theories.Session`)
2. Registers the theory's extensions
3. Optionally runs a smoke check (Opetopic MLTT embedding)

`Theories.Loader.loadTheory` selects the assembly and asserts compatibility (Cubical ∩ Opetopic forbidden in one theory ID).

## Layer 5 — Surface (`src/Parser/`, `src/Pretty/`)

- `Parser.Lexer` — Megaparsec lexer, de Bruijn binders via `ReaderT`
- `Parser.Core` — MLTT surface syntax
- `Parser.Extensions` — theory-specific keywords
- `Pretty.Core` — term rendering with name display

## Layer 6 — Executable (`app/Main.hs`)

REPL loop with theory-specific context from `ctxForTheory`:

| Theory | Context initializer |
|--------|---------------------|
| MLTT, Book HoTT | `emptyCtx` |
| Modal | `initModalCtx` |
| Cubical | `initCubCtx` |
| Opetopic | `initOpCtx` |
| dc-HoTT | `initCubCtx ∘ initModalCtx` |

## Test harness (`test/`)

- `test/Main.hs` — HSpec entry
- `test/Test/*` — grouped specs per theory (see [TESTING.md](TESTING.md))

Tests import the **library** public API only (`Core.Check`, `Ext.Interface`, etc.), matching how client code should interact with the checker.
