# tt-checker

An extensible dependent type checker in Haskell built around a **Martin-Löf type theory (MLTT) kernel**, with pluggable extensions for:

| Theory ID | Module assembly | Reference |
|-----------|-----------------|-----------|
| `mltt` | `Theories.MLTT` | Martin-Löf (1984) |
| `modal` | `Theories.ModalTT` | Gratzer et al. (2020) |
| `book-hott` | `Theories.BookHoTT` | HoTT Book (2013) |
| `cubical` | `Theories.CubicalTT` | CCHM (2016); Angiuli et al. (2018) |
| `opetopic` | `Theories.OpTT` | Finster & Mimram (2017) |
| `dc-hott` | `Theories.DcHoTT` | Schreiber (2013); Shulman (2018) |

**Version:** 0.1.0.0 · **GHC:** 9.8.4 · **Build flags:** `-Wall -Werror`

## Architecture

The kernel (`src/Core/`) is the trusted base: syntax, evaluation, quotation, definitional equality, and bidirectional type checking. Extensions never modify kernel internals; they register handlers through a single seam in `Ext.Interface`.

```
                    ┌─────────────────────────────────────┐
                    │         app/Main.hs (REPL)          │
                    └─────────────────┬───────────────────┘
                                      │
              ┌───────────────────────┼───────────────────────┐
              │                       │                       │
       ┌──────▼──────┐         ┌──────▼──────┐         ┌──────▼──────┐
       │   Parser/   │         │   Pretty/   │         │  Theories/  │
       │ Lexer,Core  │         │ Core,Ext    │         │ Loader + 6  │
       │ Extensions  │         │             │         │ assemblies  │
       └──────┬──────┘         └──────┬──────┘         └──────┬──────┘
              │                       │                       │
              └───────────────────────┼───────────────────────┘
                                      │
                    ┌─────────────────▼───────────────────┐
                    │         Ext/Interface.hs            │
                    │  TheoryExtension registry & hooks     │
                    └─────────────────┬───────────────────┘
                                      │
                    ┌─────────────────▼───────────────────┐
                    │           Core/ (kernel)            │
                    │  Syntax · Eval · Quote · Conv       │
                    │  Context · Check · TC · Univ        │
                    └───────────────────────────────────┘
                                      ▲
              ┌───────────────────────┼───────────────────────┐
              │                       │                       │
       ┌──────▼──────┐         ┌──────▼──────┐         ┌──────▼──────┐
       │ Ext/Modal   │         │ Ext/Cubical │         │ Ext/Opetopic│
       └─────────────┘         └─────────────┘         └─────────────┘
       ┌─────────────┐         ┌─────────────┐
       │ Ext/HoTT    │         │ Ext/Cohesive│
       └─────────────┘         └─────────────┘
```

Each extension provides a `TheoryExtension` record (`Ext/Interface.hs`) with hooks for type checking, evaluation, quotation, conversion, context operations, and pretty-printing. Theory assemblies in `Theories/` register the appropriate extensions at load time.

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for module-level detail.

## Quick start

```bash
cabal build
cabal test          # 145 examples, must all pass
cabal run exe:tt-checker -- --theory=mltt
cabal run exe:tt-checker -- --theory=cubical --fuel=20000
```

### CLI flags

| Flag | Default | Purpose |
|------|---------|---------|
| `--theory=NAME` | `mltt` | Load one of the six theories (`mltt`, `modal`, `book-hott`, `cubical`, `opetopic`, `dc-hott`) |
| `--fuel=N` | `10000` | Type-checking fuel budget (`Core.TC.defaultFuel`) |

Theory names are parsed by `Theories.Loader.parseTheoryName` (aliases include `hott`, `op`, `dc`).

## Example REPL session

Surface syntax uses ASCII keywords (`lam`, `Pi`, `U0`, `->`, `box`, etc.). Start the REPL interactively (stdin piping is unreliable on Windows):

```powershell
cabal run exe:tt-checker -- --theory=mltt
```

```
tt-checker: loaded theory mltt
Type :help for REPL commands.
mltt> :infer lam(A:U0). lam(x:A). x
lam(A:U0). lam(x:A). x
: Pi(A:U0). Pi(x:A). A
mltt> :check lam(A:U0). lam(x:A). x : Pi(A:U0). Pi(x:A). A
OK: lam(A:U0). lam(x:A). x
: Pi(A:U0). Pi(x:A). A
mltt> :norm NatElim (lam(n:Nat). Nat) 0 (lam(n:Nat). lam(r:Nat). succ r) (succ 0)
succ 0
mltt> :theory modal
switched to theory modal
modal> :infer mod box (0)
mod box (0)
: box Nat
modal> :help
...
mltt> :quit
bye
```

### REPL commands

| Command | Description |
|---------|-------------|
| `:check t : A` | Type-check `t` against `A` |
| `:infer t` | Infer the type of `t` |
| `:norm t` / `:normalize t` | Normalize `t` (NbE) |
| `:load file.tt` | Parse and infer a file |
| `:theory NAME` | Switch theory (re-registers extensions) |
| `:help` | Show commands |
| `:quit` | Exit |

## Test suite

Automated verification lives in `test/Test/` (145 HSpec examples). Run:

```bash
cabal test
```

Inventory and grouping: [docs/TESTING.md](docs/TESTING.md).

Last verified run on this tree: **145 examples, 0 failures**.

## Decidability and termination

Type checking is **fuel-bounded**: each recursive step decrements a counter in `Core.TC`; exhaustion raises `InternalError "fuel exhausted"`. This is a conservative engineering guarantee, not a formal proof of totality.

Definitional equality compares **normal forms** via NbE (`Core.Eval`, `Core.Quote`, `Core.Conv`). Cubical path η lives only in `Ext.Cubical.Conv`; Book HoTT `ua` and `funext` are **opaque** axioms.

Full discussion: [docs/DECIDABILITY.md](docs/DECIDABILITY.md).

## Known limitations (summary)

| Area | Limitation | Source |
|------|------------|--------|
| MLTT | No shipped standard library (`Bool`, `List`, …) | `Theories.MLTT` |
| Book HoTT | `ua`, `funext` opaque — no computation rules | `Ext.HoTT.Axiomatic` |
| Cubical | Constant-type `hcomp` only; `comp` returns base; `unglue` opaque | `Ext.Cubical.Comp`, `Glue` |
| Opetopic | Finite trees; stderr warning at load | `Theories.OpTT` |
| Cohesive | Axioms are postulates | `Ext.Cohesive.Axioms` |
| Session | One active theory per process | `Theories.Session` |
| Theories | Cubical + Opetopic never combined in one ID | `Theories.Loader` |
| Parser | Unbound names rejected at parse time | `Parser.Core` |

## Documentation map

| Document | Contents |
|----------|----------|
| [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) | Layering, data flow, extension hooks |
| [docs/MODULES.md](docs/MODULES.md) | Module index with paper citations |
| [docs/TESTING.md](docs/TESTING.md) | Complete test inventory |
| [docs/DECIDABILITY.md](docs/DECIDABILITY.md) | Fuel, NbE, per-theory conversion |
| [docs/paper/tt-checker.pdf](docs/paper/tt-checker.pdf) | Scientific article (generated PDF) |
| [docs/paper/tt-checker.tex](docs/paper/tt-checker.tex) | LaTeX source |
| [docs/paper/README.md](docs/paper/README.md) | How to build the PDF |

Generate the PDF:

```bash
cd docs/paper && pdflatex tt-checker.tex && pdflatex tt-checker.tex
```

## Bibliography

1. Martin-Löf, P. — *Intuitionistic Type Theory* (1984)
2. Gratzer, Kavvos, Nuyts, Birkedal — *Multimodal Dependent Type Theory* (2020)
3. The Univalent Foundations Program — *Homotopy Type Theory* (2013)
4. Cohen, Coquand, Huber, Mörtberg — *Cubical Type Theory* (2016)
5. Angiuli, Favonia, Harper — *Cartesian Cubical Computational Type Theory* (2018)
6. Huber, T. — *Cubical Interpretations of Type Theory* (PhD thesis, 2016)
7. Finster, Mimram — *A Type-Theoretic Definition of Weak ω-Categories* (2017)
8. Schreiber — *Differential Cohomology in a Cohesive ∞-Topos* (2013)
9. Shulman, M. — *Brouwer's Fixed-Point Theorem in Real-Cohesive HoTT* (2018)
10. Kapulkin, Lumsdaine — *The Homotopy Theory of (∞,1)-Categories* (2012)

## Status

Phases 0–10 of the implementation plan are complete:

- MLTT kernel with NbE and fuel-bounded checking
- Extension interface and six theory assemblies
- Parser, pretty-printer, REPL with `:check`, `:infer`, `:norm`, `:load`, `:theory`
- **145 / 145** automated tests passing (`cabal test`)

This repository implements a **type checker**, not a machine-checked metatheory. Correctness claims in the article and tests are **regression evidence**, not formal proofs.
