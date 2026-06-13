# Test suite

The automated test suite lives in `test/Test/` and is run via:

```bash
cabal test
```

**Last verified count:** 145 examples, 0 failures (HSpec via `tasty-hspec`).

## Structure

| Module | Group | Purpose |
|--------|-------|---------|
| `Test.Core.Smoke` | `Core.MLTT` | Kernel smoke tests |
| `Test.Core.Classical` | `MLTT.Classical` | Standard MLTT judgments |
| `Test.Interface.Spec` | `Ext.Interface` | Extension registry |
| `Test.Modal.Smoke` | `Ext.Modal.S4` | Modal extension |
| `Test.Modal.Classical` | `Modal.Classical` | S4 modal math |
| `Test.HoTT.Smoke` | `Ext.HoTT.Book` | Book HoTT extension |
| `Test.HoTT.Classical` | `HoTT.Classical` | ua, funext, HITs |
| `Test.Cubical.Smoke` | `Ext.Cubical.TT` | Cubical extension |
| `Test.Cubical.Classical` | `Cubical.Classical` | Paths, comp, Glue |
| `Test.Opetopic.Smoke` | `Ext.Opetopic.TT` | Cells dim 0–10 |
| `Test.Opetopic.Classical` | `Ext.Opetopic.SyntheticMath` | Synthetic ω-category facts |
| `Test.Cohesive.Spec` | `Ext.Cohesive.dc-HoTT` | Flat, cohesion axioms |
| `Test.Theories.Spec` | `Theories.Loader` | Six theory loads |
| `Test.Parser.Spec` | `Parser` | Parse / pretty round-trip |

Shared helpers: `Test.Common` (`shouldCheckOk`, `shouldInferAs`, `nm`).

## Evidence by theory

### MLTT (must pass in all theories)

- Polymorphic identity `Π(A:U₀). A → A`
- Function composition on `Nat → Nat`
- `NatElim` iterator reduction (on 1 and 3)
- Identity types, `J` at reflexivity on `Nat`
- Σ types and pair swap on `Unit × Unit`
- Universe hierarchy `U₀ : U₁`

### Modal (S4 □)

- Necessitation `mod_box(λx.x) : ⟨Nat → Nat⟩_□`
- Variable under lock
- 4-axiom `□A → □□A`
- Modal β reduction

### Book HoTT

- `ua(idEquiv Unit) : Id U Unit Unit`
- `funext` on `Nat → Nat`
- S¹ base, loop, recursion into `Nat`
- Propositional truncation unit constructor
- Suspension generators

### Cubical

- Path application β at `I0` / `I1`
- Path η
- `hcomp` / `comp` on empty faces
- `Glue` and `ua` type formation

### Opetopic

- `Cellₙ` type formation and introductions for n = 1…10
- `id-cell` at each dimension
- Eval / quote round-trips
- Synthetic: binary ops as 1-cells, globular identities

### dc-HoTT

- Flat modality on `Nat`
- Shape-product and infinitesimal-interval axioms (inferred)
- Five cohesive modalities in mode theory

### Infrastructure

- Extension register / dispatch / duplicate rejection
- All six `--theory=` names parse and load
- MLTT loads zero extensions; modal and dc-HoTT load non-empty sets
- No theory ID combines cubical and opetopic flags

### Parser / pretty

- `lam(A:U0). lam(x:A). x` parses with correct binder names
- Modal `box Nat`, `mod box (0)`
- `renderTerm Nat` contains expected text

## What tests do **not** prove

- Semantic soundness relative to mathematical models
- Completeness of surface syntax
- Performance or fuel bounds for all possible user terms
- REPL interactive behavior (not covered by HSpec)

Run a single group (example):

```bash
cabal test --test-options="--match 'MLTT.Classical'"
```
