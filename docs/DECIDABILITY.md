# Decidability and termination

This document states what **tt-checker actually guarantees** in code, and what remains **outside** the scope of the implementation.

> **Important:** Nothing in this repository constitutes a formal metatheory proof (no Coq/Agda development, no formalized normalization-by-evaluation soundness theorem). The claims below refer to **engineering measures** and **regression tests**.

## 1. Type checking terminates on all inputs (fuel-bounded)

**Mechanism:** `Core.TC.tickFuel` decrements an `Int` counter on each recursive checking step. When the counter reaches zero, checking aborts with:

```
InternalError "fuel exhausted"
```

**Defaults:**

- `Core.TC.defaultFuel = 10000`
- REPL / CLI override via `--fuel=N` (`Theories.Loader.parseFuelFromArgs`)

**Evidence:** Every `infer` / `check` path in the kernel calls `tickFuel` at entry (see `Core.Check.infer`, `Core.Check.check`). Extensions use the same `TC` monad.

**Limitation:** Fuel bounding is a **conservative approximation**. A term may be well-typed yet fail if the fuel budget is too small (Opetopic tests use elevated fuel for high cell dimensions via `runTCWithFuel`).

## 2. Definitional equality on MLTT + extensions (NbE)

**Mechanism:**

1. `Core.Eval` evaluates terms to values (weak head normal forms + closures).
2. `Core.Quote` reifies values to normal terms.
3. `Core.Conv.conv` compares values structurally; neutral and canonical forms only.

**η rules implemented in kernel:** Π (functions), Σ (pairs), `Unit`.

**Evidence:** Tests `convClosed agrees on identical normal forms`, `conv agrees on eta-equivalent functions Nat -> Nat`, `NatElim reduces a successor case`.

## 3. Modal TT

**β rule:** Modal elimination on introduction reduces (`modElim` / `modIntro`). Test: `beta-reduces modal elimination on introduction`.

**Conversion:** Modal extension nodes use structural / opaque rules in `Ext.Modal.Rules` (`convModType`, etc.).

**Context:** Modal variables require locks (`Ext.Modal.Context`); test `infers a box-modal variable under lock`.

## 4. Book HoTT

**Axioms:** `ua` and `funext` are **opaque** — they compare equal only when tags and arguments match (`extOpaqueConv`). No reduction rules.

**Evidence:** Tests check that `ua(idEquiv Unit)` and `funext` examples type-check; they do **not** claim computational univalence.

## 5. Cubical TT

**Computational rules implemented:**

- Path application β at endpoints (`beta-reduces path application at I0`)
- Path η via `Ext.Cubical.Conv` hook (`eta-converts a path to i. p @ i`)

**Documented simplifications** (`Ext.Cubical.Comp`):

- `hcomp` on constant types only
- `comp` returns the base for the current implementation
- `unglue` is opaque (`Ext.Cubical.Glue`)

**Face formulas:** `Ext.Cubical.Interval.normalizeI` produces DNF; satisfiability is decidable on finite atomic constraints.

**Reference for full cubical conversion decidability:** Huber (2016), Section 5 — cited in `Ext.Cubical.Comp` Haddock; the **formal proof is not mechanized here**.

## 6. Opetopic TT

**Mechanism:** Compatibility and composition on **finite trees** (`Ext.Opetopic.Shape`, `Ext.Opetopic.Cell`).

**Evidence:** Tests for `Cellₙ` formation and introduction for n = 1…10; synthetic math tests for arithmetic cells.

**Warning at load:** `Theories.OpTT` prints to stderr that metatheory is not fully verified.

## 7. dc-HoTT (cohesive)

**Mechanism:** Cohesion axioms are postulates (`Ext.Cohesive.Axioms`) — no reduction with `comp`.

**Evidence:** Tests infer axiom terms and flat modality formation; round-trip eval/quote on `flatNat`.

## 8. Universe consistency

**Mechanism:**

- `U i : U (i+1)` via `Core.Univ`
- `checkUniv` prevents `U : U`
- Cumulative lifting only in the direction documented in `Core.Univ`

**Evidence:** Test `infers U0 : U1`. No test claims impossibility of `⊥` — consistency is inherited from the literature for each fragment, not reproved here.

## Summary table

| Claim | Verified by | Not verified by |
|-------|-------------|-----------------|
| TC terminates | Fuel counter | Formal totality proof |
| MLTT β/η | Unit tests + NbE | Subject reduction theorem |
| Modal β | Unit tests | Modal conservativity proof |
| Cubical path β/η | Unit tests | Full comp/Glue correctness |
| HoTT axioms consistent | — | Model theory / formal proof |
| Opetopic sound | Finite-tree tests | ω-category coherence proof |
| No `False` in any theory | — | Global consistency proof |
