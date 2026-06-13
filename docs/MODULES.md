# Module index

Every library module under `src/` includes a Haddock header stating its purpose, primary reference, dependencies, and known limitations. This file is a navigable index.

## Core

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Core.Syntax` | Martin-Löf (1984) | `Core.Name` |
| `Core.Value` | NbE standard | `Core.Syntax` |
| `Core.Eval` | NbE standard | `Core.Value`, `Ext.Interface` |
| `Core.Quote` | NbE standard | `Core.Eval`, `Ext.Interface` |
| `Core.Conv` | NbE standard | `Core.Eval`, `Core.Value` |
| `Core.Check` | Bidirectional MLTT | `Core.TC`, `Ext.Interface` |
| `Core.TC` | Fuel-bounded TC monad | `Core.Context`, `Core.Error` |
| `Core.Context` | Standard contexts | `Core.Value` |
| `Core.Univ` | Predicative hierarchy | — |
| `Core.Error` | Error reporting | `Core.Syntax` |
| `Core.Name` | De Bruijn names | — |

## Extension interface

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.Interface` | Project spec Phase 2 | `Core.*` public API |

## Modal

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.Modal.ModeTheory` | Gratzer et al. (2020) | `Ext.Interface` |
| `Ext.Modal.Context` | Gratzer et al. (2020) | `Core.Context` |
| `Ext.Modal.Syntax` | Gratzer et al. (2020) | `Core.Syntax` |
| `Ext.Modal.Rules` | Gratzer et al. (2020) | `Core.Check`, `Ext.Interface` |
| `Ext.Modal.Theories` | S4 instance | `Ext.Modal.Rules` |

## Book HoTT

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.HoTT.Axiomatic` | HoTT Book Ch. 2–4 | `Ext.Interface` |
| `Ext.HoTT.HITs` | HoTT Book Ch. 6–7 | `Ext.Interface` |
| `Ext.HoTT.StdHITs` | S¹, ∥−∥, Susp | `Ext.HoTT.HITs` |

## Cubical

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.Cubical.Interval` | CCHM (2016) | `Ext.Interface` |
| `Ext.Cubical.Face` | CCHM (2016) | `Ext.Cubical.Interval` |
| `Ext.Cubical.PathType` | CCHM (2016) | `Ext.Cubical.Interval` |
| `Ext.Cubical.Comp` | CCHM (2016); Huber (2016) | `Ext.Cubical.Face` |
| `Ext.Cubical.Glue` | Angiuli et al. (2018) | `Ext.Cubical.Comp` |
| `Ext.Cubical.Conv` | Path η | `Core.Conv` |

## Opetopic

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.Opetopic.Shape` | Finster & Mimram (2017) | — |
| `Ext.Opetopic.Dim` | Finster & Mimram (2017) | — |
| `Ext.Opetopic.TreeTerm` | Finster & Mimram (2017) | `Core.Syntax` |
| `Ext.Opetopic.Frame` | Finster & Mimram (2017) | `Ext.Opetopic.Shape` |
| `Ext.Opetopic.Cell` | Finster & Mimram (2017) | `Ext.Opetopic.Frame` |
| `Ext.Opetopic.Context` | Finster & Mimram (2017) | `Core.Context` |
| `Ext.Opetopic.Rules` | Finster & Mimram (2017) | `Core.Check` |
| `Ext.Opetopic.QuoteCell` | NbE for cells | `Core.Quote` |

## Cohesive

| Module | Paper / reference | Depends on |
|--------|-------------------|------------|
| `Ext.Cohesive.ModeTheory` | Schreiber (2013) | `Ext.Modal.ModeTheory` |
| `Ext.Cohesive.Axioms` | Shulman (2018) | `Ext.Interface` |
| `Ext.Cohesive.DiffCohesive` | dc-HoTT glue | Cubical + Modal + Cohesive |

## Theories, parser, pretty

| Module | Role |
|--------|------|
| `Theories.MLTT` | Empty extension set |
| `Theories.ModalTT` | S4 modal assembly |
| `Theories.BookHoTT` | Axiomatic HoTT + HITs |
| `Theories.CubicalTT` | Full cubical bundle |
| `Theories.OpTT` | Opetopic bundle (+ stderr warning) |
| `Theories.DcHoTT` | Cohesive + cubical + modal |
| `Theories.Loader` | CLI / REPL theory selection |
| `Theories.Session` | Single active theory |
| `Parser.Lexer` | Surface lexer |
| `Parser.Core` | MLTT parser |
| `Parser.Extensions` | Extension surface forms |
| `Pretty.Core` | Term pretty-printing |
| `Pretty.Extensions` | Extension pretty-printing |

## Executable

| Module | Role |
|--------|------|
| `Main` (in `app/`) | REPL and file loader |
