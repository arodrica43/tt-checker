-- | Cohesion axioms as propositional rules.
--
-- Corresponds to Shulman (2018) real-cohesive HoTT.
--
-- Dependencies: 'Ext.Cohesive.ModeTheory', 'Ext.Interface', 'Ext.Modal.Syntax'.
--
-- Known limitations: axioms are opaque postulates (no computational rules).
module Ext.Cohesive.Axioms
  ( cohesionMonoTag
  , shapeProductPreserveTag
  , flatPullbackTag
  , sharpIdempotentTag
  , discreteIsFlatModalTag
  , infIntervalTag
  , cohesionMonoTerm
  , shapeProductPreserveTerm
  , flatPullbackTerm
  , sharpIdempotentTerm
  , discreteIsFlatModalTerm
  , infIntervalTerm
  , cohesionAxiomExtensions
  , registerCohesionAxioms
  , checkCohesionConsistency
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Check (infer)
import Core.Context (ctxEnv, ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (eval)
import Core.Name (Ix (..), Name (..))
import Core.Quote (quote)
import Core.Syntax (ExtTag (..), Term (..))
import Core.TC (TC, getCtx)
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Data.Text (Text, pack)
import Ext.Cohesive.ModeTheory
  ( flatModality
  , infShapeModality
  , shapeModality
  , sharpModality
  )
import Ext.Interface
  ( TheoryExtension (..)
  , extOpaqueConv
  , extPassthroughEval
  , extPassthroughQuote
  , registerExtension
  )
import Ext.Modal.Syntax (modType)
import Prettyprinter (Doc, pretty, (<+>))

cohesionMonoTag :: ExtTag
cohesionMonoTag = ExtTag "coh:cohesion-mono"

shapeProductPreserveTag :: ExtTag
shapeProductPreserveTag = ExtTag "coh:shape-product"

flatPullbackTag :: ExtTag
flatPullbackTag = ExtTag "coh:flat-pullback"

sharpIdempotentTag :: ExtTag
sharpIdempotentTag = ExtTag "coh:sharp-idempotent"

discreteIsFlatModalTag :: ExtTag
discreteIsFlatModalTag = ExtTag "coh:discrete-flat-modal"

infIntervalTag :: ExtTag
infIntervalTag = ExtTag "coh:inf-interval"

cohesionMonoTerm :: Term
cohesionMonoTerm = ExtTerm cohesionMonoTag []

shapeProductPreserveTerm :: Term
shapeProductPreserveTerm = ExtTerm shapeProductPreserveTag []

flatPullbackTerm :: Term
flatPullbackTerm = ExtTerm flatPullbackTag []

sharpIdempotentTerm :: Term
sharpIdempotentTerm = ExtTerm sharpIdempotentTag []

discreteIsFlatModalTerm :: Term
discreteIsFlatModalTerm = ExtTerm discreteIsFlatModalTag []

infIntervalTerm :: Term
infIntervalTerm = ExtTerm infIntervalTag []

cohesionAxiomExtensions :: [TheoryExtension]
cohesionAxiomExtensions =
  [ cohesionMonoExtension
  , shapeProductPreserveExtension
  , flatPullbackExtension
  , sharpIdempotentExtension
  , discreteIsFlatModalExtension
  , infIntervalExtension
  ]

registerCohesionAxioms :: IO ()
registerCohesionAxioms = mapM_ registerExtension cohesionAxiomExtensions

checkCohesionConsistency :: TC ()
checkCohesionConsistency =
  mapM_ checkAxiomConstant
    [ cohesionMonoTag
    , shapeProductPreserveTag
    , flatPullbackTag
    , sharpIdempotentTag
    , discreteIsFlatModalTag
    , infIntervalTag
    ]
  where
    checkAxiomConstant tag = do
      _ <- infer (ExtTerm tag [])
      pure ()

nameA :: Name
nameA = Name (pack "A")

nameB :: Name
nameB = Name (pack "B")

nameC :: Name
nameC = Name (pack "C")

u0 :: Term
u0 = U LZero

-- | @Π(A:U). (♭A → A)@ — flat counit exists for all types.
cohesionMonoType :: Term
cohesionMonoType =
  Pi
    nameA
    u0
    ( Pi
        (Name (pack "x"))
        (modType flatModality (Var (Ix 0)))
        (Var (Ix 1))
    )

-- | @Π(A:U). Π(B:U). ʃ(A×B) ≡ ʃ(A)×ʃ(B)@.
shapeProductPreserveType :: Term
shapeProductPreserveType =
  Pi
    nameA
    u0
    ( Pi
        nameB
        u0
        ( Id
            u0
            (modType shapeModality (Pair (Var (Ix 1)) (Var (Ix 0))))
            ( Pair
                (modType shapeModality (Var (Ix 1)))
                (modType shapeModality (Var (Ix 0)))
            )
        )
    )

-- | @Π(A:U). Π(B:U). Π(C:U). (C → A×B) → ♭C → ♭A×♭B@ — pullback stability.
flatPullbackType :: Term
flatPullbackType =
  Pi
    nameA
    u0
    ( Pi
        nameB
        u0
        ( Pi
            nameC
            u0
            ( Pi
                (Name (pack "p"))
                (Pi (Name (pack "c")) (Var (Ix 0)) (Pair (Var (Ix 2)) (Var (Ix 1))))
                ( Pi
                    (Name (pack "z"))
                    (modType flatModality (Var (Ix 0)))
                    ( Pair
                        (modType flatModality (Var (Ix 2)))
                        (modType flatModality (Var (Ix 1)))
                    )
                )
            )
        )
    )

-- | @Π(A:U). ♯♯A ≡ ♯A@.
sharpIdempotentType :: Term
sharpIdempotentType =
  Pi
    nameA
    u0
    ( Id
        u0
        (modType sharpModality (modType sharpModality (Var (Ix 0))))
        (modType sharpModality (Var (Ix 0)))
    )

-- | @Π(A:U). ♭A ≡ A@ for discrete @A@ (axiom without a discrete predicate).
discreteIsFlatModalType :: Term
discreteIsFlatModalType =
  Pi
    nameA
    u0
    ( Id u0 (modType flatModality (Var (Ix 0))) (Var (Ix 0)) )

-- | @Π(A:U). ℑ(A) ≡ * × (A ≡ A)@ — infinitesimal interval data.
infIntervalType :: Term
infIntervalType =
  Pi
    nameA
    u0
    ( Id
        u0
        (modType infShapeModality (Var (Ix 0)))
        (Pair Star (Id u0 (Var (Ix 0)) (Var (Ix 0))))
    )

cohesionMonoExtension :: TheoryExtension
cohesionMonoExtension = axiomExtension cohesionMonoTag cohesionMonoType "cohesionMono"

shapeProductPreserveExtension :: TheoryExtension
shapeProductPreserveExtension =
  axiomExtension shapeProductPreserveTag shapeProductPreserveType "shapeProductPreserve"

flatPullbackExtension :: TheoryExtension
flatPullbackExtension = axiomExtension flatPullbackTag flatPullbackType "flatPullback"

sharpIdempotentExtension :: TheoryExtension
sharpIdempotentExtension = axiomExtension sharpIdempotentTag sharpIdempotentType "sharpIdempotent"

discreteIsFlatModalExtension :: TheoryExtension
discreteIsFlatModalExtension =
  axiomExtension discreteIsFlatModalTag discreteIsFlatModalType "discreteIsFlatModal"

infIntervalExtension :: TheoryExtension
infIntervalExtension = axiomExtension infIntervalTag infIntervalType "infInterval"

axiomExtension :: ExtTag -> Term -> Text -> TheoryExtension
axiomExtension tag tyTerm label =
  TheoryExtension
    { extTag = tag
    , extCheck = checkAxiom tag tyTerm label
    , extInfer = inferAxiom tag tyTerm
    , extEval = extPassthroughEval
    , extConv = extOpaqueConv
    , extQuote = extPassthroughQuote
    , extCtxOp = const (pure . id)
    , extPretty = prettyAxiom label
    }

checkAxiom :: ExtTag -> Term -> Text -> ExtTag -> [Term] -> Val -> TC Term
checkAxiom tag tyTerm _ _ [] ty = do
  ctx <- getCtx
  let expectedVal = eval (ctxEnv ctx) tyTerm
  unless (conv (ctxSize ctx) expectedVal ty) $
    throwError
      TypeMismatch
        { expected = quote (ctxSize ctx) expectedVal
        , got = ExtTerm tag []
        , context = ctx
        }
  pure (ExtTerm tag [])
checkAxiom _ _ label extTag' args _ =
  throwError
    ( ExtensionError
        extTag'
        ( label
            <> " expects no arguments, got "
            <> pack (show (length args))
        )
    )

inferAxiom :: ExtTag -> Term -> ExtTag -> [Term] -> TC (Term, Val)
inferAxiom tag tyTerm _ [] = do
  ctx <- getCtx
  let v = eval (ctxEnv ctx) tyTerm
  pure (ExtTerm tag [], v)
inferAxiom _ _ tag args =
  throwError (ExtensionError tag ("axiom expects no arguments, got " <> pack (show (length args))))

prettyAxiom :: Text -> ExtTag -> [Doc ann] -> Doc ann
prettyAxiom label _ [] = pretty label
prettyAxiom label _ docs = pretty label <+> pretty (length docs)
