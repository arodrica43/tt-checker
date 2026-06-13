-- | Modal type theory tests (S4 □).
module Test.Modal.Smoke where

import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Name (Ix (..), Name (..))
import Core.Syntax
import Core.TC (runTC)
import Core.Value (Val (..))
import Data.Text (pack)
import Ext.Interface (withExtensions)
import Ext.Modal.Context (extendModalVar, initModalCtx, pushModalLock)
import Ext.Modal.ModeTheory (Modality (..), s4BoxModality, s4ModeTheory)
import Ext.Modal.Rules (modalExtensionsFor, withActiveModeTheory)
import Ext.Modal.Syntax (modElim, modIntro, modType)
import Test.Hspec

s4Box :: Modality
s4Box = s4BoxModality

modalCtx0 :: Ctx
modalCtx0 = initModalCtx emptyCtx

withS4 :: IO a -> IO a
withS4 =
  withActiveModeTheory s4ModeTheory
    . withExtensions (modalExtensionsFor s4ModeTheory)

inferModal :: Term -> Either TypeError (Term, Val)
inferModal t = runTC (infer t) modalCtx0

checkModal :: Term -> Val -> Either TypeError Term
checkModal t ty = runTC (check t ty) modalCtx0

spec :: Spec
spec = describe "Ext.Modal.S4" $ do
  it "checks necessitation mod_box(identity) : <Nat -> Nat>_box" $
    withS4 $ do
      let arr = Pi (Name (pack "x")) Nat Nat
          ty = modType s4Box arr
          term = modIntro s4Box (Lam (Name (pack "x")) (Var (Ix 0)))
      case checkModal term (evalClosed ty) of
        Right tm | tm == term -> pure ()
        other -> expectationFailure ("unexpected check necessitation: " ++ show other)

  it "infers a box-modal variable under lock" $
    withS4 $ do
      let ctx =
            extendModalVar
              s4ModeTheory
              (pushModalLock s4Box modalCtx0)
              (Name (pack "x"))
              s4Box
              VNat
      case runTC (infer (Var (Ix 0))) ctx of
        Right (Var (Ix 0), VNat) -> pure ()
        other -> expectationFailure ("unexpected infer under lock: " ++ show other)

  it "checks the 4-axiom boxA -> box boxA" $
    withS4 $ do
      let tyTerm =
            Pi
              (Name (pack "a"))
              (modType s4Box Nat)
              (modType s4Box (modType s4Box (modType s4Box Nat)))
          term =
            Lam
              (Name (pack "a"))
              ( modIntro
                  s4Box
                  ( modIntro
                      s4Box
                      (modElim s4Box (Var (Ix 0)) (Name (pack "x")) (Var (Ix 0)))
                  )
              )
      case checkModal term (evalClosed tyTerm) of
        Right tm | tm == term -> pure ()
        other -> expectationFailure ("unexpected 4-axiom check: " ++ show other)

  it "beta-reduces modal elimination on introduction" $
    withS4 $ do
      let t =
            modElim
              s4Box
              (modIntro s4Box Zero)
              (Name (pack "x"))
              (Var (Ix 0))
      convClosed (evalClosed t) VZero `shouldBe` True
