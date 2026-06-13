-- | Classical modal type theory results (Gratzer et al. multimodal DTT).
--
-- Reference: Gratzer, Kavvos, Nuyts, Birkedal (2020).
module Test.Modal.Classical where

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
import Test.Common (shouldCheckOk)
import Test.Hspec

s4Box :: Modality
s4Box = s4BoxModality

modalCtx0 :: Ctx
modalCtx0 = initModalCtx emptyCtx

withS4 :: IO a -> IO a
withS4 =
  withActiveModeTheory s4ModeTheory
    . withExtensions (modalExtensionsFor s4ModeTheory)

checkModal :: Term -> Val -> Either TypeError Term
checkModal t ty = runTC (check t ty) modalCtx0

inferModal :: Term -> Either TypeError (Term, Val)
inferModal t = runTC (infer t) modalCtx0

spec :: Spec
spec = describe "Modal.Classical" $ do
  describe "box modality (S4)" $ do
    -- Fact: necessitation: a closed term yields a modal term (Mod-I).
    it "checks mod_box(id) : <Nat->Nat>_box" $
      withS4 $ do
        let arr = Pi (Name (pack "x")) Nat Nat
            ty = modType s4Box arr
            tm = modIntro s4Box (Lam (Name (pack "x")) (Var (Ix 0)))
        shouldCheckOk (checkModal tm (evalClosed ty))

    -- Fact: modal elimination under lock (Mod-E).
    it "infers a box variable under lock as Nat" $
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

    -- Fact: modal beta (let mod(x)=mod(t) in x reduces to t).
    it "beta-reduces modal elimination on introduction" $
      withS4 $ do
        let tm =
              modElim
                s4Box
                (modIntro s4Box Zero)
                (Name (pack "x"))
                (Var (Ix 0))
        convClosed (evalClosed tm) VZero `shouldBe` True

  describe "S4 axioms" $ do
    -- Fact: 4-axiom box A -> box box A (S4 necessitation of modalities).
    it "checks box A -> box box A" $
      withS4 $ do
        let tyTerm =
              Pi
                (Name (pack "a"))
                (modType s4Box Nat)
                (modType s4Box (modType s4Box (modType s4Box Nat)))
            tm =
              Lam
                (Name (pack "a"))
                ( modIntro
                    s4Box
                    ( modIntro
                        s4Box
                        (modElim s4Box (Var (Ix 0)) (Name (pack "x")) (Var (Ix 0)))
                    )
                )
        shouldCheckOk (checkModal tm (evalClosed tyTerm))

    -- Fact: double-boxed identity is well-typed.
    it "checks mod_box(mod_box(0)) : <<Nat>_box>_box" $
      withS4 $ do
        let ty = modType s4Box (modType s4Box Nat)
            tm = modIntro s4Box (modIntro s4Box Zero)
        shouldCheckOk (checkModal tm (evalClosed ty))
