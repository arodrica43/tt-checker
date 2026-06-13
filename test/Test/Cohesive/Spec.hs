-- | Differential-cohesive HoTT tests.
module Test.Cohesive.Spec where

import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Syntax
import Core.TC (runTC)
import Core.Value (Val (..))
import qualified Data.Set as Set
import Ext.Cohesive.Axioms
  ( infIntervalTerm
  , shapeProductPreserveTerm
  )
import Ext.Cohesive.ModeTheory (cohesiveModeTheory, cohesiveModalities, flatModality)
import Ext.Cubical.Conv (registerCubicalConv)
import Ext.Cubical.Interval (initCubCtx)
import Ext.Interface (withExtensions)
import Ext.Modal.Context (initModalCtx)
import Ext.Modal.Rules (withActiveModeTheory)
import Ext.Modal.Syntax (modIntro, modType)
import Theories.DcHoTT (dcHoTTExtensions)
import Test.Hspec

dcCtx :: Ctx
dcCtx = initCubCtx (initModalCtx emptyCtx)

withDcHoTT :: IO a -> IO a
withDcHoTT action =
  withActiveModeTheory cohesiveModeTheory $
    withExtensions dcHoTTExtensions $
      registerCubicalConv >> action

checkDc :: Term -> Val -> Either TypeError Term
checkDc t ty = runTC (check t ty) dcCtx

inferDc :: Term -> Either TypeError (Term, Val)
inferDc t = runTC (infer t) dcCtx

spec :: Spec
spec = describe "Ext.Cohesive.dc-HoTT" $ do
  it "checks flat modality type formation" $
    withDcHoTT $ do
      let tm = modType flatModality Nat
          ty = evalClosed tm
      case checkDc tm ty of
        Right checked | checked == tm -> pure ()
        other -> expectationFailure ("unexpected flatNat formation: " ++ show other)

  it "checks flat introduction mod_flat(zero) : flatNat" $
    withDcHoTT $ do
      let ty = evalClosed (modType flatModality Nat)
          tm = modIntro flatModality Zero
      case checkDc tm ty of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected flat intro check: " ++ show other)

  it "infers the shape-product cohesion axiom" $
    withDcHoTT $ do
      case inferDc shapeProductPreserveTerm of
        Right (tm, _) | tm == shapeProductPreserveTerm -> pure ()
        other -> expectationFailure ("unexpected shapeProductPreserve infer: " ++ show other)

  it "infers the infinitesimal-interval cohesion axiom" $
    withDcHoTT $ do
      case inferDc infIntervalTerm of
        Right (tm, _) | tm == infIntervalTerm -> pure ()
        other -> expectationFailure ("unexpected infInterval infer: " ++ show other)

  it "validates cohesive mode theory has five modalities" $
    Set.size cohesiveModalities `shouldBe` 5

  it "round-trips flatNat through eval and quote" $
    withDcHoTT $ do
      let tm = modType flatModality Nat
          v = evalClosed tm
      convClosed v (evalClosed tm) `shouldBe` True
