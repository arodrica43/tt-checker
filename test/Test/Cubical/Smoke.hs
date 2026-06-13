-- | Cubical type theory tests.
module Test.Cubical.Smoke where

import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Name (Name (..))
import Core.Syntax
import Core.TC (runTC)
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Data.Text (pack)
import Ext.Cubical.Comp (hcomp)
import Ext.Cubical.Conv (registerCubicalConv)
import Ext.Cubical.Face (faceBot)
import Ext.Cubical.Interval (i0Term, initCubCtx)
import Ext.Cubical.PathType (pathAbs, pathApp, pathType)
import Ext.Interface (withExtensions)
import Theories.CubicalTT (cubicalExtensions)
import Test.Hspec

cubCtx :: Ctx
cubCtx = initCubCtx emptyCtx

withCubical :: IO a -> IO a
withCubical action =
  withExtensions cubicalExtensions $
    registerCubicalConv >> action

checkCub :: Term -> Val -> Either TypeError Term
checkCub t ty = runTC (check t ty) cubCtx

inferCub :: Term -> Either TypeError (Term, Val)
inferCub t = runTC (infer t) cubCtx

spec :: Spec
spec = describe "Ext.Cubical.TT" $ do
  it "beta-reduces path application at I0" $
    withCubical $ do
      let i = Name (pack "i")
          tm = pathApp (pathAbs i Zero) i0Term
      convClosed (evalClosed tm) (evalClosed Zero) `shouldBe` True

  it "checks hcomp into Nat at the base" $
    withCubical $ do
      let tm = hcomp Nat faceBot (pathAbs (Name (pack "i")) Zero) Zero
      case checkCub tm VNat of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected hcomp check: " ++ show other)

  it "checks a constant PathP over Unit" $
    withCubical $ do
      let fam = Lam (Name (pack "i")) Unit
          tm = pathType fam Star Star
      case checkCub tm (evalClosed (U LZero)) of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected PathP check: " ++ show other)

  it "checks path abstraction for refl on Unit" $
    withCubical $ do
      let fam = Lam (Name (pack "i")) Unit
          ty = evalClosed (pathType fam Star Star)
          tm = pathAbs (Name (pack "i")) Star
      case checkCub tm ty of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected path-abs check: " ++ show other)
