-- | Classical cubical type theory results (paths, composition, Glue).
--
-- Reference: Cohen, Coquand, Huber, Mortberg (2016); Angiuli et al. (2018).
module Test.Cubical.Classical where

import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Name (Ix (..), Name (..))
import Core.Syntax
import Core.TC (runTC)
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Data.Text (pack)
import Ext.Cubical.Comp (comp, hcomp)
import Ext.Cubical.Conv (registerCubicalConv)
import Ext.Cubical.Face (faceBot)
import Ext.Cubical.Glue (glueType, uaTerm)
import Ext.Cubical.Interval (i0Term, i1Term, initCubCtx)
import Ext.Cubical.PathType (pathAbs, pathApp, pathType)
import Ext.Interface (withExtensions)
import Theories.CubicalTT (cubicalExtensions)
import Test.Common (shouldCheckOk)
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
spec = describe "Cubical.Classical" $ do
  describe "PathP (paths)" $ do
    -- Fact: path types classify equality (CCHM PathP formation).
    it "checks PathP (i.Unit) star star : U" $
      withCubical $ do
        let i = Name (pack "i")
            fam = Lam i Unit
            tm = pathType fam Star Star
        shouldCheckOk (checkCub tm (evalClosed (U LZero)))

    -- Fact: constant paths witness reflexivity (path abstraction).
    it "checks refl on Unit as a path abstraction" $
      withCubical $ do
        let i = Name (pack "i")
            fam = Lam i Unit
            ty = evalClosed (pathType fam Star Star)
            tm = pathAbs i Star
        shouldCheckOk (checkCub tm ty)

    -- Fact: path application beta at endpoints (computational path beta).
    it "beta-reduces path application at I0 and I1" $
      withCubical $ do
        let i = Name (pack "i")
            p = pathAbs i Star
        convClosed (evalClosed (pathApp p i0Term)) (evalClosed Star) `shouldBe` True
        convClosed (evalClosed (pathApp p i1Term)) (evalClosed Star) `shouldBe` True

    -- Fact: eta for paths (Cubical path eta via conv override).
    it "eta-converts a path to i. p @ i" $
      withCubical $ do
        let i = Name (pack "i")
            p = pathAbs i Star
            q = pathAbs i (pathApp p (Var (Ix 0)))
        convClosed (evalClosed p) (evalClosed q) `shouldBe` True

  describe "homogeneous composition" $ do
    -- Fact: hcomp fills a partial tube over a type (Kan composition).
    it "checks hcomp into Nat with empty face" $
      withCubical $ do
        let i = Name (pack "i")
            tm = hcomp Nat faceBot (pathAbs i Zero) Zero
        shouldCheckOk (checkCub tm VNat)

    -- Fact: hcomp on Unit with constant tube is the base point.
    it "hcomp on Unit with empty face is star" $
      withCubical $ do
        let i = Name (pack "i")
            tm = hcomp Unit faceBot (pathAbs i Star) Star
        convClosed (evalClosed tm) (evalClosed Star) `shouldBe` True

  describe "heterogeneous composition" $ do
    -- Fact: comp agrees with hcomp on empty faces (current kernel alias).
    it "comp on Unit with empty face evaluates to star" $
      withCubical $ do
        let i = Name (pack "i")
            tm = comp i Unit faceBot (pathAbs i Star) Star
        convClosed (evalClosed tm) (evalClosed Star) `shouldBe` True

  describe "Glue and univalence" $ do
    -- Fact: Glue types are well-formed (computational univalence infrastructure).
    it "infers Glue(Unit, Unit) : U" $
      withCubical $ do
        case inferCub (glueType faceBot Unit Unit Unit) of
          Right (_, VU _) -> pure ()
          other -> expectationFailure ("unexpected Glue infer: " ++ show other)

    -- Fact: ua(e) builds a Glue type (computational univalence seed).
    it "infers ua(Unit) : U" $
      withCubical $ do
        case inferCub (uaTerm Unit) of
          Right (_, VU _) -> pure ()
          other -> expectationFailure ("unexpected ua infer: " ++ show other)
