-- | Book HoTT tests (axioms and standard HITs).
module Test.HoTT.Smoke where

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
import Ext.HoTT.Axiomatic (funextTerm, idEquiv, uaTerm)
import Ext.HoTT.HITs
  ( hitCtorTerm
  , hitElimTerm
  , hitPathTerm
  , hitTypeTerm
  )
import Ext.HoTT.StdHITs (circleHIT)
import Ext.Interface (withExtensions)
import Theories.BookHoTT (bookHoTTExtensions)
import Test.Hspec

hottCtx :: Ctx
hottCtx = emptyCtx

withBookHoTT :: IO a -> IO a
withBookHoTT = withExtensions bookHoTTExtensions

checkHott :: Term -> Val -> Either TypeError Term
checkHott t ty = runTC (check t ty) hottCtx

inferHott :: Term -> Either TypeError (Term, Val)
inferHott t = runTC (infer t) hottCtx

spec :: Spec
spec = describe "Ext.HoTT.Book" $ do
  it "checks ua on idEquiv : Id U Unit Unit" $
    withBookHoTT $ do
      let tm = uaTerm (idEquiv Unit)
          ty = evalClosed (Id (U LZero) Unit Unit)
      case checkHott tm ty of
        Right t | t == tm -> pure ()
        other -> expectationFailure ("unexpected ua check: " ++ show other)

  it "checks funext for pointwise refl on Nat -> Nat" $
    withBookHoTT $ do
      let arr = Pi (Name (pack "x")) Nat Nat
          f = Ann (Lam (Name (pack "x")) (Var (Ix 0))) arr
          g = Ann (Lam (Name (pack "x")) (Var (Ix 0))) arr
          h = Lam (Name (pack "x")) (Refl (Var (Ix 0)))
          tm = funextTerm f g h
          ty = evalClosed (Id arr f g)
      case checkHott tm ty of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected funext check: " ++ show other)

  it "infers S1 base and loop" $
    withBookHoTT $ do
      let base = hitCtorTerm circleHIT (Name (pack "base"))
          loop = hitPathTerm circleHIT (Name (pack "loop"))
          s1 = hitTypeTerm circleHIT
      case inferHott base of
        Right (b, v) | b == base && convClosed v (evalClosed s1) -> pure ()
        other -> expectationFailure ("unexpected S1 base: " ++ show other)
      case checkHott loop (evalClosed (Id s1 base base)) of
        Right l | l == loop -> pure ()
        other -> expectationFailure ("unexpected S1 loop: " ++ show other)

  it "recurses on S1 into Nat at base" $
    withBookHoTT $ do
      let base = hitCtorTerm circleHIT (Name (pack "base"))
          motive = Lam (Name (pack "x")) Nat
          tm =
            hitElimTerm
              circleHIT
              [motive, Zero, Refl Zero, base]
      case checkHott tm VNat of
        Right t | t == tm -> pure ()
        other -> expectationFailure ("unexpected S1 rec: " ++ show other)
