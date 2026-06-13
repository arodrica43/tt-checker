-- | MLTT kernel correctness tests.
module Test.Core.Smoke where

import Core.Check (checkTop, inferTop)
import Core.Conv (convClosed)
import Core.Eval (evalClosed)
import Core.Name (Ix (..), Name (..))
import Core.Quote (normalize)
import Core.Syntax
import Core.Value
import Data.Text (pack)
import Test.Hspec

spec :: Spec
spec = describe "Core.MLTT" $ do
  it "infers the unit element" $
    case inferTop Star of
      Right (Star, VUnit) -> pure ()
      other -> expectationFailure ("unexpected infer Star: " ++ show other)

  it "checks identity on Nat" $
    let term = Lam (Name (pack "x")) (Var (Ix 0))
        ty = VPi VNat (Closure ([], Nat))
     in case checkTop term ty of
          Right t | t == term -> pure ()
          other -> expectationFailure ("unexpected check id: " ++ show other)

  it "infers Succ Zero : Nat" $
    case inferTop (Succ Zero) of
      Right (Succ Zero, VNat) -> pure ()
      other -> expectationFailure ("unexpected infer succ: " ++ show other)

  it "NatElim reduces a successor case" $
    let tm =
          NatElim
            (Lam (Name (pack "n")) Nat)
            Zero
            (Lam (Name (pack "n")) (Lam (Name (pack "r")) (Succ (Var (Ix 1)))))
            (Succ Zero)
        norm = normalize [] tm
     in norm `shouldBe` Succ Zero

  it "convClosed agrees on identical normal forms" $
    convClosed (evalClosed (Succ Zero)) (evalClosed (Succ Zero)) `shouldBe` True
