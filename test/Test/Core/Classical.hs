-- | Classical Martin-Lof type theory results (MLTT kernel).
--
-- Each test states a standard judgment and checks a concrete witness term.
-- Separate from 'CoreSpec', which covers smoke tests and normalization.
module Test.Core.Classical where

import Core.Check (checkTop, inferTop)
import Core.Conv (convClosed)
import Core.Eval (evalClosed)
import Core.Name (Ix (..))
import Core.Quote (normalize)
import Core.Syntax
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Test.Common (nm, shouldCheckOk)
import Test.Hspec

spec :: Spec
spec = describe "MLTT.Classical" $ do
  describe "functions and polymorphism" $ do
    -- Fact: polymorphic identity (Martin-Lof 1984, Pi-introduction).
    it "checks polymorphic id : Pi(A:U0). A -> A" $ do
      let a = nm "A"
          x = nm "x"
          ty = Pi a (U LZero) (Pi x (Var (Ix 0)) (Var (Ix 1)))
          tm = Lam a (Lam x (Var (Ix 0)))
      shouldCheckOk (checkTop tm (evalClosed ty))

    -- Fact: type instantiation (Pi-elimination on the domain type).
    it "instantiates polymorphic id at Nat : Nat -> Nat" $ do
      let a = nm "A"
          x = nm "x"
          polyIdTy = Pi a (U LZero) (Pi x (Var (Ix 0)) (Var (Ix 1)))
          polyId = Lam a (Lam x (Var (Ix 0)))
          idNat = App (Ann polyId polyIdTy) Nat
          arr = Pi x Nat Nat
      shouldCheckOk (checkTop idNat (evalClosed arr))

    -- Fact: function application (Pi-elimination on the argument).
    it "applies id at Nat to 0 : Nat" $ do
      let a = nm "A"
          x = nm "x"
          polyIdTy = Pi a (U LZero) (Pi x (Var (Ix 0)) (Var (Ix 1)))
          polyId = Lam a (Lam x (Var (Ix 0)))
          idNat = App (Ann polyId polyIdTy) Nat
          tm = App idNat Zero
      shouldCheckOk (checkTop tm VNat)

    -- Fact: function composition on concrete types (Phase 10: composition).
    it "checks composition (Nat -> Nat) -> (Nat -> Nat) -> Nat -> Nat" $ do
      let f = nm "f"
          g = nm "g"
          x = nm "x"
          arr = Pi (nm "a") Nat Nat
          ty = Pi f arr (Pi g arr (Pi x Nat Nat))
          tm = Lam f (Lam g (Lam x (App (Var (Ix 2)) (App (Var (Ix 1)) (Var (Ix 0))))))
      shouldCheckOk (checkTop tm (evalClosed ty))

    -- Fact: eta for functions (definitional via NbE conv).
    it "conv agrees on eta-equivalent functions Nat -> Nat" $ do
      let x = nm "x"
          f = Lam x (App (Lam x (Var (Ix 0))) (Var (Ix 0)))
          g = Lam x (Var (Ix 0))
       in convClosed (evalClosed f) (evalClosed g) `shouldBe` True

  describe "identity types" $ do
    -- Fact: reflexivity (Id-introduction).
    it "checks refl 0 : Id Nat 0 0" $ do
      shouldCheckOk (checkTop (Refl Zero) (evalClosed (Id Nat Zero Zero)))

    -- Fact: identity types are well-formed (Id-F).
    it "infers Id Nat 0 0 : Id Nat 0 0" $ do
      case inferTop (Id Nat Zero Zero) of
        Right (_, VId VNat VZero VZero) -> pure ()
        other -> expectationFailure ("unexpected Id infer: " ++ show other)

    -- Fact: Pi-type formation (Pi-F).
    it "infers Pi(x:Nat). Nat : U" $
      case inferTop (Pi (nm "x") Nat Nat) of
        Right (_, VU _) -> pure ()
        other -> expectationFailure ("unexpected Pi infer: " ++ show other)

    -- Phase 10: J-eliminator at reflexivity on Nat (constant motive).
    it "checks J on Nat at refl : Id Nat 0 0 -> Nat" $ do
      let v = nm "v"
          e = nm "e"
          tm =
            J
              Nat
              Zero
              (Lam v (Lam e Nat))
              Zero
              Zero
              (Refl Zero)
      case inferTop tm of
        Right (_, VNat) -> pure ()
        other -> expectationFailure ("unexpected J infer: " ++ show other)

  describe "sigma types" $ do
    -- Fact: dependent pairs (Sigma-introduction).
    it "checks a pair in Sigma(n:Nat). Unit" $ do
      let pairTy = Sigma (nm "n") Nat Unit
          pairTm = Pair Zero Star
      shouldCheckOk (checkTop pairTm (evalClosed pairTy))

    -- Fact: dependent pair type is well-formed (Sigma-formation).
    it "checks Sigma(n:Nat). Unit : U" $ do
      shouldCheckOk (checkTop (Sigma (nm "n") Nat Unit) (evalClosed (U LZero)))

    -- Phase 10: swap components of a non-dependent pair (Unit x Unit).
    it "checks pair swap on Sigma(_:Unit). Unit" $ do
      let p = nm "p"
          pairTy = Sigma (nm "x") Unit Unit
          swapTm = Lam p (Pair (Snd (Var (Ix 0))) (Fst (Var (Ix 0))))
      shouldCheckOk (checkTop swapTm (evalClosed (Pi p pairTy pairTy)))

  describe "natural numbers" $ do
    -- Fact: Nat is closed under zero and successor.
    it "checks 0 : Nat and 2 : Nat" $ do
      shouldCheckOk (checkTop Zero VNat)
      shouldCheckOk (checkTop (Succ (Succ Zero)) VNat)

    -- Fact: NatElim iterator computes (kernel evaluator; see CoreSpec).
    it "NatElim iterator on 1 evaluates to succ 0" $ do
      let k = nm "k"
          r = nm "r"
          tm =
            NatElim
              (Lam k Nat)
              Zero
              (Lam k (Lam r (Succ (Var (Ix 1)))))
              (Succ Zero)
          norm = normalize [] tm
       in norm `shouldBe` Succ Zero

    -- Phase 10: NatElim iterator on 3 is definitionally 3.
    it "NatElim iterator on 3 evaluates to succ succ succ 0" $ do
      let k = nm "k"
          r = nm "r"
          three = Succ (Succ (Succ Zero))
          tm =
            NatElim
              (Lam k Nat)
              Zero
              (Lam k (Lam r (Succ (Var (Ix 1)))))
              three
          norm = normalize [] tm
       in norm `shouldBe` three

  describe "universes" $ do
    -- Fact: predicative hierarchy (U0 : U1).
    it "infers U0 : U1" $ do
      case inferTop (U LZero) of
        Right (U LZero, VU (LSucc LZero)) -> pure ()
        other -> expectationFailure ("unexpected universe infer: " ++ show other)

  describe "unit and empty" $ do
    -- Fact: Unit is inhabited by star.
    it "checks star : Unit" $
      case inferTop Star of
        Right (Star, VUnit) -> pure ()
        other -> expectationFailure ("unexpected infer Unit: " ++ show other)

    -- Fact: Empty is a type in U0.
    it "infers Empty : U0" $
      case inferTop Empty of
        Right (Empty, VU LZero) -> pure ()
        other -> expectationFailure ("unexpected infer Empty: " ++ show other)

    -- Fact: Pi types classify function types (Pi-formation).
    it "checks Pi(x:Nat). Nat : U" $ do
      shouldCheckOk (checkTop (Pi (nm "x") Nat Nat) (evalClosed (U LZero)))
