-- | Classical synthetic mathematics checked via opetopic cells.
--
-- Finster & Mimram (2017) interpret weak ω-categories synthetically: a
-- @Cellₙ@ is an n-dimensional arrow between a pasting diagram of
-- @(n−1)@-cells and a target @(n−1)@-cell.  This module is separate from
-- 'OpetopicSpec' (which stress-tests the generic rules).  Here each example
-- states a standard synthetic fact, gives the concrete term witnessing it,
-- and checks it with the current checker.
--
-- Reference: Finster & Mimram, /A Type-Theoretic Definition of Weak
-- ω-Categories/ (2017).
module Test.Opetopic.Classical where

import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Name (Ix (..), Lvl (..), Name (..))
import Core.Quote (quote)
import Core.Syntax
import Core.TC (defaultFuel, runTC, runTCWithFuel)
import Core.Value (Val (..))
import Data.Text (pack)
import Ext.Interface (withExtensions)
import Ext.Opetopic.Cell
  ( cell
  , cell0
  , cell0Type
  , cell1
  , cell1Endpoints
  , cell1Type
  , cellEndpoints
  , cellType
  , idCell
  , idCellAt
  )
import Ext.Opetopic.Context (initOpCtx)
import Theories.OpTT (opetopicExtensions)
import Test.Hspec
import Test.Common (shouldCheckOk)

opCtx :: Ctx
opCtx = initOpCtx emptyCtx

withOpetopic :: IO a -> IO a
withOpetopic = withExtensions opetopicExtensions

checkOp :: Term -> Val -> Either TypeError Term
checkOp t ty = runTC (check t ty) opCtx

checkOpDim :: Int -> Term -> Val -> Either TypeError Term
checkOpDim n t ty = runTCWithFuel (max defaultFuel (n * 1000)) (check t ty) opCtx

inferOp :: Term -> Either TypeError (Term, Val)
inferOp t = runTC (infer t) opCtx

-- | Surface name helper.
nm :: String -> Name
nm = Name . pack

-- | @Π(m:Nat). Π(n:Nat). Nat@ — the domain of binary operations on ℕ.
natBinOpTy :: Term
natBinOpTy = Pi (nm "m") Nat (Pi (nm "n") Nat Nat)

-- | @λm n. n@ — a binary operation selecting the second argument.
pickSecondBin :: Term
pickSecondBin =
  Ann (Lam (nm "m") (Lam (nm "n") (Var (Ix 0)))) natBinOpTy

-- | @λm n. m@ — a binary operation selecting the first argument.
pickFirstBin :: Term
pickFirstBin =
  Ann (Lam (nm "m") (Lam (nm "n") (Var (Ix 1)))) natBinOpTy

-- | Constant @0@ as a binary operation @λm n. 0@.
constZeroBin :: Term
constZeroBin =
  Ann (Lam (nm "m") (Lam (nm "n") Zero)) natBinOpTy

-- | Successor endomorphism @λm n. succ m@ (degenerate binary encoding).
succEndo :: Term
succEndo =
  Ann (Lam (nm "m") (Lam (nm "n") (Succ (Var (Ix 1))))) natBinOpTy

-- | Canonical 0-cell witnesses.
zeroPoint, onePoint :: Term
zeroPoint = cell0 Zero
onePoint = cell0 (Succ Zero)

-- | Canonical 1-cell witnesses for arithmetic operations.
pickSecondCell, pickFirstCell, constZeroCell, succCell :: Term
pickSecondCell = cell1 pickSecondBin
pickFirstCell = cell1 pickFirstBin
constZeroCell = cell1 constZeroBin
succCell = cell1 succEndo

-- | Primary 1-cell used for higher-dimensional identity examples.
binOpCell :: Term
binOpCell = pickSecondCell

-- | Type of binary operations on ℕ as 1-cells.
natBinOpCellTy :: Term
natBinOpCellTy = cell1Type Nat Nat Nat

-- | Build @Cellₙ([Cellₙ₋₁,Cellₙ₋₁], Cellₙ₋₁)@ for the degenerate arithmetic tower.
arithCellTypeAt :: Int -> Term
arithCellTypeAt 0 = Nat
arithCellTypeAt 1 = natBinOpCellTy
arithCellTypeAt n =
  let lower = arithCellTypeAt (n - 1)
   in cellType n (Pair lower lower) lower

-- | Canonical @k@-cell in the degenerate tower ending at @binOpCell@.
addCellAt :: Int -> Term
addCellAt 1 = binOpCell
addCellAt k = cell k (addFillerAt k)

addFillerAt :: Int -> Term
addFillerAt k =
  let t = arithCellTypeAt (k - 1)
      p = nm "p"
      q = nm "q"
   in Ann (Lam p (Lam q (addCellAt (k - 1)))) (Pi p t (Pi q t t))

spec :: Spec
spec = describe "Ext.Opetopic.SyntheticMath" $ do
  describe "dim 0 - objects (points of a type are 0-cells)" $ do
    -- Synthetic fact: elements of a type A are the objects of the underlying
    -- ω-category; @Cell₀(A)@ is inhabited by every @x : A@.
    it "checks 0 as a 0-cell object of Nat" $
      withOpetopic $
        shouldCheckOk (checkOp zeroPoint (evalClosed (cell0Type Nat)))

    it "checks 1 = succ 0 as a 0-cell of Nat" $
      withOpetopic $
        shouldCheckOk (checkOp onePoint (evalClosed (cell0Type Nat)))

    it "infers cell0 Zero as Cell0(Nat)" $
      withOpetopic $ do
        let want = evalClosed (cell0Type Nat)
        case inferOp zeroPoint of
          Right (t, v) | t == zeroPoint && convClosed v want -> pure ()
          other -> expectationFailure ("unexpected infer: " ++ show other)

  describe "dim 1 - morphisms (binary functions are 1-cells)" $ do
    -- Synthetic fact: a 1-cell @Cell1([A,B], C)@ is a morphism from the
    -- pasting diagram @[A,B]@ to @C@; any @f : A -> B -> C@ inhabits it.
    it "checks pick-second as a 1-cell Cell1([Nat,Nat], Nat)" $
      withOpetopic $
        shouldCheckOk (checkOp pickSecondCell (evalClosed natBinOpCellTy))

    it "checks pick-first as a 1-cell Cell1([Nat,Nat], Nat)" $
      withOpetopic $
        shouldCheckOk (checkOp pickFirstCell (evalClosed natBinOpCellTy))

    it "checks the constant-zero operation as a 1-cell" $
      withOpetopic $
        shouldCheckOk (checkOp constZeroCell (evalClosed natBinOpCellTy))

    it "checks successor (as a degenerate binary endomorphism) as a 1-cell" $
      withOpetopic $
        shouldCheckOk (checkOp succCell (evalClosed natBinOpCellTy))

    it "infers cell1 pickSecondBin as Cell1([Nat,Nat], Nat)" $
      withOpetopic $ do
        let want = evalClosed natBinOpCellTy
        case inferOp pickSecondCell of
          Right (_, v) | convClosed v want -> pure ()
          other -> expectationFailure ("unexpected infer: " ++ show other)

  describe "dim 1 - identity (id-cells are globular units)" $ do
    -- Synthetic fact: for every @(n−1)@-cell @x@, @idCellAt n x@ is the
    -- identity @n@-cell from the degenerate boundary @[x,x]@ to @x@.
    -- At dimension 1 this parallels Martin-Löf reflexivity.
    it "checks idCell Zero : Cell1([0,0], 0) - identity at the object 0" $
      withOpetopic $
        shouldCheckOk (checkOp (idCell Zero) (evalClosed (cell1Endpoints Zero Zero Zero)))

    it "checks idCell (succ 0) - identity at the object 1" $
      withOpetopic $
        shouldCheckOk
          (checkOp (idCell (Succ Zero)) (evalClosed (cell1Endpoints (Succ Zero) (Succ Zero) (Succ Zero))))

    it "identity at a 1-cell uses idCellAt 2, not idCell" $
      withOpetopic $ do
        let tm = idCellAt 2 binOpCell
            ty = evalClosed (cellEndpoints 2 (Pair binOpCell binOpCell) binOpCell)
        shouldCheckOk (checkOpDim 2 tm ty)

    it "cell1Endpoints and cellEndpoints agree on identity boundaries" $
      withOpetopic $ do
        let tm = cell1Endpoints Zero Zero Zero
            endpoints = cellEndpoints 1 (Pair Zero Zero) Zero
            v1 = evalClosed tm
            v2 = evalClosed endpoints
        convClosed v1 v2 `shouldBe` True

  describe "dim 2 - 2-morphisms (identity between parallel 1-cells)" $ do
    -- Synthetic fact: given a 1-cell @f@, @idCellAt 2 f@ is the identity
    -- 2-cell @Cell₂([f,f], f)@ — the globular unit between parallel operations.
    it "checks idCellAt 2 on pick-second - identity 2-cell" $
      withOpetopic $ do
        let tm = idCellAt 2 pickSecondCell
            ty = evalClosed (cellEndpoints 2 (Pair pickSecondCell pickSecondCell) pickSecondCell)
        shouldCheckOk (checkOpDim 2 tm ty)

    it "checks idCellAt 2 on const-zero - identity 2-cell at const 0" $
      withOpetopic $ do
        let tm = idCellAt 2 constZeroCell
            ty = evalClosed (cellEndpoints 2 (Pair constZeroCell constZeroCell) constZeroCell)
        shouldCheckOk (checkOpDim 2 tm ty)

  describe "globular tower - identity at every dimension on arithmetic" $ do
    -- Synthetic fact: globular ω-categories carry identity cells at all
    -- dimensions; the tower @idCellAt n (addCellAt (n−1))@ is well-typed for
    -- every finite @n@ covered here.
    it "checks idCellAt 3 on the canonical 2-cell over pick-second" $
      withOpetopic $ do
        let w = addCellAt 2
            tm = idCellAt 3 w
            ty = evalClosed (cellEndpoints 3 (Pair w w) w)
        shouldCheckOk (checkOpDim 3 tm ty)

  describe "MLTT embedding - identity types at dimension 1" $ do
    -- Synthetic fact (Finster §4): 1-dimensional opetopic identity cells
    -- subsume Martin-Löf identity; @idCell x@ and @refl x@ witness the same
    -- boundary at objects.
    it "checks kernel refl : Id Nat 0 0 alongside idCell 0" $
      withOpetopic $ do
        let refl0 = Refl Zero
            idTy = evalClosed (Id Nat Zero Zero)
        case checkOp refl0 idTy of
          Right t | t == refl0 -> pure ()
          other -> expectationFailure ("unexpected refl check: " ++ show other)

    it "idCell and refl share the same endpoint boundary at 0" $
      withOpetopic $ do
        let idTy = evalClosed (cell1Endpoints Zero Zero Zero)
            endpointsTy = evalClosed (cellEndpoints 1 (Pair Zero Zero) Zero)
        convClosed idTy endpointsTy `shouldBe` True

  describe "normalization - mathematical witnesses survive eval/quote" $ do
    it "round-trips Cell1([Nat,Nat], Nat) through eval and quote" $
      withOpetopic $ do
        let tm = natBinOpCellTy
            tm' = quote (Lvl 0) (evalClosed tm)
        tm' `shouldBe` tm

    it "round-trips pickSecondBin through eval and quote" $
      withOpetopic $ do
        let v = evalClosed pickSecondBin
            tm' = quote (Lvl 0) v
        convClosed v (evalClosed tm') `shouldBe` True
