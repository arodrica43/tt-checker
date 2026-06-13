-- | Opetopic type theory tests.
module Test.Opetopic.Smoke where

import Control.Monad (forM_)
import Core.Check (check, infer)
import Core.Context (Ctx, emptyCtx)
import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Eval (evalClosed)
import Core.Name (Ix (..), Lvl (..), Name (..))
import Core.Quote (quote)
import Core.Syntax
import Core.TC (defaultFuel, runTC, runTCWithFuel)
import Core.Univ (Level (..))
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

opCtx :: Ctx
opCtx = initOpCtx emptyCtx

withOpetopic :: IO a -> IO a
withOpetopic = withExtensions opetopicExtensions

checkOp :: Term -> Val -> Either TypeError Term
checkOp t ty = runTC (check t ty) opCtx

-- | Fuel budget for checking deep cell-type towers (default 10k is too small from dim ~10).
checkOpDim :: Int -> Term -> Val -> Either TypeError Term
checkOpDim n t ty = runTCWithFuel (opFuel n) (check t ty) opCtx

opFuel :: Int -> Int
opFuel n = max defaultFuel (n * 1000)

inferOp :: Term -> Either TypeError (Term, Val)
inferOp t = runTC (infer t) opCtx

natBinary :: Term
natBinary =
  let x = Name (pack "x")
      y = Name (pack "y")
      arr = Pi x Nat (Pi y Nat Nat)
   in Ann (Lam x (Lam y (Var (Ix 0)))) arr

-- | Cell-type tower: Cell₀(Nat), Cell₁([Nat,Nat],Nat), Cell₂([Cell₁,...],Cell₁), …
cellTypeAt :: Int -> Term
cellTypeAt 0 = Nat
cellTypeAt 1 = cell1Type Nat Nat Nat
cellTypeAt n =
  let t = cellTypeAt (n - 1)
   in cellType n (Pair t t) t

-- | Constant binary filler inhabiting Cellₙ([Cellₙ₋₁,Cellₙ₋₁],Cellₙ₋₁).
--
-- * dim 1: endpoints are 0-types (Nat); return a 0-cell witness.
-- * dim n > 1: endpoints are (n−1)-cell types; return the target (n−1)-type former.
cellIntroFiller :: Int -> Term
cellIntroFiller 1 =
  let p = Name (pack "p")
      q = Name (pack "q")
   in Ann (Lam p (Lam q (Var (Ix 0)))) (Pi p Nat (Pi q Nat Nat))
cellIntroFiller n
  | n >= 2 =
      let t = cellTypeAt (n - 1)
          p = Name (pack "p")
          q = Name (pack "q")
       in Ann (Lam p (Lam q t)) (Pi p t (Pi q t t))
cellIntroFiller _ = error "cellIntroFiller: dimension must be >= 1"

-- | Canonical witness Cellₙ built from the constant filler chain.
--
-- Uses bare 'Zero' at dim 0 so 'inferAsCellAt' sees a point, not a wrapped cell intro.
cellAt :: Int -> Term
cellAt 0 = Zero
cellAt n = cell n (cellIntroFiller n)

-- | Dimensions exercised by the generic test loop (edit freely).
highDims :: [Int]
highDims = [1,2,3,4,5,6,7,8,9,10]

spec :: Spec
spec = describe "Ext.Opetopic.TT" $ do
  it "checks a 0-cell from a point of Nat" $
    withOpetopic $ do
      let tm = cell0 Zero
          ty = evalClosed (cell0Type Nat)
      case checkOp tm ty of
        Right t | t == tm -> pure ()
        other -> expectationFailure ("unexpected cell0 check: " ++ show other)

  it "infers cell0 Zero as Cell0(Nat)" $
    withOpetopic $ do
      let tm = cell0 Zero
          wantTy = evalClosed (cell0Type Nat)
      case inferOp tm of
        Right (t, v)
          | t == tm && convClosed v wantTy ->
              pure ()
        other -> expectationFailure ("unexpected cell0 infer: " ++ show other)

  it "checks a 1-cell from a binary function Nat -> Nat -> Nat" $
    withOpetopic $ do
      let tm = cell1 natBinary
          ty = evalClosed (cell1Type Nat Nat Nat)
      case checkOp tm ty of
        Right _ -> pure ()
        other -> expectationFailure ("unexpected cell1 check: " ++ show other)

  it "checks id-cell as a 1-cell between equal endpoints" $
    withOpetopic $ do
      let tm = idCell Zero
          ty = evalClosed (cell1Endpoints Zero Zero Zero)
      case checkOp tm ty of
        Right t | t == tm -> pure ()
        other -> expectationFailure ("unexpected id-cell check: " ++ show other)

  forM_ highDims $ \n -> do
    let lower = cellTypeAt (n - 1)
        cellTy = cellType n (Pair lower lower) lower

    it ("checks Cell" ++ show n ++ " type formation") $
      withOpetopic $ do
        case checkOpDim n cellTy (evalClosed (U LZero)) of
          Right _ -> pure ()
          other ->
            expectationFailure ("unexpected Cell" ++ show n ++ " type check: " ++ show other)

    it ("checks a " ++ show n ++ "-cell from a binary function between lower cell types") $
      withOpetopic $ do
        let tm = cell n (cellIntroFiller n)
            ty = evalClosed cellTy
        case checkOpDim n tm ty of
          Right _ -> pure ()
          other ->
            expectationFailure ("unexpected Cell" ++ show n ++ " intro check: " ++ show other)

    it ("checks id-cell at dimension " ++ show n) $
      withOpetopic $ do
        let w = cellAt (n - 1)
            tm = idCellAt n w
            ty = evalClosed (cellEndpoints n (Pair w w) w)
        case checkOpDim n tm ty of
          Right _ -> pure ()
          other ->
            expectationFailure ("unexpected id-cell dim" ++ show n ++ " check: " ++ show other)

    it ("round-trips Cell" ++ show n ++ " type through eval and quote") $
      withOpetopic $ do
        let v = evalClosed cellTy
            tm' = quote (Lvl 0) v
        tm' `shouldBe` cellTy
