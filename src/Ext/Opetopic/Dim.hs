-- | Natural-number dimensions for opetopic cells.
module Ext.Opetopic.Dim
  ( dimTerm
  , dimVal
  , readDim
  , readDimVal
  , expectDim
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Error (TypeError (..))
import Core.Syntax (Term (..))
import Core.TC (TC)
import Core.Value (Val (..))
import Data.Text (pack)

dimTerm :: Int -> Term
dimTerm 0 = Zero
dimTerm n = Succ (dimTerm (n - 1))

dimVal :: Int -> Val
dimVal 0 = VZero
dimVal n = VSucc (dimVal (n - 1))

readDim :: Term -> TC Int
readDim Zero = pure 0
readDim (Succ t) = (+ 1) <$> readDim t
readDim t = throwError (InternalError ("opetopic dimension must be a natural, got " <> pack (show t)))

readDimVal :: Val -> Maybe Int
readDimVal VZero = Just 0
readDimVal (VSucc v) = (+ 1) <$> readDimVal v
readDimVal _ = Nothing

expectDim :: Term -> Int -> TC ()
expectDim t want = do
  gotDim <- readDim t
  unless (gotDim == want) $
    throwError (InternalError ("expected opetopic dimension " <> pack (show want) <> ", got " <> pack (show gotDim)))
