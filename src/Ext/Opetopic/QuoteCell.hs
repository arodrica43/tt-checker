-- | Spine-preserving quotation for degenerate opetopic cell types.
--
-- Avoids exponential readback of nested @Pair@ endpoint trees.
module Ext.Opetopic.QuoteCell
  ( cellTypeQuoteTag
  , quoteCellTypeSpine
  , sameCellTypeHead
  ) where

import Core.Name (Lvl (..), lvlToIx)
import Core.Syntax (ExtTag (..), Term (..))
import Core.Value (Val (..))
import Ext.Opetopic.Dim (readDimVal)

cellTypeQuoteTag :: ExtTag
cellTypeQuoteTag = ExtTag "op:cell-type"

-- | Quote a cell-type value without duplicating degenerate endpoint trees.
quoteCellTypeSpine :: Lvl -> Val -> Term
quoteCellTypeSpine lvl v =
  case v of
    VExt tag [d, _, t]
      | tag == cellTypeQuoteTag ->
          case readDimVal d of
            Just 0 ->
              ExtTerm cellTypeQuoteTag [quoteDim d, quoteTypeHead lvl t, quoteTypeHead lvl t]
            Just _ ->
              let lower = quoteCellTypeSpine lvl t
               in ExtTerm cellTypeQuoteTag [quoteDim d, Pair lower lower, lower]
            Nothing -> quoteTypeHead lvl v
    _ -> quoteTypeHead lvl v

quoteDim :: Val -> Term
quoteDim VZero = Zero
quoteDim (VSucc v) = Succ (quoteDim v)
quoteDim _ = Zero

quoteTypeHead :: Lvl -> Val -> Term
quoteTypeHead _ VNat = Nat
quoteTypeHead n (VVar l) = Var (lvlToIx n l)
quoteTypeHead _ _ = Nat

-- | Structural equality of cell-type spines (degenerate towers share targets).
sameCellTypeHead :: Val -> Val -> Bool
sameCellTypeHead v1 v2 =
  case (v1, v2) of
    (VNat, VNat) -> True
    (VExt tag1 [d1, _, t1], VExt tag2 [d2, _, t2])
      | tag1 == cellTypeQuoteTag
      , tag2 == cellTypeQuoteTag
      , readDimVal d1 == readDimVal d2 ->
          sameCellTypeHead t1 t2
    _ -> False
