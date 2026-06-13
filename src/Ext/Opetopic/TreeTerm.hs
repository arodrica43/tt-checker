-- | Source trees of opetopic cells, encoded as nested 'Pair's.
module Ext.Opetopic.TreeTerm
  ( treeLeaves
  , validationLeaves
  , valueTreeLeaves
  , endpointLeafTerms
  , endpointLeafVals
  , treeFromLeaves
  , valueFromLeaves
  , degenerateTree
  , degenerateTreeVal
  , treeArity
  ) where

import Core.Syntax (Term (..))
import Core.Value (Val (..))
import Ext.Opetopic.QuoteCell (sameCellTypeHead)

-- | All endpoint leaves (may duplicate degenerate branches).
treeLeaves :: Term -> [Term]
treeLeaves (Pair a b) = treeLeaves a ++ treeLeaves b
treeLeaves t = [t]

-- | Leaves for type validation (collapses @Pair t t@ to avoid exponential blow-up).
validationLeaves :: Term -> [Term]
validationLeaves (Pair a b)
  | a == b = validationLeaves a
  | otherwise = validationLeaves a ++ validationLeaves b
validationLeaves t = [t]

valueTreeLeaves :: Val -> [Val]
valueTreeLeaves (VPair a b) = valueTreeLeaves a ++ valueTreeLeaves b
valueTreeLeaves v = [v]

-- | Endpoint leaves for Π-typing (preserves binary arity on degenerate frames).
endpointLeafVals :: Val -> [Val]
endpointLeafVals (VPair a b)
  | sameCellTypeHead a b = [a, a]
  | otherwise = endpointLeafVals a ++ endpointLeafVals b
endpointLeafVals v = [v]

-- | Endpoint leaves on terms (preserves binary arity on degenerate frames).
endpointLeafTerms :: Term -> [Term]
endpointLeafTerms (Pair a b)
  | a == b = [a, a]
  | otherwise = endpointLeafTerms a ++ endpointLeafTerms b
endpointLeafTerms t = [t]

treeFromLeaves :: [Term] -> Term
treeFromLeaves [] = error "treeFromLeaves: empty"
treeFromLeaves [t] = t
treeFromLeaves ts = foldr Pair (last ts) (init ts)

valueFromLeaves :: [Val] -> Val
valueFromLeaves [] = error "valueFromLeaves: empty"
valueFromLeaves [v] = v
valueFromLeaves vs = foldr VPair (last vs) (init vs)

degenerateTree :: Term -> Term
degenerateTree t = Pair t t

degenerateTreeVal :: Val -> Val
degenerateTreeVal v = VPair v v

treeArity :: Term -> Int
treeArity = length . validationLeaves
