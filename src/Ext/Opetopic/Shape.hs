-- | Opetopes, pasting diagrams, source and target.
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: none (leaf module).
--
-- Known limitations: finite trees only; no general opetope quotienting.
module Ext.Opetopic.Shape
  ( Tree (..)
  , TreePos
  , Opetope (..)
  , dim
  , sourceTree
  , target
  , graft
  , treeLeaves
  ) where

data Tree a
  = Leaf a
  | Node a [Tree a]
  deriving (Eq, Show, Functor)

type TreePos = [Int]

data Opetope
  = ObjOp
  | TreeOp (Tree Opetope) Opetope
  deriving (Eq, Show)

dim :: Opetope -> Int
dim = \case
  ObjOp -> 0
  TreeOp _ tgt -> 1 + dim tgt

sourceTree :: Opetope -> Tree Opetope
sourceTree = \case
  ObjOp -> Leaf ObjOp
  TreeOp tree _ -> tree

target :: Opetope -> Opetope
target = \case
  ObjOp -> ObjOp
  TreeOp _ tgt -> tgt

graft :: Tree a -> TreePos -> Tree a -> Tree a
graft _ [] graftTree = graftTree
graft (Leaf _) (_ : _) _ = error "graft: position past leaf"
graft (Node a []) [0] graftTree = Node a [graftTree]
graft (Node a (t : ts)) (0 : rest) graftTree =
  Node a (graft t rest graftTree : ts)
graft (Node a ts) (i : rest) graftTree =
  case splitAt i ts of
    (pre, t : post) -> Node a (pre ++ graft t rest graftTree : post)
    _ -> error "graft: invalid position"

treeLeaves :: Tree a -> [a]
treeLeaves = \case
  Leaf a -> [a]
  Node _ ts -> concatMap treeLeaves ts
