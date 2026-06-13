-- | Universe levels and level arithmetic.
module Core.Univ where

import Core.Name (Name (..))

data Level
  = LZero
  | LSucc Level
  | LMax Level Level
  | LVar Name
  deriving (Eq, Show)

normalizeLevel :: Level -> Level
normalizeLevel = go
  where
    go = \case
      LZero -> LZero
      LSucc l -> LSucc (go l)
      LMax a b ->
        let na = go a
            nb = go b
         in case (na, nb) of
              (LZero, x) -> x
              (x, LZero) -> x
              (LSucc x, LSucc y) -> LSucc (go (LMax x y))
              _ | na == nb -> na
              _ -> LMax na nb
      LVar n -> LVar n

leqLevel :: Level -> Level -> Bool
leqLevel a b = compareLevel a b /= GT

compareLevel :: Level -> Level -> Ordering
compareLevel a b
  | LVar n <- normalizeLevel a, LVar m <- normalizeLevel b = compare n m
  | otherwise = compare (levelToInt a) (levelToInt b)

univSub :: Level -> Level -> Bool
univSub i j = leqLevel i j

maxLevel :: Level -> Level -> Level
maxLevel a b =
  if leqLevel a b then normalizeLevel b else normalizeLevel a

succLevel :: Level -> Level
succLevel = normalizeLevel . LSucc

levelToInt :: Level -> Int
levelToInt = \case
  LZero -> 0
  LSucc l -> 1 + levelToInt l
  LMax a b -> max (levelToInt a) (levelToInt b)
  LVar _ -> 0
