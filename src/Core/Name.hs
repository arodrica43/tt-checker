-- | De Bruijn indices and surface names for display.
--
-- Corresponds to standard NbE naming conventions (de Bruijn 1972).
--
-- Dependencies: none (leaf module).
module Core.Name where

import Data.Text (Text)

-- | Raw names (surface syntax only, never in the kernel's semantic domain).
newtype Name = Name Text
  deriving (Eq, Ord, Show)

-- | De Bruijn index (0 = innermost binder).
newtype Ix = Ix Int
  deriving (Eq, Ord, Show)

-- | De Bruijn level (0 = outermost, stable under weakening — used in values).
newtype Lvl = Lvl Int
  deriving (Eq, Ord, Show)

-- | Convert an index to a level given the current context size.
ixToLvl :: Lvl -> Ix -> Lvl
ixToLvl (Lvl size) (Ix i) = Lvl (size - 1 - i)

-- | Convert a level to an index given the current context size.
lvlToIx :: Lvl -> Lvl -> Ix
lvlToIx (Lvl size) (Lvl l) = Ix (size - 1 - l)

{-# INLINE unLvl #-}
unLvl :: Lvl -> Int
unLvl (Lvl n) = n

{-# INLINE unIx #-}
unIx :: Ix -> Int
unIx (Ix i) = i
