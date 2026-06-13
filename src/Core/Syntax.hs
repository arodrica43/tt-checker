-- | Raw (surface) term AST with De Bruijn indices.
--
-- Corresponds to Martin-Löf type theory syntax.
--
-- Dependencies: 'Core.Name', 'Core.Univ'.
module Core.Syntax where

import Core.Name (Ix (..), Name (..))
import Core.Univ (Level)
import Data.Text (Text)

-- | Opaque extension tag: each extension registers a unique string.
newtype ExtTag = ExtTag Text
  deriving (Eq, Ord, Show)

-- | Raw terms indexed by De Bruijn indices.
data Term
  = Var Ix
  | U Level
  | Pi Name Term Term
  | Lam Name Term
  | App Term Term
  | Sigma Name Term Term
  | Pair Term Term
  | Fst Term
  | Snd Term
  | Id Term Term Term
  | Refl Term
  | J Term Term Term Term Term Term
  | Nat
  | Zero
  | Succ Term
  | NatElim Term Term Term Term
  | Empty
  | EmptyElim Term Term
  | Unit
  | Star
  | Ann Term Term
  | ExtTerm !ExtTag [Term]
  deriving (Eq, Show)
