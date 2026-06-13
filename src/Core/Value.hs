-- | Semantic values, neutrals, and closures for NbE.
--
-- Corresponds to normalization-by-evaluation semantic domain.
--
-- Dependencies: 'Core.Name', 'Core.Syntax', 'Core.Univ'.
module Core.Value where

import Core.Name (Lvl (..))
import Core.Syntax (ExtTag, Term)
import Core.Univ (Level)

-- | Evaluation environment: index 0 = innermost binding.
type Env = [Val]

-- | Semantic values.
data Val
  = VVar Lvl
  | VApp Val Val
  | VFst Val
  | VSnd Val
  | VJ Val Val Val Val Val Val
  | VNatElim Val Val Val Val
  | VEmptyElim Val Val
  | VU Level
  | VPi Val (Closure Val)
  | VLam (Closure Val)
  | VSigma Val (Closure Val)
  | VPair Val Val
  | VId Val Val Val
  | VRefl Val
  | VNat
  | VZero
  | VSucc Val
  | VUnit
  | VStar
  | VEmpty
  | VExt !ExtTag [Val]
  deriving Show

-- | A closure pairs a term with the environment at its creation site.
newtype Closure a = Closure {unClosure :: (Env, Term)}
  deriving Show
