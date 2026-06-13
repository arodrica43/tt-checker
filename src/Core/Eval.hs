-- | Evaluator: 'Core.Syntax.Term' to 'Core.Value.Val'.
--
-- Corresponds to standard NbE evaluation.
--
-- Dependencies: 'Core.Syntax', 'Core.Value', 'Ext.Interface'.
module Core.Eval where

import Core.Name (Ix (..))
import Core.Syntax
import Core.Value
import Ext.Interface (evalExt)

-- | Instantiate a closure with a value.
instCl :: Closure Val -> Val -> Val
instCl (Closure (env, t)) v = eval (v : env) t

-- | Main evaluator.
eval :: Env -> Term -> Val
eval env = \case
  Var (Ix i) ->
    env !! i
  U l -> VU l
  Pi _ a b -> VPi (eval env a) (Closure (env, b))
  Lam _ t -> VLam (Closure (env, t))
  App f t -> vApp (eval env f) (eval env t)
  Sigma _ a b -> VSigma (eval env a) (Closure (env, b))
  Pair a b
    | a == b ->
        let v = eval env a
         in VPair v v
    | otherwise -> VPair (eval env a) (eval env b)
  Fst t -> vFst (eval env t)
  Snd t -> vSnd (eval env t)
  Id a u v -> VId (eval env a) (eval env u) (eval env v)
  Refl t -> VRefl (eval env t)
  J a u p r v w -> VJ (eval env a) (eval env u) (eval env p) (eval env r) (eval env v) (eval env w)
  Nat -> VNat
  Zero -> VZero
  Succ n -> VSucc (eval env n)
  NatElim p z s n -> vNatElim (eval env p) (eval env z) (eval env s) (eval env n)
  Empty -> VEmpty
  EmptyElim p t -> vEmptyElim (eval env p) (eval env t)
  Unit -> VUnit
  Star -> VStar
  Ann t _ -> eval env t
  ExtTerm tag args -> evalExt tag (map (eval env) args)

-- | Application.
vApp :: Val -> Val -> Val
vApp (VLam cl) arg = instCl cl arg
vApp f arg = VApp f arg

-- | First projection.
vFst :: Val -> Val
vFst (VPair a _) = a
vFst p = VFst p

-- | Second projection.
vSnd :: Val -> Val
vSnd (VPair _ b) = b
vSnd p = VSnd p

-- | Natural number elimination.
vNatElim :: Val -> Val -> Val -> Val -> Val
vNatElim _ z _ VZero = z
vNatElim p z s (VSucc n) =
  let r = vNatElim p z s n
   in vApp (vApp s n) r
vNatElim p z s n = VNatElim p z s n

-- | Empty type elimination.
vEmptyElim :: Val -> Val -> Val
vEmptyElim p t = VEmptyElim p t

-- | Evaluate in an empty environment.
evalClosed :: Term -> Val
evalClosed = eval []

-- | Evaluate using a typing context's environment.
evalInCtx :: Env -> Term -> Val
evalInCtx = eval
