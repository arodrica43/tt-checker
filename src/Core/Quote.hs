-- | Quotation: 'Core.Value.Val' back to 'Core.Syntax.Term'.
--
-- Corresponds to readback in NbE (Berger & Schwichtenberg 1991).
--
-- Dependencies: 'Core.Syntax', 'Core.Value', 'Core.Name', 'Ext.Interface'.
module Core.Quote where

import Core.Eval (eval, instCl)
import Core.Name (Lvl (..), Name (..), lvlToIx, unLvl)
import Core.Syntax
import Core.Value
import Ext.Interface (quoteExt)
import Ext.Opetopic.QuoteCell (cellTypeQuoteTag, quoteCellTypeSpine)
import Data.Text (pack)

-- | Quote a value back to a term at context depth @n@.
quote :: Lvl -> Val -> Term
quote n = \case
  VU l -> U l
  VPi a (Closure (env, b)) ->
    Pi (Name (pack "_")) (quote n a) (quote (Lvl (unLvl n + 1)) (instCl (Closure (env, b)) (VVar n)))
  VSigma a (Closure (env, b)) ->
    Sigma (Name (pack "_")) (quote n a) (quote (Lvl (unLvl n + 1)) (instCl (Closure (env, b)) (VVar n)))
  VLam (Closure (env, t)) ->
    Lam (Name (pack "_")) (quote (Lvl (unLvl n + 1)) (instCl (Closure (env, t)) (VVar n)))
  VPair a b -> Pair (quote n a) (quote n b)
  VId a u v -> Id (quote n a) (quote n u) (quote n v)
  VRefl t -> Refl (quote n t)
  VNat -> Nat
  VZero -> Zero
  VSucc k -> Succ (quote n k)
  VUnit -> Unit
  VStar -> Star
  VEmpty -> Empty
  VVar l -> Var (lvlToIx n l)
  VApp f x -> App (quote n f) (quote n x)
  VFst p -> Fst (quote n p)
  VSnd p -> Snd (quote n p)
  VJ a u p r v w ->
    J
      (quote n a)
      (quote n u)
      (quote n p)
      (quote n r)
      (quote n v)
      (quote n w)
  VNatElim p z s k ->
    NatElim (quote n p) (quote n z) (quote n s) (quote n k)
  VEmptyElim p t -> EmptyElim (quote n p) (quote n t)
  VExt tag args
    | tag == cellTypeQuoteTag ->
        quoteCellTypeSpine n (VExt tag args)
    | otherwise ->
        quoteExt n tag (map (quote n) args)

-- | Quote at depth zero (closed terms).
quote0 :: Val -> Term
quote0 = quote (Lvl 0)

-- | Normalize a term via eval-quote in the given environment.
normalize :: Env -> Term -> Term
normalize env t = quote0 (eval env t)
