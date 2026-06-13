-- | Definitional equality on semantic values.
module Core.Conv
  ( conv
  , convKernel
  , convClosed
  , convTerm
  , setConvOverride
  , clearConvOverride
  ) where

import Core.Eval (eval, instCl, vApp, vFst, vSnd)
import Core.Name (Lvl (..), unLvl)
import Core.Syntax (Term)
import Core.Value
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Ext.Interface (convExt)
import System.IO.Unsafe (unsafePerformIO)

{-# NOINLINE convOverrideRef #-}
convOverrideRef :: IORef (Maybe (Lvl -> Val -> Val -> Maybe Bool))
convOverrideRef = unsafePerformIO (newIORef Nothing)

setConvOverride :: Maybe (Lvl -> Val -> Val -> Maybe Bool) -> IO ()
setConvOverride = writeIORef convOverrideRef

clearConvOverride :: IO ()
clearConvOverride = setConvOverride Nothing

tryConvOverride :: Lvl -> Val -> Val -> Maybe Bool
tryConvOverride n v1 v2 =
  unsafePerformIO $
    readIORef convOverrideRef >>= \case
      Nothing -> pure Nothing
      Just hook -> pure (hook n v1 v2)

conv :: Lvl -> Val -> Val -> Bool
conv n val1 val2 =
  case tryConvOverride n val1 val2 of
    Just b -> b
    Nothing -> convKernel n val1 val2

convKernel :: Lvl -> Val -> Val -> Bool
convKernel n val1 val2 = case (val1, val2) of
  (VU l1, VU l2) -> l1 == l2
  (VPi a1 c1, VPi a2 c2) ->
    conv n a1 a2
      && conv (Lvl (unLvl n + 1)) (instCl c1 (VVar n)) (instCl c2 (VVar n))
  (VLam c1, VLam c2) ->
    conv (Lvl (unLvl n + 1)) (instCl c1 (VVar n)) (instCl c2 (VVar n))
  (VSigma a1 c1, VSigma a2 c2) ->
    conv n a1 a2
      && conv (Lvl (unLvl n + 1)) (instCl c1 (VVar n)) (instCl c2 (VVar n))
  (VPair x1 y1, VPair x2 y2) -> conv n x1 x2 && conv n y1 y2
  (VId a1 u1 v1, VId a2 u2 v2) ->
    conv n a1 a2 && conv n u1 u2 && conv n v1 v2
  (VRefl t1, VRefl t2) -> conv n t1 t2
  (VNat, VNat) -> True
  (VZero, VZero) -> True
  (VSucc k1, VSucc k2) -> conv n k1 k2
  (VUnit, VUnit) -> True
  (VStar, VStar) -> True
  (VEmpty, VEmpty) -> True
  (VVar l1, VVar l2) -> l1 == l2
  (VApp f1 x1, VApp f2 x2) -> conv n f1 f2 && conv n x1 x2
  (VFst p1, VFst p2) -> conv n p1 p2
  (VSnd p1, VSnd p2) -> conv n p1 p2
  (VJ a1 u1 p1 r1 v1 w1, VJ a2 u2 p2 r2 v2 w2) ->
    conv n a1 a2
      && conv n u1 u2
      && conv n p1 p2
      && conv n r1 r2
      && conv n v1 v2
      && conv n w1 w2
  (VNatElim p1 z1 s1 k1, VNatElim p2 z2 s2 k2) ->
    conv n p1 p2 && conv n z1 z2 && conv n s1 s2 && conv n k1 k2
  (VEmptyElim p1 t1, VEmptyElim p2 t2) -> conv n p1 p2 && conv n t1 t2
  (VExt tag1 args1, VExt tag2 args2) -> convExt n tag1 args1 tag2 args2
  (f, g)
    | isFun f || isFun g ->
        conv (Lvl (unLvl n + 1)) (vApp f (VVar n)) (vApp g (VVar n))
  (p, q)
    | isPairNeutral p || isPairNeutral q ->
        conv n (vFst p) (vFst q) && conv n (vSnd p) (vSnd q)
  _ -> False
  where
    isFun = \case VLam _ -> True; VPi _ _ -> True; _ -> False
    isPairNeutral = \case VPair _ _ -> True; VFst _ -> True; VSnd _ -> True; _ -> False

convClosed :: Val -> Val -> Bool
convClosed = conv (Lvl 0)

convTerm :: Env -> Term -> Term -> Bool
convTerm env t1 t2 =
  convClosed (eval env t1) (eval env t2)
