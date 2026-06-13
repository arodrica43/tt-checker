-- | Cubical definitional equality override.
--
-- Corresponds to Huber (2016) and Angiuli et al. (2018).
--
-- Dependencies: 'Ext.Cubical.Interval', 'Ext.Cubical.PathType', 'Core.Conv'.
module Ext.Cubical.Conv
  ( cubicalConv
  , registerCubicalConv
  , clearCubicalConv
  ) where

import Core.Conv (convKernel, setConvOverride)
import Core.Eval (instCl)
import Core.Name (Lvl (..), unLvl)
import Core.Value (Val (..))
import Ext.Cubical.Interval (vI0, vI1)
import Ext.Cubical.PathType
  ( evalPathAppVal
  , isPathAbsVal
  , pathAbsBodyVal
  , pathAppTag
  )

cubicalConv :: Lvl -> Val -> Val -> Bool
cubicalConv n v1 v2 =
  case cubicalConvHook n v1 v2 of
    Just b -> b
    Nothing -> convKernel n v1 v2

registerCubicalConv :: IO ()
registerCubicalConv = setConvOverride (Just cubicalConvHook)

clearCubicalConv :: IO ()
clearCubicalConv = setConvOverride Nothing

cubicalConvHook :: Lvl -> Val -> Val -> Maybe Bool
cubicalConvHook n v1 v2 =
  case pathAppBeta n v1 v2 of
    Just b -> Just b
    Nothing -> pathEta n v1 v2

pathAppBeta :: Lvl -> Val -> Val -> Maybe Bool
pathAppBeta n (VExt tag1 [f, r1]) (VExt tag2 [g, r2])
  | tag1 == pathAppTag && tag2 == pathAppTag =
      Just (convKernel n (evalPathAppVal f r1) (evalPathAppVal g r2))
pathAppBeta n (VExt tag [f, r]) w
  | tag == pathAppTag =
      Just (convKernel n (evalPathAppVal f r) w)
pathAppBeta n w (VExt tag [f, r])
  | tag == pathAppTag =
      Just (convKernel n w (evalPathAppVal f r))
pathAppBeta _ _ _ = Nothing

pathEta :: Lvl -> Val -> Val -> Maybe Bool
pathEta n p q
  | isPathAbsVal p && isPathAbsVal q =
      case (pathAbsBodyVal p, pathAbsBodyVal q) of
        (Just c1, Just c2) ->
          Just
            ( convKernel (Lvl (unLvl n + 1)) (instCl c1 vI0) (instCl c2 vI0)
                && convKernel (Lvl (unLvl n + 1)) (instCl c1 vI1) (instCl c2 vI1)
            )
        _ -> Nothing
  | otherwise = Nothing
