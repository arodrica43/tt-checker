-- | Full cubical type theory assembly.
--
-- Corresponds to Cohen et al. (2016); Angiuli et al. (2018).
--
-- Dependencies: 'Theories.Session', 'Ext.Cubical.*'.
module Theories.CubicalTT
  ( cubicalTheory
  , cubicalExtensions
  , registerCubicalTheory
  ) where

import Ext.Cubical.Comp (compExtensions, registerCompExtensions)
import Ext.Cubical.Conv (registerCubicalConv)
import Ext.Cubical.Glue (glueExtensions, registerGlueExtensions)
import Ext.Cubical.Interval (intervalExtensions, registerIntervalExtensions)
import Ext.Cubical.PathType (pathExtensions, registerPathExtensions)
import Ext.Interface (TheoryExtension)
import Theories.Session (resetTheorySession)

cubicalExtensions :: [TheoryExtension]
cubicalExtensions =
  intervalExtensions
    ++ pathExtensions
    ++ compExtensions
    ++ glueExtensions

registerCubicalTheory :: IO ()
registerCubicalTheory = do
  registerIntervalExtensions
  registerPathExtensions
  registerCompExtensions
  registerGlueExtensions
  registerCubicalConv

cubicalTheory :: IO ()
cubicalTheory = resetTheorySession >> registerCubicalTheory
