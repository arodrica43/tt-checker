-- | Differential-cohesive HoTT: Modal(M_coh) + Cubical + cohesion axioms.
--
-- Corresponds to Schreiber (2013); Shulman (2018).
--
-- Dependencies: 'Ext.Cohesive.ModeTheory', 'Ext.Cohesive.Axioms',
-- 'Ext.Cubical.*', 'Ext.Modal.Rules', 'Theories.CubicalTT'.
--
-- Known limitations: cubical conversion must be registered separately
-- (see 'registerDcHoTTExtensions').
module Ext.Cohesive.DiffCohesive
  ( dcHoTTExtensions
  , registerDcHoTTExtensions
  ) where

import Ext.Cohesive.Axioms (cohesionAxiomExtensions, registerCohesionAxioms)
import Ext.Cohesive.ModeTheory (cohesiveModeTheory)
import Ext.Cubical.Comp (compExtensions, registerCompExtensions)
import Ext.Cubical.Glue (glueExtensions, registerGlueExtensions)
import Ext.Cubical.Interval (intervalExtensions, registerIntervalExtensions)
import Ext.Cubical.PathType (pathExtensions, registerPathExtensions)
import Ext.Interface (TheoryExtension)
import Ext.Modal.Rules (modalExtensionsFor, registerModalExtensions)

-- | All extension records for dc-HoTT (excluding the cubical conv override).
dcHoTTExtensions :: [TheoryExtension]
dcHoTTExtensions =
  intervalExtensions
    ++ pathExtensions
    ++ compExtensions
    ++ glueExtensions
    ++ modalExtensionsFor cohesiveModeTheory
    ++ cohesionAxiomExtensions

-- | Register cubical, cohesive modal, and cohesion-axiom extensions.
registerDcHoTTExtensions :: IO ()
registerDcHoTTExtensions = do
  registerIntervalExtensions
  registerPathExtensions
  registerCompExtensions
  registerGlueExtensions
  registerModalExtensions cohesiveModeTheory
  registerCohesionAxioms
