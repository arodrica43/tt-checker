-- | Differential-cohesive HoTT theory assembly.
--
-- Corresponds to Schreiber (2013); Shulman (2018).
--
-- Dependencies: 'Theories.Session', 'Ext.Cohesive.DiffCohesive'.
module Theories.DcHoTT
  ( dcHoTTTheory
  , dcHoTTExtensions
  , registerDcHoTT
  ) where

import qualified Core.Context as Ctx
import qualified Core.TC as TC
import Ext.Cohesive.Axioms (checkCohesionConsistency)
import Ext.Cohesive.DiffCohesive (dcHoTTExtensions, registerDcHoTTExtensions)
import Ext.Cohesive.ModeTheory (cohesiveModeTheory)
import Ext.Cubical.Conv (registerCubicalConv)
import Ext.Modal.Context (initModalCtx)
import Ext.Modal.ModeTheory (validateModeTheory)
import Theories.Session (resetTheorySession)

registerDcHoTT :: IO ()
registerDcHoTT = do
  registerDcHoTTExtensions
  registerCubicalConv
  let ctx = initModalCtx Ctx.emptyCtx
  case TC.runTC (validateModeTheory cohesiveModeTheory) ctx of
    Left err -> error ("dcHoTTTheory: invalid mode theory: " <> show err)
    Right () -> pure ()
  case TC.runTC checkCohesionConsistency ctx of
    Left err -> error ("dcHoTTTheory: cohesion axioms ill-typed: " <> show err)
    Right () -> pure ()

dcHoTTTheory :: IO ()
dcHoTTTheory = resetTheorySession >> registerDcHoTT
