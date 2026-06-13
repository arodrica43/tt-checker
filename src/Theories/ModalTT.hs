-- | MLTT + Modal type theory assembly.
--
-- Corresponds to Gratzer et al. (2020).
--
-- Dependencies: 'Theories.Session', 'Ext.Modal.Rules', 'Ext.Modal.Theories'.
module Theories.ModalTT
  ( modalTheory
  , modalS4
  , modalFlat
  , modalCrisp
  , modalS4Extensions
  , modalCrispExtensions
  , modalFlatExtensions
  ) where

import qualified Core.Context as Ctx
import qualified Core.TC as TC
import Ext.Interface (TheoryExtension)
import Ext.Modal.Context (initModalCtx)
import Ext.Modal.ModeTheory (ModeTheory, validateModeTheory)
import Ext.Modal.Rules (modalExtensionsFor, registerModalExtensions)
import Ext.Modal.Theories (crispModalTheory, flatModalTheory, s4ModalTheory)
import Theories.Session (resetTheorySession)

modalS4Extensions :: [TheoryExtension]
modalS4Extensions = modalExtensionsFor s4ModalTheory

modalCrispExtensions :: [TheoryExtension]
modalCrispExtensions = modalExtensionsFor crispModalTheory

modalFlatExtensions :: [TheoryExtension]
modalFlatExtensions = modalExtensionsFor flatModalTheory

registerModalTheory :: ModeTheory -> IO ()
registerModalTheory mt =
  case TC.runTC (validateModeTheory mt) (initModalCtx Ctx.emptyCtx) of
    Left err -> error ("modalTheory: " <> show err)
    Right () -> registerModalExtensions mt

modalTheory :: ModeTheory -> IO ()
modalTheory mt = resetTheorySession >> registerModalTheory mt

modalS4 :: IO ()
modalS4 = modalTheory s4ModalTheory

modalFlat :: IO ()
modalFlat = modalTheory flatModalTheory

modalCrisp :: IO ()
modalCrisp = modalTheory crispModalTheory
