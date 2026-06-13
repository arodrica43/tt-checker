-- | Concrete modal instantiations: S4, Flat, and Crisp mode theories.
--
-- Corresponds to Gratzer et al. (2020) examples.
--
-- Dependencies: 'Ext.Modal.ModeTheory', 'Ext.Modal.Rules'.
module Ext.Modal.Theories
  ( s4ModalTheory
  , crispModalTheory
  , flatModalTheory
  , registerS4Modal
  , registerCrispModal
  , registerFlatModal
  ) where

import Ext.Modal.ModeTheory
  ( ModeTheory
  , crispModeTheory
  , flatModeTheory
  , s4ModeTheory
  )
import Ext.Modal.Rules (registerModalExtensions)

s4ModalTheory :: ModeTheory
s4ModalTheory = s4ModeTheory

crispModalTheory :: ModeTheory
crispModalTheory = crispModeTheory

flatModalTheory :: ModeTheory
flatModalTheory = flatModeTheory

registerS4Modal :: IO ()
registerS4Modal = registerModalExtensions s4ModalTheory

registerCrispModal :: IO ()
registerCrispModal = registerModalExtensions crispModalTheory

registerFlatModal :: IO ()
registerFlatModal = registerModalExtensions flatModalTheory
