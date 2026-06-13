-- | Shared theory session lifecycle (extension registry reset).
--
-- Dependencies: 'Ext.Interface', 'Ext.Cubical.Conv', 'Ext.Modal.Rules'.
--
-- Known limitations: only one theory may be active per process session.
module Theories.Session
  ( resetTheorySession
  ) where

import Ext.Cubical.Conv (clearCubicalConv)
import Ext.Interface (resetExtensions)
import Ext.Modal.Rules (clearActiveModeTheory)

-- | Clear all registered extensions and theory-specific global hooks.
resetTheorySession :: IO ()
resetTheorySession = do
  resetExtensions
  clearCubicalConv
  clearActiveModeTheory
