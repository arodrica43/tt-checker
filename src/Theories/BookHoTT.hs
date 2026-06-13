-- | MLTT + axiomatic Book HoTT assembly.
--
-- Corresponds to The Univalent Foundations Program (2013).
--
-- Dependencies: 'Theories.Session', 'Ext.HoTT.Axiomatic', 'Ext.HoTT.StdHITs'.
module Theories.BookHoTT
  ( bookHoTTTheory
  , bookHoTTExtensions
  , registerBookHoTT
  ) where

import Ext.HoTT.Axiomatic (axiomaticExtensions, registerAxiomaticExtensions)
import Ext.HoTT.HITs (hitExtensionsFor)
import Ext.HoTT.StdHITs (registerStdHITs, stdHITs)
import Ext.Interface (TheoryExtension)
import Theories.Session (resetTheorySession)

bookHoTTExtensions :: [TheoryExtension]
bookHoTTExtensions =
  axiomaticExtensions ++ concatMap hitExtensionsFor stdHITs

registerBookHoTT :: IO ()
registerBookHoTT = do
  registerAxiomaticExtensions
  registerStdHITs

bookHoTTTheory :: IO ()
bookHoTTTheory = resetTheorySession >> registerBookHoTT
