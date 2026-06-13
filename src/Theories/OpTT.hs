-- | Opetopic type theory assembly.
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: 'Theories.Session', 'Ext.Opetopic.Rules'.
--
-- Known limitations: finite trees only; marked experimental at load time.
module Theories.OpTT
  ( opetopicTheory
  , opetopicExtensions
  , registerOpetopicTheory
  ) where

import qualified Core.Context as Ctx
import qualified Core.TC as TC
import Ext.Opetopic.Context (initOpCtx)
import Ext.Opetopic.Rules
  ( checkOpMLTTEmbedding
  , opetopicExtensions
  , registerOpetopicExtensions
  )
import System.IO (hPutStrLn, stderr)
import Theories.Session (resetTheorySession)

registerOpetopicTheory :: IO ()
registerOpetopicTheory = do
  hPutStrLn stderr "Warning: Opetopic TT is experimental; metatheory is not fully verified."
  registerOpetopicExtensions
  case TC.runTC checkOpMLTTEmbedding (initOpCtx Ctx.emptyCtx) of
    Left err -> error ("opetopicTheory: MLTT embedding check failed: " <> show err)
    Right () -> pure ()

opetopicTheory :: IO ()
opetopicTheory = resetTheorySession >> registerOpetopicTheory
