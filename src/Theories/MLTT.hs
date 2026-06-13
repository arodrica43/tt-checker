-- | Pure MLTT theory assembly — kernel only, no extensions.
--
-- Corresponds to Martin-Löf (1984).
--
-- Dependencies: 'Theories.Session', 'Core.Check'.
--
-- Known limitations: standard library types (Bool, List, …) are not shipped yet.
module Theories.MLTT
  ( mlttTheory
  , loadMLTTStdlib
  ) where

import Control.Monad.Except (throwError)
import Core.Check (check, infer)
import Core.Context (ctxEnv, emptyCtx)
import Core.Error (TypeError (..))
import Core.Eval (eval)
import Core.Name (Ix (..), Name (..))
import Core.Syntax
import Core.TC (TC, getCtx, runTC)
import Core.Univ (Level (..))
import Core.Value (Val (..))
import Data.Text (pack)
import Theories.Session (resetTheorySession)

-- | Load pure MLTT: reset extensions and verify core primitives.
mlttTheory :: IO ()
mlttTheory = do
  resetTheorySession
  case runTC loadMLTTStdlib emptyCtx of
    Left err -> error ("mlttTheory: stdlib check failed: " <> show err)
    Right () -> pure ()

-- | Well-typed MLTT core: universes, Nat, Unit, Empty, and polymorphic id.
loadMLTTStdlib :: TC ()
loadMLTTStdlib = do
  mapM_ checkIsType [U LZero, U (LSucc LZero), Nat, Unit, Empty]
  let idTy =
        Pi
          (Name (pack "A"))
          (U LZero)
          (Pi (Name (pack "x")) (Var (Ix 0)) (Var (Ix 1)))
      idTm = Lam (Name (pack "A")) (Lam (Name (pack "x")) (Var (Ix 0)))
  ctx <- getCtx
  let idTyVal = eval (ctxEnv ctx) idTy
  _ <- check idTm idTyVal
  pure ()
  where
    checkIsType t = do
      (_, v) <- infer t
      case v of
        VU _ -> pure ()
        _ -> throwError (NotAType t)
