-- | Shared helpers for classical-results test modules.
module Test.Common
  ( nm
  , shouldCheckOk
  , shouldInferAs
  ) where

import Core.Conv (convClosed)
import Core.Error (TypeError)
import Core.Syntax (Term)
import Core.Name (Name (..))
import Core.Value (Val (..))
import Data.Text (pack)
import Test.Hspec

nm :: String -> Name
nm = Name . pack

shouldCheckOk :: Either TypeError Term -> IO ()
shouldCheckOk result =
  case result of
    Right _ -> pure ()
    Left err -> expectationFailure ("type check failed: " ++ show err)

shouldInferAs :: Either TypeError (Term, Val) -> Val -> IO ()
shouldInferAs result want =
  case result of
    Right (_, v) | convClosed v want -> pure ()
    other -> expectationFailure ("unexpected infer: " ++ show other)
