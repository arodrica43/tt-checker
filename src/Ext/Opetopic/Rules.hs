-- | Opetopic typing rules and extension registration.
--
-- Corresponds to Finster & Mimram (2017).
--
-- Dependencies: 'Ext.Opetopic.Cell', 'Ext.Interface'.
module Ext.Opetopic.Rules
  ( registerOpetopicExtensions
  , opetopicExtensions
  , checkOpMLTTEmbedding
  ) where

import Control.Monad (unless)
import Control.Monad.Except (throwError)
import Core.Check (check)
import Core.Context (ctxSize)
import Core.Conv (conv)
import Core.Error (TypeError (..))
import Core.Eval (evalClosed)
import Core.Syntax
import Core.TC (TC, getCtx)
import Ext.Interface (TheoryExtension)
import Ext.Opetopic.Cell
  ( cell1Endpoints
  , cellEndpoints
  , cellExtensions
  , idCell
  , registerCellExtensions
  )

opetopicExtensions :: [TheoryExtension]
opetopicExtensions = cellExtensions

registerOpetopicExtensions :: IO ()
registerOpetopicExtensions = registerCellExtensions

-- | Verify MLTT identity types are compatible with dim-1 opetopic id-cells.
checkOpMLTTEmbedding :: TC ()
checkOpMLTTEmbedding = do
  ctx <- getCtx
  let n = ctxSize ctx
      zero = Zero
      reflTm = Refl zero
      idCellTm = idCell zero
      mlttIdTy = evalClosed (Id Nat zero zero)
      opIdTy = evalClosed (cell1Endpoints zero zero zero)
      opEndpointsTy = evalClosed (cellEndpoints 1 (Pair zero zero) zero)
  _ <- check reflTm mlttIdTy
  _ <- check idCellTm opIdTy
  unless (conv n opIdTy opEndpointsTy) $
    throwError
      ( InternalError
          "opetopic MLTT embedding: id-cell endpoints disagree with cell1Endpoints"
      )
