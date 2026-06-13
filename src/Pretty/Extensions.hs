-- | Extension-specific pretty-printing.
--
-- Dependencies: 'Pretty.Core', 'Ext.Interface'.
module Pretty.Extensions
  ( ppExtTerm
  ) where

import Core.Syntax (ExtTag (..))
import Ext.Interface (prettyExt)
import Prettyprinter (Doc)

-- | Pretty-print an extension node using the registered handler.
ppExtTerm :: ExtTag -> [Doc ann] -> Doc ann
ppExtTerm = prettyExt
