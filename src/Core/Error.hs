-- | Type error ADT and pretty-printing.
--
-- Dependencies: 'Core.Syntax', 'Core.Context', 'Core.Univ', 'Prettyprinter'.
module Core.Error where

import Core.Context (Ctx)
import Core.Name (Name (..))
import Core.Syntax (ExtTag (..), Term)
import Core.Univ (Level)
import Data.Text (Text)
import Prettyprinter
import Prettyprinter.Render.String (renderString)

-- | Type-checking errors.
data TypeError
  = UnboundVariable Name
  | TypeMismatch {expected :: Term, got :: Term, context :: Ctx}
  | NotAFunction Term
  | NotAPair Term
  | NotAType Term
  | UniverseLevel {required :: Level, found :: Level}
  | ExtensionError ExtTag Text
  | InternalError Text
  deriving Show

-- | Pretty-print errors with source context.
ppTypeError :: TypeError -> Doc ann
ppTypeError = \case
  UnboundVariable n ->
    "Unbound variable:" <+> pretty (show n)
  TypeMismatch {expected = e, got = g} ->
    vsep
      [ "Type mismatch:"
      , nest 2 ("expected:" <+> pretty (show e))
      , nest 2 ("got:" <+> pretty (show g))
      ]
  NotAFunction t ->
    "Expected a function type, got:" <+> pretty (show t)
  NotAPair t ->
    "Expected a pair type, got:" <+> pretty (show t)
  NotAType t ->
    "Expected a type, got:" <+> pretty (show t)
  UniverseLevel {required = r, found = f} ->
    vsep
      [ "Universe level mismatch:"
      , nest 2 ("required:" <+> pretty (show r))
      , nest 2 ("found:" <+> pretty (show f))
      ]
  ExtensionError (ExtTag tag) msg ->
    "Extension error (" <> pretty tag <> "):" <+> pretty msg
  InternalError msg ->
    "Internal error:" <+> pretty msg

-- | Render a type error as a 'String'.
showTypeError :: TypeError -> String
showTypeError err =
  renderString (layoutPretty defaultLayoutOptions (ppTypeError err))
