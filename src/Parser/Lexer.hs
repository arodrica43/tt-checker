-- | Megaparsec tokenizer for tt-checker surface syntax.
--
-- Dependencies: 'megaparsec', 'text', 'parser-combinators'.
--
-- Known limitations: block comments are not supported; use line comments (--).
module Parser.Lexer
  ( P
  , scn
  , lexeme
  , symbol
  , keyword
  , ident
  , natLit
  , arrow
  , mapsto
  , equiv
  , times
  , dot
  , lparen
  , rparen
  , lbracket
  , rbracket
  , colon
  , comma
  , parseUniv
  , localBind
  , runSurfaceParser
  ) where

import Control.Monad (void)
import Control.Monad.Reader (ReaderT, local, runReaderT)
import Control.Monad.Trans.Class (lift)
import Core.Name (Name (..))
import Core.Univ (Level (..))
import Data.Text (Text, pack, unpack)
import Data.Void (Void)
import Text.Megaparsec hiding (runParser)
import Text.Megaparsec.Char (alphaNumChar, char, letterChar, space1, string)
import qualified Text.Megaparsec.Char.Lexer as L

type P = ReaderT [Name] (Parsec Void String)

runSurfaceParser :: P a -> String -> Either String a
runSurfaceParser p src =
  case parse (runReaderT p []) "" src of
    Left err -> Left (errorBundlePretty err)
    Right a -> Right a

scn :: Parsec Void String ()
scn = L.space space1 (L.skipLineComment "--") empty

lexeme :: Parsec Void String a -> Parsec Void String a
lexeme = L.lexeme scn

symbol :: Text -> P ()
symbol txt = lift $ void (lexeme (L.symbol scn (unpack txt)))

keyword :: Text -> P ()
keyword kw = lift $ lexeme (try (string (unpack kw)) >> notFollowedBy (alphaNumChar <|> char '_'))

ident :: P Name
ident =
  lift $ do
    c <- lexeme (char '_' <|> letterChar)
    cs <- many (alphaNumChar <|> char '_')
    pure (Name (pack (c : cs)))

natLit :: P Int
natLit = lift $ lexeme L.decimal

arrow :: P ()
arrow = symbol "→" <|> symbol "->"

mapsto :: P ()
mapsto = symbol "↦" <|> symbol "|->"

equiv :: P ()
equiv = symbol "≡" <|> symbol "=="

times :: P ()
times = symbol "×" <|> symbol "*"

dot :: P ()
dot = symbol "."

lparen :: P ()
lparen = symbol "("

rparen :: P ()
rparen = symbol ")"

lbracket :: P ()
lbracket = symbol "["

rbracket :: P ()
rbracket = symbol "]"

colon :: P ()
colon = symbol ":"

comma :: P ()
comma = symbol ","

parseUniv :: P Level
parseUniv =
  lift $
    lexeme $
      ( try (string "Type" >> notFollowedBy (alphaNumChar <|> char '_')) *> optionalLevel
          <|> do
            _ <- char 'U' <|> char 'u'
            optionalLevel
      )
  where
    optionalLevel =
      choice
        [ try (char '0' >> pure LZero)
        , try (char '1' >> pure (LSucc LZero))
        , try (char '2' >> pure (LSucc (LSucc LZero)))
        , try (char '₀' >> pure LZero)
        , try (char '₁' >> pure (LSucc LZero))
        , try (char '₂' >> pure (LSucc (LSucc LZero)))
        , pure LZero
        ]

localBind :: Name -> P a -> P a
localBind = local . (:)
