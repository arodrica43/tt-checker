-- | MLTT surface syntax parser.
--
-- Dependencies: 'Parser.Lexer', 'Parser.Extensions', 'Core.Syntax'.
--
-- Known limitations: unbound names are rejected at parse time.
module Parser.Core
  ( parseTerm
  , parseCheckCmd
  ) where

import Core.Name (Ix (..), Name (..))
import Core.Syntax (Term (..))
import Control.Monad.Reader (ask)
import Control.Monad.Trans.Class (lift)
import Data.List (elemIndex)
import Data.Text (Text, pack, unpack)
import Parser.Extensions (extensionAtomP, pathAppP)
import Parser.Lexer
import Text.Megaparsec (choice, eof, label, many, notFollowedBy, optional, try, (<|>))
import Text.Megaparsec.Char (char)

parseTerm :: Text -> Text -> Either String Term
parseTerm _ src = runSurfaceParser (pTerm <* lift eof) (unpack src)

parseCheckCmd :: Text -> Text -> Either String (Term, Term)
parseCheckCmd _ src = runSurfaceParser (pCheckCmd <* lift eof) (unpack src)

pCheckCmd :: P (Term, Term)
pCheckCmd = do
  t <- pTerm
  colon
  a <- pTerm
  pure (t, a)

pTerm :: P Term
pTerm = label "term" $ choice [try pLet, try pAnn, try pLam, try pPiOrSigma, pAppChain]

pLet :: P Term
pLet = do
  _ <- keyword "let"
  x <- ident
  optional (colon *> pTerm) >>= \case
    Nothing -> do
      _ <- symbol "="
      def <- pTerm
      _ <- keyword "in"
      body <- localBind x pTerm
      pure (App (Lam x body) def)
    Just ty -> do
      _ <- symbol "="
      def <- pTerm
      _ <- keyword "in"
      body <- localBind x pTerm
      pure (App (Lam x (Ann body ty)) def)

pAnn :: P Term
pAnn = do
  t <- pAppChain
  optional (try (colon *> pTerm)) >>= \case
    Nothing -> pure t
    Just ty -> pure (Ann t ty)

pPiOrSigma :: P Term
pPiOrSigma =
  choice
    [ try pPiForall
    , try pSigmaForm
    , try pPiArrow
    , try pSigmaTimes
    ]

pPiForall :: P Term
pPiForall = do
  _ <- symbol "Π" <|> keyword "Pi" <|> keyword "forall" <|> symbol "∀"
  _ <- lparen
  x <- ident
  colon
  a <- pTerm
  _ <- rparen
  dot
  b <- localBind x pTerm
  pure (Pi x a b)

pSigmaForm :: P Term
pSigmaForm = do
  _ <- symbol "Σ" <|> keyword "Sigma"
  _ <- lparen
  x <- ident
  colon
  a <- pTerm
  _ <- rparen
  dot
  b <- localBind x pTerm
  pure (Sigma x a b)

pPiArrow :: P Term
pPiArrow = do
  a <- pSigmaAtom
  arrow
  b <- pTerm
  pure (Pi (Name (pack "_")) a b)

pSigmaTimes :: P Term
pSigmaTimes = do
  a <- pSigmaAtom
  times
  b <- pTerm
  pure (Sigma (Name (pack "_")) a b)

pSigmaAtom :: P Term
pSigmaAtom =
  choice
    [ try (lparen *> pTerm <* rparen)
    , pAtom
    ]

pLam :: P Term
pLam = do
  _ <- symbol "λ" <|> keyword "lam" <|> keyword "fun"
  bind <- pBinder
  let Binder {bndrName = x} = bind
  dot
  body <- localBind x pTerm
  pure (Lam x body)

data Binder = Binder
  { bndrName :: !Name
  , bndrAnn :: !(Maybe Term)
  }

pBinder :: P Binder
pBinder =
  choice
    [ try $ do
        _ <- lparen
        x <- ident
        colon
        ann <- pTerm
        _ <- rparen
        pure Binder {bndrName = x, bndrAnn = Just ann}
    , Binder <$> ident <*> pure Nothing
    ]

pAppChain :: P Term
pAppChain = do
  f <- pAtom
  args <- many (try pAppArg)
  pure (foldl App f args)

pAppArg :: P Term
pAppArg =
  choice
    [ try (pathAppP pAtom)
    , pAtom
    ]

pAtom :: P Term
pAtom =
  choice
    [ try (extensionAtomP pTerm)
    , try pCoreAtom
    , try (lparen *> pTerm <* rparen)
    ]

pCoreAtom :: P Term
pCoreAtom =
  choice
    [ try pUniv
    , try pIdForm
    , try pNatForm
    , try pJForm
    , try pNatElimForm
    , try pEmptyElimForm
    , try pPairForm
    , try pKeywordAtom
    , pVar
    ]

pUniv :: P Term
pUniv = U <$> parseUniv

pIdForm :: P Term
pIdForm = do
  _ <- keyword "Id"
  _ <- lparen
  a <- pTerm
  comma
  u <- pTerm
  comma
  v <- pTerm
  _ <- rparen
  pure (Id a u v)

pNatForm :: P Term
pNatForm =
  choice
    [ keyword "Nat" >> pure Nat
    , keyword "N" >> pure Nat
    , symbol "ℕ" >> pure Nat
    , keyword "zero" >> pure Zero
    , keyword "Z" >> pure Zero
    , symbol "0" >> notFollowedBy (char '.' <|> char '_') >> pure Zero
    , do
        _ <- keyword "succ"
        n <- pAtom
        pure (Succ n)
    , do
        _ <- keyword "S"
        n <- pAtom
        pure (Succ n)
    ]

pJForm :: P Term
pJForm = do
  _ <- keyword "J"
  a <- pAtom
  u <- pAtom
  p <- pAtom
  r <- pAtom
  v <- pAtom
  w <- pAtom
  pure (J a u p r v w)

pNatElimForm :: P Term
pNatElimForm = do
  _ <- keyword "NatElim" <|> keyword "nat-elim"
  p <- pAtom
  z <- pAtom
  s <- pAtom
  n <- pAtom
  pure (NatElim p z s n)

pEmptyElimForm :: P Term
pEmptyElimForm = do
  _ <- keyword "EmptyElim"
  p <- pAtom
  t <- pAtom
  pure (EmptyElim p t)

pPairForm :: P Term
pPairForm = do
  _ <- lparen
  a <- pTerm
  comma
  b <- pTerm
  _ <- rparen
  pure (Pair a b)

pKeywordAtom :: P Term
pKeywordAtom =
  choice
    [ keyword "Unit" >> pure Unit
    , keyword "Star" >> pure Star
    , symbol "*" >> notFollowedBy (char '*') >> pure Star
    , keyword "Empty" >> pure Empty
    , keyword "refl" >> Refl <$> pAtom
    , keyword "fst" >> Fst <$> pAtom
    , keyword "snd" >> Snd <$> pAtom
    ]

pVar :: P Term
pVar = do
  x <- ident
  env <- ask
  case elemIndex x env of
    Just i -> pure (Var (Ix i))
    Nothing -> fail ("unbound variable: " ++ show x)
