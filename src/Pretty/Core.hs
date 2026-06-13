-- | Core term pretty-printer.
--
-- Dependencies: 'Core.Syntax', 'prettyprinter', 'Ext.Interface'.
module Pretty.Core
  ( prettyTerm
  , renderTerm
  ) where

import Core.Name (Ix (..), Name (..))
import Core.Syntax (Term (..))
import Core.Univ (Level (..))
import Data.Text (Text, pack, unpack)
import Ext.Interface (prettyExt)
import Prettyprinter
import Prettyprinter.Render.String (renderString)

docStr :: String -> Doc ann
docStr = pretty

prettyTerm :: Term -> Doc ann
prettyTerm = go []
  where
    go :: [Name] -> Term -> Doc ann
    go env = \case
      Var (Ix i) ->
        case drop i env of
          (n : _) -> docStr (unpack (nameText n))
          _ -> docStr ("?" <> show i)
      U l -> docStr (unpack (pack "U" <> levelSuffix l))
      Pi x a b ->
        let env' = x : env
         in docStr (bindPrefix "Pi" x) <> go env a <> docStr "). " <> go env' b
      Lam x t ->
        let env' = x : env
         in docStr ("lam(" <> bindName x <> "). ") <> go env' t
      App f x -> go env f <+> go env x
      Sigma x a b ->
        let env' = x : env
         in docStr (bindPrefix "Sigma" x) <> go env a <> docStr "). " <> go env' b
      Pair a b -> docStr "(" <> go env a <> docStr ", " <> go env b <> docStr ")"
      Fst p -> docStr "fst " <> go env p
      Snd p -> docStr "snd " <> go env p
      Id a u v -> docStr "Id " <> go env a <+> go env u <+> go env v
      Refl t -> docStr "refl " <> go env t
      J a u p r v w ->
        docStr "J"
          <+> go env a
          <+> go env u
          <+> go env p
          <+> go env r
          <+> go env v
          <+> go env w
      Nat -> docStr "Nat"
      Zero -> docStr "0"
      Succ n -> docStr "succ " <> go env n
      NatElim p z s n ->
        docStr "NatElim"
          <+> go env p
          <+> go env z
          <+> go env s
          <+> go env n
      Empty -> docStr "Empty"
      EmptyElim p t -> docStr "EmptyElim " <> go env p <+> go env t
      Unit -> docStr "Unit"
      Star -> docStr "*"
      Ann t a -> go env t <+> docStr ":" <+> go env a
      ExtTerm tag args -> prettyExt tag (map (go env) args)

renderTerm :: Term -> String
renderTerm t =
  renderString (layoutPretty defaultLayoutOptions (prettyTerm t))

bindPrefix :: String -> Name -> String
bindPrefix k x = k <> "(" <> bindName x <> ": "

bindName :: Name -> String
bindName (Name t) =
  let s = unpack t
   in if s == "_" then "x" else s

nameText :: Name -> Text
nameText (Name t) = t

levelSuffix :: Level -> Text
levelSuffix = \case
  LZero -> pack "0"
  LSucc LZero -> pack "1"
  LSucc (LSucc LZero) -> pack "2"
  LSucc l -> pack "_" <> pack (show (levelToInt (LSucc l)))
  LMax a b -> pack "max(" <> levelSuffix a <> pack "," <> levelSuffix b <> pack ")"
  LVar (Name n) -> n

levelToInt :: Level -> Int
levelToInt = \case
  LZero -> 0
  LSucc l -> 1 + levelToInt l
  LMax a b -> max (levelToInt a) (levelToInt b)
  LVar _ -> 0
