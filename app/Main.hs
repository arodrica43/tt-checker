-- | Entry point for the tt-checker REPL and file loader.
--
-- Depends on: 'Theories.Loader', 'Parser.Core', 'Pretty.Core', 'Core.Check'.
module Main where

import Core.Check (check, infer, runTCWithFuel)
import Core.Context (Ctx, ctxEnv)
import Core.Error (TypeError, showTypeError)
import Core.Eval (eval)
import Core.Quote (normalize, quote0)
import Core.Syntax (Term)
import Core.Value (Val (..))
import Data.Char (toLower)
import Data.Text (Text, pack, unpack)
import Parser.Core (parseCheckCmd, parseTerm)
import Pretty.Core (renderTerm)
import System.Environment (getArgs)
import System.IO (hFlush, hGetLine, stdout)
import Theories.Loader
  ( TheoryName (..)
  , ctxForTheory
  , loadTheory
  , loadTheoryFromArgs
  , parseFuelFromArgs
  , parseTheoryName
  , showTheoryName
  )

data ReplCmd
  = CmdCheck Text
  | CmdInfer Text
  | CmdLoad String
  | CmdTheory Text
  | CmdNorm Text
  | CmdHelp
  | CmdQuit
  deriving (Eq, Show)

data ReplState = ReplState
  { rsTheory :: !TheoryName
  , rsFuel :: !Int
  , rsCtx :: !Ctx
  }

main :: IO ()
main = do
  args <- getArgs
  theory <- loadTheoryFromArgs args
  let fuel = parseFuelFromArgs args
  putStrLn ("tt-checker: loaded theory " <> unpack (showTheoryName theory))
  putStrLn "Type :help for REPL commands."
  runRepl (ReplState theory fuel (ctxForTheory theory))

runRepl :: ReplState -> IO ()
runRepl st = do
  putStr (unpack (showTheoryName (rsTheory st)) <> "> ")
  hFlush stdout
  line <- hGetLine stdout
  case parseReplLine line of
    CmdQuit -> putStrLn "bye"
    CmdHelp -> do
      putStrLn helpText
      runRepl st
    cmd -> handleCmd st cmd >>= \case
      Nothing -> runRepl st
      Just st' -> runRepl st'

helpText :: String
helpText =
  unlines
    [ "REPL commands:"
    , "  :check t : A     type-check t against A"
    , "  :infer t         infer the type of t"
    , "  :normalize t     normalize t (also :norm)"
    , "  :load file.tt    load and check terms from a file"
    , "  :theory NAME     switch theory (mltt|modal|book-hott|cubical|op|dc-hott)"
    , "  :help            show this help"
    , "  :quit            exit"
    ]

parseReplLine :: String -> ReplCmd
parseReplLine line =
  case words line of
    [] -> CmdHelp
    (':' : cmd) : rest ->
      case map toLower cmd of
        "quit" -> CmdQuit
        "help" -> CmdHelp
        "check" -> CmdCheck (pack (unwords rest))
        "infer" -> CmdInfer (pack (unwords rest))
        "norm" -> CmdNorm (pack (unwords rest))
        "normalize" -> CmdNorm (pack (unwords rest))
        "load" -> CmdLoad (unwords rest)
        "theory" -> CmdTheory (pack (unwords rest))
        _ -> CmdHelp
    _ -> CmdInfer (pack line)

handleCmd :: ReplState -> ReplCmd -> IO (Maybe ReplState)
handleCmd st cmd = case cmd of
  CmdCheck txt ->
    case parseCheckCmd (showTheoryName (rsTheory st)) txt of
      Left err -> printErr err >> pure Nothing
      Right (t, a) -> do
        let vTy = eval (ctxEnv (rsCtx st)) a
        case runCheck st t vTy of
          Left err -> putStrLn (showTypeError err) >> pure Nothing
          Right checked -> do
            putStrLn ("OK: " <> renderTerm checked)
            putStrLn (": " <> renderTerm (quote0 vTy))
            pure Nothing
  CmdInfer txt ->
    case parseTerm (showTheoryName (rsTheory st)) txt of
      Left err -> printErr err >> pure Nothing
      Right t ->
        case runInfer st t of
          Left err -> putStrLn (showTypeError err) >> pure Nothing
          Right (checked, vTy) -> do
            putStrLn (renderTerm checked)
            putStrLn (": " <> renderTerm (quote0 vTy))
            pure Nothing
  CmdNorm txt ->
    case parseTerm (showTheoryName (rsTheory st)) txt of
      Left err -> printErr err >> pure Nothing
      Right t -> do
        let norm = normalize (ctxEnv (rsCtx st)) t
        putStrLn (renderTerm norm)
        pure Nothing
  CmdLoad path -> loadFile st path >> pure Nothing
  CmdTheory nameTxt ->
    case parseTheoryName nameTxt of
      Nothing -> do
        putStrLn ("unknown theory: " <> unpack nameTxt)
        pure Nothing
      Just name -> do
        loadTheory name
        putStrLn ("switched to theory " <> unpack (showTheoryName name))
        pure (Just st {rsTheory = name, rsCtx = ctxForTheory name})
  CmdHelp -> pure Nothing
  CmdQuit -> pure Nothing

loadFile :: ReplState -> String -> IO ()
loadFile st path = do
  contents <- readFile path
  let theoryTxt = showTheoryName (rsTheory st)
  case parseTerm theoryTxt (pack contents) of
    Left err -> printErr err
    Right t ->
      case runInfer st t of
        Left err -> putStrLn (showTypeError err)
        Right (checked, vTy) -> do
          putStrLn (renderTerm checked)
          putStrLn (": " <> renderTerm (quote0 vTy))

runCheck :: ReplState -> Term -> Val -> Either TypeError Term
runCheck st t v = runTCWithFuel (rsFuel st) (check t v) (rsCtx st)

runInfer :: ReplState -> Term -> Either TypeError (Term, Val)
runInfer st t = runTCWithFuel (rsFuel st) (infer t) (rsCtx st)

printErr :: String -> IO ()
printErr msg = putStrLn ("parse error: " <> msg)
