-- | Type-checking monad (fuel-bounded) shared by kernel and extensions.
--
-- Dependencies: 'Core.Context', 'Core.Error'.
module Core.TC where

import Control.Monad.Except (ExceptT (..), MonadError (..), catchError, runExceptT, throwError)
import Control.Monad.Reader (MonadReader (..), ReaderT, ask, local, runReaderT)
import Control.Monad.State.Strict (MonadState (..), State, get, put, runState)
import Core.Context (Ctx)
import Core.Error (TypeError (..))
import Data.Text (Text, pack)

-- | Default fuel budget for type checking.
defaultFuel :: Int
defaultFuel = 10000

-- | Type-checking monad: reader over context, fuel counter, errors.
newtype TC a = TC {unTC :: ReaderT Ctx (ExceptT TypeError (State Int)) a}
  deriving (Functor, Applicative, Monad)

instance MonadReader Ctx TC where
  ask = TC ask
  local f (TC m) = TC (local f m)

instance MonadError TypeError TC where
  throwError = TC . throwError
  catchError (TC m) h = TC (catchError m (unTC . h))

instance MonadFail TC where
  fail msg = throwError (InternalError (pack msg))

instance MonadState Int TC where
  get = TC get
  put = TC . put
  state f = TC (state f)

-- | Consume one unit of fuel (call on each recursive type-check step).
tickFuel :: TC ()
tickFuel = do
  n <- get
  if n <= 0
    then throwError (InternalError "fuel exhausted")
    else put (n - 1)

-- | Run a computation with an explicit fuel limit.
runTCWithFuel :: Int -> TC a -> Ctx -> Either TypeError a
runTCWithFuel fuel (TC m) ctx =
  case runState (runExceptT (runReaderT m ctx)) fuel of
    (Left err, _) -> Left err
    (Right a, _) -> Right a

-- | Run with the default fuel budget.
runTC :: TC a -> Ctx -> Either TypeError a
runTC = runTCWithFuel defaultFuel

-- | Execute a sub-computation in an extended context.
inCtx :: (Ctx -> Ctx) -> TC a -> TC a
inCtx = local

-- | Fail with an internal error.
internal :: Text -> TC a
internal msg = throwError (InternalError msg)

-- | Lift an 'Either' into 'TC'.
liftEither :: Either TypeError a -> TC a
liftEither = either throwError pure

-- | Run a sub-computation and discard its result.
voidTC :: TC a -> TC ()
voidTC m = m >> pure ()

-- | Get the current context.
getCtx :: TC Ctx
getCtx = ask
