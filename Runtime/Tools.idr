module Runtime.Tools

import Data.Fin
import Data.List
import System
import System.File.ReadWrite
import System.Clock

-------------------------------------------------------
-- Tools for Non-Determinism
-------------------------------------------------------

public export
getTimestamp : IO Integer
getTimestamp = do
    t <- clockTime UTC
    pure (seconds t * 1000 + nanoseconds t `div` 1_000_000)

public export
record RNG where
  constructor MkRNG
  seed : Integer
modulus    : Integer
modulus    = 2147483647        -- 2^31 - 1 (a prime)
multiplier : Integer
multiplier = 48271
increment  : Integer
increment  = 0                  
nextInt : RNG -> (Integer, RNG)
nextInt (MkRNG s) =
  let newSeed = (multiplier * s + increment) `mod` modulus
   in (newSeed, MkRNG newSeed)

export
randomNat : Nat -> RNG -> (Nat, RNG)
randomNat maxVal rng =
  let (value, rng1) = nextInt rng
      idx : Nat
      idx = fromInteger (value `mod` cast maxVal)
   in (idx, rng1)
randomIndex : List a -> RNG -> Maybe (Nat, RNG)
randomIndex []      rng = Nothing
randomIndex xs      rng =
  let maxVal = length xs      
      (i, rng1) = randomNat maxVal rng
   in Just (i, rng1)
randomFin : (n : Nat) -> RNG -> Maybe (Fin n, RNG)
randomFin Z      rng = Nothing
randomFin (S n)  rng =
  let (i, rng1) = randomNat (S n) rng  -- pure random in [0..n]
   in case natToFin i (S n) of
        Nothing => Nothing   
        Just f  => Just (f, rng1)
export
randomElem : List a -> RNG -> Maybe (a, RNG)
randomElem [] rng = Nothing
randomElem xs rng =
  let max : Nat
      max = length xs
      randomN = randomNat max rng
   in case getAt (fst randomN) xs of
        Nothing  => Nothing          
        Just val => Just (val, (snd randomN))

public export
partitionMany : (a -> List a -> Bool) -> List a -> List (List a)
partitionMany fits = foldl (flip (insert fits)) []
  where
    insert : (a -> List a -> Bool) -> a -> List (List a) -> List (List a)
    insert f x [] = [[x]]
    insert f x (g :: gs) =
      if f x g
         then (x :: g) :: gs
         else g :: insert f x gs

export 
choiceAxiom : Show a => List (List a) -> RNG -> (List a, RNG)
choiceAxiom partitions rng = buildSet partitions [] rng
where
  buildSet : List (List a) -> List a -> RNG -> (List a, RNG)
  buildSet [] selectedSet rng = (selectedSet, rng)
  buildSet (partition :: xss) selectedSet rng = buildSet xss (fst choice :: selectedSet) (snd choice)
    where
      chooseFrom : List a -> RNG -> (a, RNG)
      chooseFrom partition rngTmp = case getAt randomIndex partition of
        Nothing => ?shouldNotHappen
        Just element => (element, snd rand)
          where
            rand = randomNat (length partition) rngTmp
            randomIndex = fst rand
      choice = chooseFrom partition rng

-------------------------------------------------------
-- Web Service Tools
-------------------------------------------------------

export
postJson : String -> IO (String) -> IO (String)
postJson url json = do

  let tmp = "/tmp/idris_http_resp.json"
  payload <- json
  let cmd =
        "curl -X POST " ++ url ++
        " -H 'Content-Type: application/json'" ++
        " -d '{" ++ payload ++ "}'" ++
        " -o " ++ tmp ++ " >/dev/null 2>&1"
  _ <- the (IO Int) (System.system cmd)
  Right s <- readFile tmp | Left _ => exitFailure
  pure s

export
getJsonField : String -> Maybe String
getJsonField json =
  let xs = unpack json in
  case dropWhile (/= ':') xs of
    []        => Nothing
    (_ :: ys) =>
      case dropWhile (/= '"') ys of
        []        => Nothing
        (_ :: zs) =>
          let val = takeWhile (/= '"') zs
          in Just (pack val)

export
dropLast : String -> String
dropLast s =
  case reverse (unpack s) of
    []        => ""
    (_ :: xs) => pack (reverse xs)

-------------------------------------------------------
-- Execution Tools
-------------------------------------------------------

export
maybeApply : {domainSize, codomainSize : Nat} -> (Fin domainSize -> Fin codomainSize) -> Nat -> IO ()
maybeApply func domainEl = case maybeLT domainEl domainSize of
  Just pf => putStrLn (show (func (natToFinLT domainEl)))
  _ => putStrLn "Nothing"

export
maybeCompute : {oSize : Nat} -> (Fin oSize -> String) -> Nat -> IO ()
maybeCompute func outflow = case maybeLT outflow oSize of
  Just pf => putStrLn (show (func (natToFinLT outflow)))
  _ => putStrLn "Nothing"

export
printElem : Maybe (IO String) -> IO ()
printElem Nothing = printLn "Nothing"
printElem (Just ioStr) = do
  s <- ioStr
  printLn s