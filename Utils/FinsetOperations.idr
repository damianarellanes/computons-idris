module Utils.FinsetOperations

import Data.Fin
import Data.List

-----------------------------------------
-- OPERATIONS ON FINITE SETS
-----------------------------------------

public export
splitFin : {a, b : Nat} -> Fin (a + b) -> Either (Fin a) (Fin b)
splitFin {a = Z} x = Right x
splitFin {a = S l} FZ = Left FZ
splitFin {a = S l}  (FS k) =
  case splitFin {a = l} {b} k of
    Left  i => Left (FS i)
    Right j => Right j

public export
codomain : {b : Nat} -> (Fin a -> Fin b) -> List (Fin b)
codomain f = (allFins b)

public export
fiber : {a, b : Nat} -> (Fin a -> Fin b) -> Fin b -> List (Fin a)
fiber f bEl = filter (\aEl => f aEl == bEl) (allFins a)

public export
restrictedImage : {a, b : Nat} -> (Fin a -> Fin b) -> List (Fin a) -> List (Fin b)
restrictedImage f domain = [f x | x <- domain]

public export
image : {a, b : Nat} -> (Fin a -> Fin b) -> List (Fin b)
image f = restrictedImage f (allFins a)

public export
imageComplement : {a, b : Nat} -> (Fin a -> Fin b) -> List (Fin b)
imageComplement f = filter (\bEl => not (elem bEl imf)) (allFins b)
    where
        imf : List (Fin b)
        imf = image f

public export
emptyInto : (a : Type) -> (Fin 0 -> a)
emptyInto x = (\y => absurd (uninhabited y)) 

public export
emptyFrom : {a, b : Nat} -> (prf : a = 0) -> Fin a -> Fin b
emptyFrom {a} prf k =
  let k0 : Fin 0
      k0 = replace {p = Fin} prf k
  in case k0 of {}

public export
emptyFromInjective : {a, b : Nat} -> (prf : a = 0) -> Injective (emptyFrom {a} {b} prf)
emptyFromInjective prf =
  MkInjective {f = emptyFrom prf} inj
  where
    inj : {x : Fin a} -> {y : Fin a} -> emptyFrom prf x = emptyFrom prf y -> x = y
    inj {x} {y} _ =
      let x0 : Fin 0
          x0 = replace {p = Fin} prf x
      in case x0 of {}

public export
isInjectiveOn : {a, b : Nat} -> (Fin a -> Fin b) -> List (Fin a) -> List (Fin b) -> Bool
isInjectiveOn f domain codomain = 
    case List.find (\bEl => length (fiber f bEl) > 1) (allFins b) of
        Just _ => False
        Nothing => True

public export
isInjective : {a, b : Nat} -> (Fin a -> Fin b) -> Bool
isInjective f = isInjectiveOn f (allFins a) (allFins b)

public export
isSurjectiveOn : {a, b : Nat} -> (Fin a -> Fin b) -> List (Fin a) -> List (Fin b) -> Bool
isSurjectiveOn f domain codomain = length (nub [f x | x <- domain]) == length codomain

public export
isSurjective : {a, b : Nat} -> (Fin a -> Fin b) -> Bool
isSurjective f = isSurjectiveOn f (allFins a) (allFins b)

public export
Surjective : {a, b : Type} -> (a -> b) -> Type
Surjective f = (b : b) -> (a : a ** f a = b)
