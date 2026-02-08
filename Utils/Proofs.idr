module Utils.Proofs

import Data.Fin
import Decidable.Equality
import Data.List
import Data.List.Elem

-- Reflexivity lemma for LTE
public export
reflLTE : {n : Nat} -> LTE n n
reflLTE {n = Z} = LTEZero
reflLTE {n = S k} = LTESucc reflLTE

-- Lemma: x <= maximum x y
public export
maxLeft : (x, y : Nat) -> LTE x (maximum x y)
maxLeft Z y = LTEZero -- maximum Z y = y, and 0 ≤ y is LTEZero
maxLeft (S n) Z = reflLTE {n = S n} -- maximum (S n) Z = S n, so we need S n ≤ S n
maxLeft (S n) (S m) = LTESucc (maxLeft n m) -- maximum (S n) (S m) = S (maximum n m) -- But n ≤ maximum n m -- so S n ≤ S (maximum n m)

-- Lemma: y ≤ maximum x y
public export
maxRight : (x, y : Nat) -> LTE y (maximum x y)
maxRight x Z = case x of
    Z => LTEZero                 -- maximum 0 0 = 0
    (S k) => LTEZero                 -- maximum (S k) 0 = S k, so 0 ≤ S k
maxRight Z (S m) = reflLTE {n = (S m)} -- maximum 0 (S m) = S m, so S m ≤ S m
maxRight (S n) (S m) = LTESucc (maxRight n m) -- maximum (S n) (S m) = S (maximum n m) -- But m ≤ maximum n m

-- Lemma: If x ≤ c and y ≤ c, then maximum(x, y) ≤ c:
public export
supremum : (x, y, c : Nat) -> LTE x c -> LTE y c -> LTE (maximum x y) c
supremum Z Z c xLTEc yLTEc = xLTEc -- case: maximum 0 0 = 0 so we prove 0 ≤ c
supremum Z (S y) c xLTEc yLTEc = yLTEc -- case: maximum 0 (S y) = S y so we prove S y ≤ c
supremum (S x) Z c xLTEc yLTEc = xLTEc -- case: maximum (S x) 0 = S x so we prove S x ≤ c
-- case: max (S x) (S y) = S (max x y)
-- here LTE (S x) c and LTE (S y) c force c = S c',
-- so we pattern match on c, xLTEc and yLTEc accordingly:
supremum (S x) (S y) (S c) (LTESucc xLTEc) (LTESucc yLTEc) = LTESucc (supremum x y c xLTEc yLTEc)

-- Returns a proof that x > 0
public export
isLT0 : (x : Nat) -> So (integerLessThanNat 0 x)
isLT0 Z = assert_total $ idris_crash "algorithm returned 0"
isLT0 (S k) = Oh

public export
ltPlusZero :
  (x, y : Nat) ->
  So (integerLessThanNat 0 x) ->
  So (integerLessThanNat 0 (x + y))
ltPlusZero Z     y pfx impossible
ltPlusZero (S k) y _   = Oh

public export
emptyFinInjective : {y : Nat} -> (f : Fin 0 -> Fin y) -> Injective f
emptyFinInjective f = MkInjective inj
  where
    inj : {x0 : Fin 0} -> {y0 : Fin 0} -> f x0 = f y0 -> x0 = y0
    inj {x0} {y0} eq = case x0 of {}

public export
Subset : List a -> List a -> Type
Subset []       ys = ()
Subset (x :: xs) ys = (Elem x ys, Subset xs ys)

public export
decSubset : DecEq a => (xs : List a) -> (ys : List a) -> Dec (Subset xs ys)
decSubset [] ys = Yes ()
decSubset (x :: xs) ys =
  case isElem x ys of
    Yes ex =>
      case decSubset xs ys of
        Yes rest => Yes (ex, rest)
        No contra => No (\(_, r) => contra r)
    No contra =>
      No (\(ex, _) => contra ex)

public export
soDec : (b : Bool) -> Dec (So b)
soDec True  = Yes Oh
soDec False = No (\prf => case prf of {})

public export
isInclusion : {a, b : Nat} -> LTE a b -> (Fin a -> Fin b) ->  Bool
isInclusion aLTEb f = all (\x => f x == weakenLTE x aLTEb) (List.allFins a)