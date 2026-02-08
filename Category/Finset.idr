module Category.Finset

import Data.Fin
import Data.Vect
import Data.List
import Utils.Proofs
import Utils.FinsetOperations

------------------------------------------------------
-- COPRODUCT
------------------------------------------------------

public export
record DisjUnion where
    constructor MkDisjUnion
    left : Nat
    right : Nat
    inj1 : Fin left -> Fin (left + right)
    inj2 : Fin right -> Fin (left + right)

public export
record Union where
    constructor MkUnion
    left : Nat
    right : Nat
    inj1 : Fin left -> Fin (maximum left right)
    inj2 : Fin right -> Fin (maximum left right)

public export
disjointUnionOf : (left, right : Nat) -> DisjUnion 
disjointUnionOf leftSize rightSize = MkDisjUnion {
    left = leftSize,
    right = rightSize,
    inj1 = \lEl => weakenN rightSize lEl,
    inj2 = \rEl => shift leftSize rEl
}       

public export
unionOf : (left, right : Nat) -> Union
unionOf leftSize rightSize = MkUnion {
    left = leftSize,
    right = rightSize,
    inj1 = \lEl => weakenLTE lEl (maxLeft leftSize rightSize),
    inj2 = \rEl => weakenLTE rEl (maxRight leftSize rightSize)
}

public export
uniqueFromDisj : 
    {left, right, down : Nat} -> 
    (Fin left -> Fin down) -> 
    (Fin right -> Fin down) -> 
    (Fin (left + right) -> Fin down)
uniqueFromDisj leftDown rightDown x = 
    case splitFin {a = left} {b = right} x of
        Left  l => leftDown l
        Right r => rightDown r

public export
uniqueFromUnion : {left, right, down : Nat} ->
    LTE (maximum left right) down -> 
    (Fin (maximum left right) -> Fin down)
uniqueFromUnion inclPf = \unionEl => weakenLTE unionEl inclPf

------------------------------------------------------
-- PUSHOUT
------------------------------------------------------

public export
record Pushout (left, right : Nat) where
    constructor MkPushout
    size : Nat
    beta1 : Fin left -> Fin size
    beta2 : Fin right -> Fin size

-- Checks whether an element of g(fiber) has already been assigned a pushout element
-- It returns the first element found (if it exists); otherwise, it returns currentpEl 
public export
findEquality : {m, o : Nat} -> (Fin m -> Fin o) -> List (Fin m) -> Vect o (Maybe Nat) -> Nat -> Nat
findEquality g fiber rightMorph currentpEl = traverse fiber
    where
        traverse : List (Fin m) -> Nat
        traverse [] = currentpEl
        traverse (x :: xs) = case index (g x) rightMorph of
            Just existingPel => existingPel
            Nothing => traverse xs

-- Assigns a fixed pushout element pEl to each element in g(fiber)
public export
updateRightMorphism : {m, o : Nat} -> (Fin m -> Fin o) -> List (Fin m) -> Nat -> Vect o (Maybe Nat) -> Vect o (Maybe Nat)
updateRightMorphism g fiber pEl rightMorph = foldl update rightMorph fiber
    where
        update : Vect o (Maybe Nat) -> Fin m -> Vect o (Maybe Nat)
        update rightMorph apexEl = replaceAt (g apexEl) (Just pEl) rightMorph

-- Builds the two pushout-induced morphisms (taking the left one as the basis)
public export
buildPartialMorphisms : {m, n, o : Nat} -> (Fin m -> Fin n) -> (Fin m -> Fin o) -> (Vect n (Maybe Nat), Vect o (Maybe Nat), Nat)
buildPartialMorphisms f g = foldl build (replicate n Nothing, replicate o Nothing, 0) (List.allFins n)
    where
        build : (Vect n (Maybe Nat), Vect o (Maybe Nat), Nat) -> Fin n -> (Vect n (Maybe Nat), Vect o (Maybe Nat), Nat)
        build (leftMorph, rightMorph, currentpEl) leftEl = (newLeftMorph, newRightMorph, nextpEl)
            where
                fibf : List (Fin m)
                fibf = fiber f leftEl
                equality : Nat
                equality = findEquality g fibf rightMorph currentpEl
                newRightMorph : Vect o (Maybe Nat)
                newRightMorph = updateRightMorphism g fibf equality rightMorph
                newLeftMorph : Vect n (Maybe Nat)
                newLeftMorph = replaceAt leftEl (Just equality) leftMorph
                nextpEl : Nat
                nextpEl = if equality /= currentpEl then currentpEl else (currentpEl + 1)

-- The above function does not finalise the right morphism
-- This function checks which right elements do not have any pushout element
-- And allocate one incrementally, starting from the last pEl from the above function
public export
completeRightMorphism : {o : Nat} -> Vect o (Maybe Nat) -> Nat -> (Vect o (Maybe Nat), Nat)
completeRightMorphism rightMorph currentpEl = foldl complete (rightMorph, currentpEl) (List.allFins o)
  where
    complete : (Vect o (Maybe Nat), Nat) -> Fin o -> (Vect o (Maybe Nat), Nat)
    complete (rightMorph, currentpEl) rightEl = 
      case index rightEl rightMorph of
        Nothing => (replaceAt rightEl (Just currentpEl) rightMorph, currentpEl + 1)
        _ => (rightMorph, currentpEl)

public export
pushout : {m, n, o : Nat} -> (Fin m -> Fin n) -> (Fin m -> Fin o) -> Pushout n o
pushout f g = MkPushout (snd crm) leftMorphism rightMorphism
  where
    partialMorphisms = buildPartialMorphisms f g 
    leftMorph : Vect n (Maybe Nat)
    leftMorph = fst partialMorphisms    
    crm = completeRightMorphism (fst (snd partialMorphisms)) (snd (snd partialMorphisms))
    rightMorph = fst crm
    leftMorphism = \leftEl => 
        case index leftEl leftMorph of
            Just pEl => pEl
            Nothing => assert_total $ idris_crash "Error when building a pushout object (left morphism)"
    rightMorphism = \rightEl => 
        case index rightEl rightMorph of
            Just pEl => pEl
            Nothing => assert_total $ idris_crash "Error when building a pushout object (right morphism)"