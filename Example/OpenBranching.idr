import Category.Computons
import Category.ComputonColimits
import Category.Finset
import Utils.FinsetOperations
import Utils.Proofs
import Runtime.Operation
import Runtime.Tools
import Data.Fin
import Data.Vect
import Data.List
import Data.List.Elem
import Decidable.Equality
import Example.PrimitiveComputons

---------------------------------------------------
-- OPEN BRANCHING: Computon3 ? Computon4
---------------------------------------------------

Trivial_c : Fin 2 -> Fin 2
Trivial_c port = case port of 0 => 0; 1 => 1
TrivialIn : Trivial
TrivialIn = mkTrivial 2 2 Trivial_c

-------------------- We first construct the in-marker morphism of Computon3

-- Trivial_P -> P3
InMarker3_P : Fin 2 -> Fin 4
InMarker3_P = \port => case port of 0 => 0; 1 => 1
-- Proof that the P-component of InMarker3 is injective
[InMarker3_P_Inj] Injective InMarker3_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Inclusion Trivial_Sigma -> Sigma3
InMarker3_Sigma : Fin 2 -> Fin 2
InMarker3_Sigma type = type
-- Proof that the Sigma-component of InMarker3 is injective
[InMarker3_Sigma_Inj] Injective InMarker3_Sigma where
    injective eq = eq
-- Proof to decide whether InMarker3(P0)=P3+ holds
isInMarkerPrf3 : image InMarker3_P = inports (Primitive.obj Comp3)
isInMarkerPrf3 = case decEq (image InMarker3_P) (inports (Primitive.obj Comp3)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "The 'in-marker' of 'computon 3' must satisfy alphaP(P0)=P3+"
-- We invoke the factory to build the InMarker
InMarker3 : InMarker TrivialIn (Primitive.obj Comp3)
InMarker3 = case mkInMarker TrivialIn (Primitive.obj Comp3) InMarker3_P InMarker3_Sigma InMarker3_P_Inj InMarker3_Sigma_Inj isInMarkerPrf3 of
    Just marker => marker
    Nothing => assert_total $ idris_crash "Error building the 'in-marker' of 'computon 3'"

-------------------- Next, we construct the in-marker morphism of Computon4

-- Trivial_P -> P4
InMarker4_P : Fin 2 -> Fin 4
InMarker4_P = \port => case port of 0 => 0; 1 => 1
-- Proof that the P-component of InMarker4 is injective
[InMarker4_P_Inj] Injective InMarker4_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Inclusion Trivial_Sigma -> Sigma4
InMarker4_Sigma : Fin 2 -> Fin 3
InMarker4_Sigma type = weakenN 1 type
-- Proof that the Sigma-component of InMarker4 is injective
[InMarker4_Sigma_Inj] Injective InMarker4_Sigma where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof to decide whether InMarker4(P0)=P4+ holds
isInMarkerPrf4 : image InMarker4_P = inports (Primitive.obj Comp4)
isInMarkerPrf4 = case decEq (image InMarker4_P) (inports (Primitive.obj Comp4)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "The 'in-marker' of 'computon 4' must satisfy alphaP(P0)=P4+"
-- We invoke the factory to build the InMarker
InMarker4 : InMarker TrivialIn (Primitive.obj Comp4)
InMarker4 = case mkInMarker TrivialIn (Primitive.obj Comp4) InMarker4_P InMarker4_Sigma InMarker4_P_Inj InMarker4_Sigma_Inj isInMarkerPrf4 of
    Just marker => marker
    Nothing => assert_total $ idris_crash "Error building the 'in-marker' of 'computon 4'"


-------------------- Finally, we construct our open branching composite via the factory provided

OpenBranching : Computon
OpenBranching = BRA_OPEN TrivialIn (Primitive.obj Comp3) (Primitive.obj Comp4) InMarker3 InMarker4

---------------------------------------------------
-- EXECUTING OUR OPEN BRANCHING COMPUTON
-- It chooses to compute either x1+1 or x1-1 non-deterministically
-- In this example: x1=6
-- So the result can be either x3=x1+1=7 or x5=x1-1=5
---------------------------------------------------

initialState : Vect 6 (Maybe (IO String))
initialState = [Just (pure "*"), Just (pure "6"), -- inputs (x0,x1)
    Nothing, Nothing, -- outputs of comp3 (x2,x3)
    Nothing, Nothing] -- outputs of comp4 (x4,x5)

execute : IO () 
execute = do
    finalState <- compute OpenBranching initialState
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"