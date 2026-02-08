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

----------------------------------------------------------------
-- We first construct the in-markers of Computon3 and Computon5
----------------------------------------------------------------

TrivialIn_c : Fin 2 -> Fin 2
TrivialIn_c port = case port of 0 => 0; 1 => 1
TrivialIn : Trivial
TrivialIn = mkTrivial 2 2 TrivialIn_c

-------------------- In-marker morphism of Computon3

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

-------------------- In-marker morphism of Computon5

-- Trivial_P -> P4
InMarker5_P : Fin 2 -> Fin 4
InMarker5_P = \port => case port of 0 => 0; 1 => 1
-- Proof that the P-component of InMarker5 is injective
[InMarker5_P_Inj] Injective InMarker5_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Inclusion Trivial_Sigma -> Sigma5
InMarker5_Sigma : Fin 2 -> Fin 2
InMarker5_Sigma type = type
-- Proof that the Sigma-component of InMarker5 is injective
[InMarker5_Sigma_Inj] Injective InMarker5_Sigma where
    injective eq = eq
-- Proof to decide whether InMarker5(P0)=P5+ holds
isInMarkerPrf5 : image InMarker5_P = inports (Primitive.obj Comp5)
isInMarkerPrf5 = case decEq (image InMarker5_P) (inports (Primitive.obj Comp5)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "The 'in-marker' of 'computon 5' must satisfy alphaP(P0)=P5+"
-- We invoke the factory to build the InMarker
InMarker5 : InMarker TrivialIn (Primitive.obj Comp5)
InMarker5 = case mkInMarker TrivialIn (Primitive.obj Comp5) InMarker5_P InMarker5_Sigma InMarker5_P_Inj InMarker5_Sigma_Inj isInMarkerPrf5 of
    Just marker => marker
    Nothing => assert_total $ idris_crash "Error building the 'in-marker' of 'computon 5'"

----------------------------------------------------------------
-- We now construct the out-markers of Computon3 and Computon5
----------------------------------------------------------------

-------------------- Out-marker morphism of Computon3

-- Trivial_P -> P3
OutMarker3_P : Fin 2 -> Fin 4
OutMarker3_P = \port => case port of 0 => 2; 1 => 3
-- Proof that the P-component of OutMarker3 is injective
[OutMarker3_P_Inj] Injective OutMarker3_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Inclusion Trivial_Sigma -> Sigma3
OutMarker3_Sigma : Fin 2 -> Fin 2
OutMarker3_Sigma type = type
-- Proof that the Sigma-component of OutMarker3 is injective
[OutMarker3_Sigma_Inj] Injective OutMarker3_Sigma where
    injective eq = eq
-- Proof to decide whether OutMarker3(P0)=P3- holds
isOutMarkerPrf3 : image OutMarker3_P = outports (Primitive.obj Comp3)
isOutMarkerPrf3 = case decEq (image OutMarker3_P) (outports (Primitive.obj Comp3)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "The 'out-marker' of 'computon 3' must satisfy alphaP(P0)=P3-"
-- We invoke the factory to build the OutMarker
-- Since the domains of the in- and out-markers of Comp3 are isomorphic, we reuse TrivialIn
OutMarker3 : OutMarker TrivialIn (Primitive.obj Comp3)
OutMarker3 = case mkOutMarker TrivialIn (Primitive.obj Comp3) OutMarker3_P OutMarker3_Sigma OutMarker3_P_Inj OutMarker3_Sigma_Inj isOutMarkerPrf3 of
    Just marker => marker
    Nothing => assert_total $ idris_crash "Error building the 'out-marker' of 'computon 3'"

-------------------- Out-marker morphism of Computon5

-- Trivial_P -> P5
OutMarker5_P : Fin 2 -> Fin 4
OutMarker5_P = \port => case port of 0 => 2; 1 => 3
-- Proof that the P-component of OutMarker5 is injective
[OutMarker5_P_Inj] Injective OutMarker5_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Inclusion Trivial_Sigma -> Sigma5
OutMarker5_Sigma : Fin 2 -> Fin 2
OutMarker5_Sigma type = type
-- Proof that the Sigma-component of OutMarker5 is injective
[OutMarker5_Sigma_Inj] Injective OutMarker5_Sigma where
    injective eq = eq
-- Proof to decide whether OutMarker5(P0)=P5- holds
isOutMarkerPrf5 : image OutMarker5_P = outports (Primitive.obj Comp5)
isOutMarkerPrf5 = case decEq (image OutMarker5_P) (outports (Primitive.obj Comp5)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "The 'out-marker' of 'computon 5' must satisfy alphaP(P0)=P5-"
-- We invoke the factory to build the OutMarker
-- Since the domains of the in- and out-markers of Comp5 are isomorphic, we reuse TrivialIn
OutMarker5 : OutMarker TrivialIn (Primitive.obj Comp5)
OutMarker5 = case mkOutMarker TrivialIn (Primitive.obj Comp5) OutMarker5_P OutMarker5_Sigma OutMarker5_P_Inj OutMarker5_Sigma_Inj isOutMarkerPrf5 of
    Just marker => marker
    Nothing => assert_total $ idris_crash "Error building the 'out-marker' of 'computon 5'"

----------------------------------------------------------------
-- Finally, we construct our closed branching composite
----------------------------------------------------------------

-- We need to prove that Computon3 and Computon5 are connected
-- To decide this, we use the provided function isConnected
ConnectednessPrf3 = case soDec (isConnected (Primitive.obj Comp3)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "Computon3 is not connected" 
ConnectednessPrf5 = case soDec (isConnected (Primitive.obj Comp5)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "Computon5 is not connected" 

-- We simply invoke the factory to build a closed branching computon
ClosedBranching : Computon
ClosedBranching = BRA_CLOSED TrivialIn TrivialIn (Primitive.obj Comp3) (Primitive.obj Comp5) InMarker3 InMarker5 OutMarker3 OutMarker5 ConnectednessPrf3 ConnectednessPrf5

---------------------------------------------------
-- EXECUTING OUR CLOSED BRANCHING COMPUTON
-- It chooses to compute either x1+1 or x1! non-deterministically
-- In this example: x1=6
-- So the result can be either x3=x1+1=7 or x3=x1!=720
---------------------------------------------------

initialState : Vect 4 (Maybe (IO String))
initialState = [Just (pure "*"), Just (pure "6"), -- inputs (x0,x1)
    Nothing, Nothing] -- outputs (x2,x3)

execute : IO () 
execute = do
    finalState <- compute ClosedBranching initialState
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"