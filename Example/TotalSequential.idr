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
-- TOTAL SEQUENCING: Computon1 >> Computon3
---------------------------------------------------

Trivial2_c : Fin 2 -> Fin 2
Trivial2_c port = case port of 0 => 0; 1 => 1
Trivial2 : Trivial
Trivial2 = mkTrivial 2 2 Trivial2_c

-------------------- We first construct the monorphism Alpha3 : Trivial2 -> Computon1

-- Trivial2_U -> U1
Alpha3_U : Fin 0 -> Fin 1
Alpha3_U unit = absurd (uninhabited unit)
-- Trivial2_P -> P1
Alpha3_P : Fin 2 -> Fin 5
Alpha3_P port = case port of 0 => 3; 1 => 4
-- Trivial2_I -> I1
Alpha3_I : Fin 0 -> Fin 3
Alpha3_I inflow = absurd (uninhabited inflow)
-- Trivial2_O -> O1
Alpha3_O : Fin 0 -> Fin 2
Alpha3_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial2_Sigma -> Sigma1
Alpha3_Sigma : Fin 2 -> Fin 2
Alpha3_Sigma type = type
-- Proof that Alpha3_U is injective
[Alpha3_U_Inj] Injective Alpha3_U where injective _ _ pf impossible
-- Proof that Alpha3_P is injective
[Alpha3_P_Inj] Injective Alpha3_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl    
-- Proof that Alpha3_I is injective
[Alpha3_I_Inj] Injective Alpha3_I where injective _ _ pf impossible
-- Proof that Alpha3_O is injective
[Alpha3_O_Inj] Injective Alpha3_O where injective _ _ pf impossible
-- Proof that Alpha3_Sigma is injective
[Alpha3_Sigma_Inj] Injective Alpha3_Sigma where
    injective eq = eq
-- Constructing the monomorphism Trivial2 -> Computon1
Alpha3 :  Monomorphism (Trivial.obj Trivial2) (Primitive.obj Comp1)
Alpha3 = case mkComputonMonomorphism (Trivial.obj Trivial2) (Primitive.obj Comp1) Alpha3_U Alpha3_P Alpha3_I Alpha3_O Alpha3_Sigma Alpha3_U_Inj Alpha3_P_Inj Alpha3_I_Inj Alpha3_O_Inj Alpha3_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha3: " 

-------------------- Next, we construct the monorphism Alpha4 : Trivial2 -> Computon3

-- Trivial2_U -> U3
Alpha4_U : Fin 0 -> Fin 1
Alpha4_U unit = absurd (uninhabited unit)
-- Trivial2_P -> P3
Alpha4_P : Fin 2 -> Fin 4
Alpha4_P port = case port of 0 => 0; 1 => 1
-- Trivial2_I -> I3
Alpha4_I : Fin 0 -> Fin 2
Alpha4_I inflow = absurd (uninhabited inflow)
-- Trivial2_O -> O3
Alpha4_O : Fin 0 -> Fin 2
Alpha4_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial2_Sigma -> Sigma3
Alpha4_Sigma : Fin 2 -> Fin 2
Alpha4_Sigma type = type
-- Proof that Alpha4_U is injective
[Alpha4_U_Inj] Injective Alpha4_U where injective _ _ pf impossible
-- Proof that Alpha4_P is injective
[Alpha4_P_Inj] Injective Alpha4_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl    
-- Proof that Alpha4_I is injective
[Alpha4_I_Inj] Injective Alpha4_I where injective _ _ pf impossible
-- Proof that Alpha4_O is injective
[Alpha4_O_Inj] Injective Alpha4_O where injective _ _ pf impossible
-- Proof that Alpha4_Sigma is injective
[Alpha4_Sigma_Inj] Injective Alpha4_Sigma where
    injective eq = eq
-- Constructing the monomorphism Trivial2 -> Computon3
Alpha4 = case mkComputonMonomorphism (Trivial.obj Trivial2) (Primitive.obj Comp3) Alpha4_U Alpha4_P Alpha4_I Alpha4_O Alpha4_Sigma Alpha4_U_Inj Alpha4_P_Inj Alpha4_I_Inj Alpha4_O_Inj Alpha4_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha4: " 

-------------------- Here, we prove that the span formed by Alpha3 and Alpha4 is sequentiable
outPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha3))) (outports (Primitive.obj Comp1)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha3_P(P0) must be equal to P1-"
inPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha4))) (inports (Primitive.obj Comp3)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha4_P(P0) must be equal to P3+"

-------------------- Finally, we use our Idris factory to construct our total sequential computon
TotalSeq : Computon
TotalSeq = SEQ Trivial2 (Primitive.obj Comp1) (Primitive.obj Comp3) Alpha3 Alpha4 outPrf inPrf

---------------------------------------------------
-- EXECUTING OUR TOTAL SEQUENTIAL COMPUTON
-- It computes (x1*x2) first and then adds 1 sequentially
-- In this example: x1=6 and x2=3
-- So the result is: x6=(x1*x2)+1=19
---------------------------------------------------

initialState : Vect 7 (Maybe (IO String))
initialState = [Just (pure "*"), Just (pure "6"), Just (pure "3"), -- inputs of comp1 (x0,x1,x2)
    Nothing, Nothing, -- inputs of comp3 (x3,x4)
    Nothing, Nothing] -- inputs of comp1 (x5,x6)

execute : IO () 
execute = do
    finalState <- compute TotalSeq initialState
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"