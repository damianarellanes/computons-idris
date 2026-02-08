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
-- PARTIAL SEQUENCING: Computon1 >> Computon2
---------------------------------------------------

Trivial1_c : Fin 2 -> Fin 2
Trivial1_c port = case port of 0 => 0; 1 => 1
Trivial1 : Trivial
Trivial1 = mkTrivial 2 2 Trivial1_c

-------------------- We first construct the monorphism Alpha1 : Trivial1 -> Computon1

-- Trivial1_U -> U1
Alpha1_U : Fin 0 -> Fin 1
Alpha1_U unit = absurd (uninhabited unit)
-- Trivial1_P -> P1
Alpha1_P : Fin 2 -> Fin 5
Alpha1_P port = case port of 0 => 3; 1 => 4
-- Trivial1_I -> I1
Alpha1_I : Fin 0 -> Fin 3
Alpha1_I inflow = absurd (uninhabited inflow)
-- Trivial1_O -> O1
Alpha1_O : Fin 0 -> Fin 2
Alpha1_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial1_Sigma -> Sigma1
Alpha1_Sigma : Fin 2 -> Fin 2
Alpha1_Sigma type = type
-- Proof that Alpha1_U is injective
[Alpha1_U_Inj] Injective Alpha1_U where injective _ _ pf impossible
-- Proof that Alpha1_P is injective
[Alpha1_P_Inj] Injective Alpha1_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl    
-- Proof that Alpha1_I is injective
[Alpha1_I_Inj] Injective Alpha1_I where injective _ _ pf impossible
-- Proof that Alpha1_O is injective
[Alpha1_O_Inj] Injective Alpha1_O where injective _ _ pf impossible
-- Proof that Alpha1_Sigma is injective
[Alpha1_Sigma_Inj] Injective Alpha1_Sigma where
    injective eq = eq
-- Constructing the monomorphism Trivial1 -> Computon1
Alpha1 = case mkComputonMonomorphism (Trivial.obj Trivial1) (Primitive.obj Comp1) Alpha1_U Alpha1_P Alpha1_I Alpha1_O Alpha1_Sigma Alpha1_U_Inj Alpha1_P_Inj Alpha1_I_Inj Alpha1_O_Inj Alpha1_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha1: " 

-------------------- Next, we construct the monorphism Alpha2 : Trivial1 -> Computon2

-- Trivial1_U -> U2
Alpha2_U : Fin 0 -> Fin 1
Alpha2_U unit = absurd (uninhabited unit)
-- Trivial1_P -> P2
Alpha2_P : Fin 2 -> Fin 5
Alpha2_P port = case port of 0 => 0; 1 => 1
-- Trivial1_I -> I2
Alpha2_I : Fin 0 -> Fin 3
Alpha2_I inflow = absurd (uninhabited inflow)
-- Trivial1_O -> O2
Alpha2_O : Fin 0 -> Fin 2
Alpha2_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial1_Sigma -> Sigma2
Alpha2_Sigma : Fin 2 -> Fin 3
Alpha2_Sigma type = weakenN 1 type
-- Proof that Alpha2_U is injective
[Alpha2_U_Inj] Injective Alpha2_U where injective _ _ pf impossible
-- Proof that Alpha2_P is injective
[Alpha2_P_Inj] Injective Alpha2_P where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl    
-- Proof that Alpha2_I is injective
[Alpha2_I_Inj] Injective Alpha2_I where injective _ _ pf impossible
-- Proof that Alpha2_O is injective
[Alpha2_O_Inj] Injective Alpha2_O where injective _ _ pf impossible
-- Proof that Alpha2_Sigma is injective
[Alpha2_Sigma_Inj] Injective Alpha2_Sigma where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible    
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl  
-- Constructing the monomorphism Trivial1 -> Computon2
Alpha2 = case mkComputonMonomorphism (Trivial.obj Trivial1) (Primitive.obj Comp2) Alpha2_U Alpha2_P Alpha2_I Alpha2_O Alpha2_Sigma Alpha2_U_Inj Alpha2_P_Inj Alpha2_I_Inj Alpha2_O_Inj Alpha2_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha2: " 

-------------------- Here, we prove that the span formed by Alpha1 and Alpha2 is sequentiable
outPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha1))) (outports (Primitive.obj Comp1)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha1_P(P0) must be a subset of P1-"
inPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha2))) (inports (Primitive.obj Comp2)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha2_P(P0) must be a subset of P2+"

-------------------- Finally, we use our Idris factory to construct our partial sequential computon
PartialSeq : Computon
PartialSeq = SEQ Trivial1 (Primitive.obj Comp1) (Primitive.obj Comp2) Alpha1 Alpha2 outPrf inPrf

---------------------------------------------------
-- EXECUTING OUR PARTIAL SEQUENTIAL COMPUTON
-- It computes x1*x2 first and then adds x5 sequentially
-- In this example: x1=6, x2=3 and x5=2.1
-- So the result is: x7=(x1*x2)+x5=20.1
---------------------------------------------------

initialState : Vect 8 (Maybe (IO String))
initialState = [Just (pure "*"), Just (pure "6"), Just (pure "3"), -- inputs of comp1 (x0,x1,x2)
    Nothing, Nothing, Just (pure "2.1"), -- inputs of comp2 (x3,x4,x5)
    Nothing, Nothing] -- outputs of comp2 (x6,x7)

execute : IO () 
execute = do
    finalState <- compute PartialSeq initialState
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"