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
import Example.Async 

----------------------------------------------------------------
-- SYNCHRONOUS PARALLELISING FOR THE ASYNC Computon1+Computon2
----------------------------------------------------------------

-------------------- We first construct our glue computon

-- Inflows -> Ports
Sfunc : Fin 2 -> Fin 3
Sfunc 0 = 0
Sfunc 1 = 1
-- Outflows -> Ports
T : Fin 1 -> Fin 3
T 0 = 2
-- Outflows -> Units
Sigma : Fin 1 -> Fin 1
Sigma 0 = 0
-- Inflows -> Units
Tau : Fin 2 -> Fin 1
Tau 0 = 0
Tau 1 = 0
-- Ports -> Types
c : Fin 3 -> Fin 1 
c port = 0
-- Inflows -> Outflows
R : Fin 2 -> Fin 1
R inflow = 0
-- Outflows -> Devices
f : Fin 1 -> String
f 0 = "http://localhost:8080/glue/epsilon"
-- Proof that s is injective
[sInj] Injective Sfunc where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that t is injective
[tInj] Injective T where
    injective {x = FZ} {y = FZ} _ = Refl
-- Proof that sigma is surjective
sigmaSurj : Surjective Sigma
sigmaSurj FZ = (FZ ** Refl)
-- Proof that tau is surjective
tauSurj : Surjective Tau
tauSurj FZ = (FZ ** Refl)
-- Proof that r is surjective
rSurj : Surjective R
rSurj FZ = (FZ ** Refl)

-- Invoking the factory to create the glue computon with the above components
Glue : Primitive
Glue = case mkPrimitive Sfunc T Sigma Tau c R f sInj tInj sigmaSurj tauSurj rSurj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the glue computon: " $ err

-------------------- Next, we construct our partial sequential computon "(Computon1 + Computon2) >> Glue"

Trivial1_c : Fin 2 -> Fin 1
Trivial1_c port = 0
Trivial1 : Trivial
Trivial1 = mkTrivial 2 1 Trivial1_c

-- We first construct the monorphism Alpha1 : Trivial1 -> (Computon1 + Computon2)

-- Trivial1_U -> (U1 + U2)
Alpha1_U : Fin 0 -> Fin 2
Alpha1_U unit = absurd (uninhabited unit)
-- Trivial1_P -> (P1 + P2)
Alpha1_P : Fin 2 -> Fin 10
Alpha1_P port = case port of 0 => 3; 1 => 8
-- Trivial1_I -> (I1 + I2)
Alpha1_I : Fin 0 -> Fin 6
Alpha1_I inflow = absurd (uninhabited inflow)
-- Trivial1_O -> (O1 + O2)
Alpha1_O : Fin 0 -> Fin 4
Alpha1_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial1_Sigma -> (Sigma1 + Sigma2)
Alpha1_Sigma : Fin 1 -> Fin 3
Alpha1_Sigma type = weakenN 2 type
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
    injective {x = FZ} {y = FZ} _ = Refl
-- Constructing the monomorphism Trivial1 -> (Computon1 + Computon2)
Alpha1 :  Monomorphism (Trivial.obj Trivial1) Async
Alpha1 = case mkComputonMonomorphism (Trivial.obj Trivial1) Async Alpha1_U Alpha1_P Alpha1_I Alpha1_O Alpha1_Sigma Alpha1_U_Inj Alpha1_P_Inj Alpha1_I_Inj Alpha1_O_Inj Alpha1_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha1: " 

-- Next, we construct the monorphism Alpha2 : Trivial1 -> Glue

-- Trivial1_U -> U
Alpha2_U : Fin 0 -> Fin 1
Alpha2_U unit = absurd (uninhabited unit)
-- Trivial1_P -> P
Alpha2_P : Fin 2 -> Fin 3
Alpha2_P port = case port of 0 => 0; 1 => 1
-- Trivial1_I -> I
Alpha2_I : Fin 0 -> Fin 2
Alpha2_I inflow = absurd (uninhabited inflow)
-- Trivial1_O -> O
Alpha2_O : Fin 0 -> Fin 1
Alpha2_O outflow = absurd (uninhabited outflow)
-- Inclusion Trivial1_Sigma -> Sigma
Alpha2_Sigma : Fin 1 -> Fin 1
Alpha2_Sigma type = type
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
    injective eq = eq
-- Constructing the monomorphism Trivial1 -> Glue
Alpha2 :  Monomorphism (Trivial.obj Trivial1) (Primitive.obj Glue)
Alpha2 = case mkComputonMonomorphism (Trivial.obj Trivial1) (Primitive.obj Glue) Alpha2_U Alpha2_P Alpha2_I Alpha2_O Alpha2_Sigma Alpha2_U_Inj Alpha2_P_Inj Alpha2_I_Inj Alpha2_O_Inj Alpha2_Sigma_Inj of
    Just mono => mono
    Nothing => assert_total $ idris_crash "Error building the monomorphism alpha2: " 

-- Here, we prove that the span formed by Alpha1 and Alpha2 is sequentiable
outPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha1))) (outports Async) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha1_P(P0) must be a subset of the outports of (Comp1+Comp2)"
inPrf = case decSubset (image (Morphism.mp (Monomorphism.morphism Alpha2))) (inports (Primitive.obj Glue)) of
    Yes pf => pf
    No _ => assert_total $ idris_crash "alpha2_P(P0) must be a subset of the inports of Glue"

-- Now, we simply use our Idris factory to construct our partial sequential computon (i.e., the SYNC composite)
Sync : Computon
Sync = SEQ Trivial1 Async (Primitive.obj Glue) Alpha1 Alpha2 outPrf inPrf

---------------------------------------------------
-- EXECUTING OUR SYNC COMPUTON
-- It computes (x1*x2) and (x6+x7) at the same time
-- In this example: x1=6, x2=3, x6=4 and x7=2.5
-- So the result is: x4=x1*x2=18, x9=x6+x7=6.5
---------------------------------------------------

initialStateSync : Vect 11 (Maybe (IO String))
initialStateSync = [Just (pure "*"), Just (pure "6"), Just (pure "3"), -- inputs of comp1 (x0,x1,x2)
    Nothing, Nothing, -- outputs of comp1 (x3,x4)
    Just (pure "*"), Just (pure "4"), Just (pure "2.5"), -- inputs of comp2 (x5,x6,x7)
    Nothing, Nothing, -- outputs of comp2 (x8,x9)
    Nothing] -- output of glue (x10)

executeSync : IO () 
executeSync = do
    finalState <- compute Sync initialStateSync
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"
