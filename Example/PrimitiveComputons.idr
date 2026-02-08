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

------------------------------------------------------------------------------------------
-- MULTIPLICATION PRIMITIVE
-- |U1|=1, |P1|=5, |I1|=3, |O1|=2, |Sigma1|=2
-- B1 = {http://localhost:8080/unit1/epsilon, http://localhost:8080/unit1/multiply}
------------------------------------------------------------------------------------------

-- Inflows -> Ports
S1 : Fin 3 -> Fin 5
S1 0 = 0
S1 1 = 1
S1 2 = 2
-- Outflows -> Ports
T1 : Fin 2 -> Fin 5 
T1 0 = 3
T1 1 = 4
-- Outflows -> Units
Sigma1 : Fin 2 -> Fin 1
Sigma1 0 = 0
Sigma1 1 = 0
-- Inflows -> Units
Tau1 : Fin 3 -> Fin 1
Tau1 0 = 0
Tau1 1 = 0
Tau1 2 = 0
-- Ports -> Types
c1 : Fin 5 -> Fin 2 
c1 0 = 0
c1 1 = 1
c1 2 = 1
c1 3 = 0
c1 4 = 1
-- Inflows -> Outflows
R1 : Fin 3 -> Fin 2
R1 0 = 0
R1 1 = 1
R1 2 = 1
-- Outflows -> Devices
f1 : Fin 2 -> String
f1 0 = "http://localhost:8080/unit1/epsilon"
f1 1 = "http://localhost:8080/unit1/multiply"
-- Proof that s1 is injective
[s1Inj] Injective S1 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FZ} {y = FS (FS FZ)} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
    injective {x = FS FZ} {y = FS (FS FZ)} pf impossible
    injective {x = FS (FS FZ)} {y = FZ} pf impossible
    injective {x = FS (FS FZ)} {y = FS FZ} pf impossible
    injective {x = FS (FS FZ)} {y = FS (FS FZ)} _ = Refl
-- Proof that t1 is injective
[t1Inj] Injective T1 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that sigma1 is surjective
sigma1Surj : Surjective Sigma1
sigma1Surj FZ = (FZ ** Refl)
-- Proof that tau1 is surjective
tau1Surj : Surjective Tau1
tau1Surj FZ = (FZ ** Refl)
-- Proof that r1 is surjective
r1Surj : Surjective R1
r1Surj FZ = (FZ ** Refl)
r1Surj (FS FZ) = (FS FZ ** Refl)

-- Invoking the factory to create the primitive computon 1 with the above components
Comp1 : Primitive
Comp1 = case mkPrimitive S1 T1 Sigma1 Tau1 c1 R1 f1 s1Inj t1Inj sigma1Surj tau1Surj r1Surj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the primitive computon 1: " $ err

------------------------------------------------------------------------------------------
-- ADDITION PRIMITIVE
-- |U2|=1, |P2|=5, |I2|=3, |O2|=2, |Sigma2|=3
-- B2 = {http://localhost:8080/unit2/epsilon, http://localhost:8080/unit2/add}
------------------------------------------------------------------------------------------

-- Inflows -> Ports
S2 : Fin 3 -> Fin 5
S2 0 = 0
S2 1 = 1
S2 2 = 2
-- Outflows -> Ports
T2 : Fin 2 -> Fin 5 
T2 0 = 3
T2 1 = 4
-- Outflows -> Units
Sigma2 : Fin 2 -> Fin 1
Sigma2 0 = 0
Sigma2 1 = 0
-- Inflows -> Units
Tau2 : Fin 3 -> Fin 1
Tau2 0 = 0
Tau2 1 = 0
Tau2 2 = 0
-- Ports -> Types
c2 : Fin 5 -> Fin 3 
c2 0 = 0
c2 1 = 1
c2 2 = 2
c2 3 = 0
c2 4 = 2
-- Inflows -> Outflows
R2 : Fin 3 -> Fin 2
R2 0 = 0
R2 1 = 1
R2 2 = 1
-- Outflows -> Devices
f2 : Fin 2 -> String
f2 0 = "http://localhost:8080/unit2/epsilon"
f2 1 = "http://localhost:8080/unit2/add"
-- Proof that s2 is injective
[s2Inj] Injective S2 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FZ} {y = FS (FS FZ)} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
    injective {x = FS FZ} {y = FS (FS FZ)} pf impossible
    injective {x = FS (FS FZ)} {y = FZ} pf impossible
    injective {x = FS (FS FZ)} {y = FS FZ} pf impossible
    injective {x = FS (FS FZ)} {y = FS (FS FZ)} _ = Refl
-- Proof that t2 is injective
[t2Inj] Injective T2 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that sigma2 is surjective
sigma2Surj : Surjective Sigma2
sigma2Surj FZ = (FZ ** Refl)
-- Proof that tau2 is surjective
tau2Surj : Surjective Tau2
tau2Surj FZ = (FZ ** Refl)
-- Proof that r2 is surjective
r2Surj : Surjective R2
r2Surj FZ = (FZ ** Refl)
r2Surj (FS FZ) = (FS FZ ** Refl)

-- Invoking the factory to create the primitive computon 2 with the above components
Comp2 : Primitive
Comp2 = case mkPrimitive S2 T2 Sigma2 Tau2 c2 R2 f2 s2Inj t2Inj sigma2Surj tau2Surj r2Surj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the primitive computon 2: " $ err

------------------------------------------------------------------------------------------
-- SUCCESSOR PRIMITIVE
-- |U3|=1, |P3|=4, |I3|=2, |O3|=2, |Sigma3|=2
-- B3 = {http://localhost:8080/unit3/epsilon, http://localhost:8080/unit3/successor}
------------------------------------------------------------------------------------------

-- Inflows -> Ports
S3 : Fin 2 -> Fin 4
S3 0 = 0
S3 1 = 1
-- Outflows -> Ports
T3 : Fin 2 -> Fin 4
T3 0 = 2
T3 1 = 3
-- Outflows -> Units
Sigma3 : Fin 2 -> Fin 1
Sigma3 0 = 0
Sigma3 1 = 0
-- Inflows -> Units
Tau3 : Fin 2 -> Fin 1
Tau3 0 = 0
Tau3 1 = 0
-- Ports -> Types
c3 : Fin 4 -> Fin 2 
c3 0 = 0
c3 1 = 1
c3 2 = 0
c3 3 = 1
-- Inflows -> Outflows
R3 : Fin 2 -> Fin 2
R3 0 = 0
R3 1 = 1
-- Outflows -> Devices
f3 : Fin 2 -> String
f3 0 = "http://localhost:8080/unit3/epsilon"
f3 1 = "http://localhost:8080/unit3/successor"
-- Proof that s3 is injective
[s3Inj] Injective S3 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that t3 is injective
[t3Inj] Injective T3 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that sigma3 is surjective
sigma3Surj : Surjective Sigma3
sigma3Surj FZ = (FZ ** Refl)
-- Proof that tau3 is surjective
tau3Surj : Surjective Tau3
tau3Surj FZ = (FZ ** Refl)
-- Proof that r3 is surjective
r3Surj : Surjective R3
r3Surj FZ = (FZ ** Refl)
r3Surj (FS FZ) = (FS FZ ** Refl)

-- Invoking the factory to create the primitive computon 3 with the above components
Comp3 : Primitive
Comp3 = case mkPrimitive S3 T3 Sigma3 Tau3 c3 R3 f3 s3Inj t3Inj sigma3Surj tau3Surj r3Surj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the primitive computon 3: " $ err

------------------------------------------------------------------------------------------
-- PREDECESSOR PRIMITIVE
-- |U4|=1, |P4|=4, |I4|=2, |O4|=2, |Sigma4|=3
-- B4 = {http://localhost:8080/unit4/epsilon, http://localhost:8080/unit4/predecessor}
------------------------------------------------------------------------------------------

-- Inflows -> Ports
S4 : Fin 2 -> Fin 4
S4 0 = 0
S4 1 = 1
-- Outflows -> Ports
T4 : Fin 2 -> Fin 4
T4 0 = 2
T4 1 = 3
-- Outflows -> Units
Sigma4 : Fin 2 -> Fin 1
Sigma4 0 = 0
Sigma4 1 = 0
-- Inflows -> Units
Tau4 : Fin 2 -> Fin 1
Tau4 0 = 0
Tau4 1 = 0
-- Ports -> Types
c4 : Fin 4 -> Fin 3
c4 0 = 0
c4 1 = 1
c4 2 = 0
c4 3 = 2
-- Inflows -> Outflows
R4 : Fin 2 -> Fin 2
R4 0 = 0
R4 1 = 1
-- Outflows -> Devices
f4 : Fin 2 -> String
f4 0 = "http://localhost:8080/unit4/epsilon"
f4 1 = "http://localhost:8080/unit4/predecessor"
-- Proof that s4 is injective
[s4Inj] Injective S4 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that t4 is injective
[t4Inj] Injective T4 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that sigma4 is surjective
sigma4Surj : Surjective Sigma4
sigma4Surj FZ = (FZ ** Refl)
-- Proof that tau4 is surjective
tau4Surj : Surjective Tau4
tau4Surj FZ = (FZ ** Refl)
-- Proof that r4 is surjective
r4Surj : Surjective R4
r4Surj FZ = (FZ ** Refl)
r4Surj (FS FZ) = (FS FZ ** Refl)

-- Invoking the factory to create the primitive computon 4 with the above components
Comp4 : Primitive
Comp4 = case mkPrimitive S4 T4 Sigma4 Tau4 c4 R4 f4 s4Inj t4Inj sigma4Surj tau4Surj r4Surj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the primitive computon 4: " $ err

------------------------------------------------------------------------------------------
-- FACTORIAL PRIMITIVE
-- |U5|=1, |P5|=4, |I5|=2, |O5|=2, |Sigma5|=2
-- B5 = {http://localhost:8080/unit5/epsilon, http://localhost:8080/unit5/factorial}
------------------------------------------------------------------------------------------

-- Inflows -> Ports
S5 : Fin 2 -> Fin 4
S5 0 = 0
S5 1 = 1
-- Outflows -> Ports
T5 : Fin 2 -> Fin 4
T5 0 = 2
T5 1 = 3
-- Outflows -> Units
Sigma5 : Fin 2 -> Fin 1
Sigma5 0 = 0
Sigma5 1 = 0
-- Inflows -> Units
Tau5 : Fin 2 -> Fin 1
Tau5 0 = 0
Tau5 1 = 0
-- Ports -> Types
c5 : Fin 4 -> Fin 2 
c5 0 = 0
c5 1 = 1
c5 2 = 0
c5 3 = 1
-- Inflows -> Outflows
R5 : Fin 2 -> Fin 2
R5 0 = 0
R5 1 = 1
-- Outflows -> Devices
f5 : Fin 2 -> String
f5 0 = "http://localhost:8080/unit5/epsilon"
f5 1 = "http://localhost:8080/unit5/factorial"
-- Proof that s5 is injective
[s5Inj] Injective S5 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that t5 is injective
[t5Inj] Injective T5 where
    injective {x = FZ} {y = FZ} _ = Refl
    injective {x = FZ} {y = FS FZ} pf impossible
    injective {x = FS FZ} {y = FZ} pf impossible
    injective {x = FS FZ} {y = FS FZ} _ = Refl
-- Proof that sigma5 is surjective
sigma5Surj : Surjective Sigma5
sigma5Surj FZ = (FZ ** Refl)
-- Proof that tau5 is surjective
tau5Surj : Surjective Tau5
tau5Surj FZ = (FZ ** Refl)
-- Proof that r5 is surjective
r5Surj : Surjective R5
r5Surj FZ = (FZ ** Refl)
r5Surj (FS FZ) = (FS FZ ** Refl)

-- Invoking the factory to create the primitive computon 5 with the above components
Comp5 : Primitive
Comp5 = case mkPrimitive S5 T5 Sigma5 Tau5 c5 R5 f5 s5Inj t5Inj sigma5Surj tau5Surj r5Surj of
    Right computon => computon
    Left err => assert_total $ idris_crash "Error building the primitive computon 5: " $ err