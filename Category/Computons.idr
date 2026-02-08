module Category.Computons

import Data.Fin
import Data.List
import Data.Vect
import Data.Nat
import Decidable.Equality
import Utils.FinsetOperations
import Utils.Proofs
import Category.Finset

-----------------------------------------
-- COMPUTONS
-----------------------------------------

public export
record Computon where
    constructor MkComputon
    u : Nat
    p : Nat
    i : Nat
    o : Nat
    n : Nat
    s : Fin i -> Fin p
    t : Fin o -> Fin p
    sigma : Fin o -> Fin u
    tau : Fin i -> Fin u    
    c : Fin p -> Fin n
    r : Fin i -> Fin o
    f : Fin o -> String
    inLabels : Vect u (List (Fin p, String))
    pNotEmpty : So (integerLessThanNat 0 p)
    nNotEmpty : So (integerLessThanNat 0 n)

public export
record Trivial where
    constructor MkTrivial
    obj : Computon    
    {auto uEmpty : Computon.u obj = 0}
    {auto iEmpty : Computon.i obj = 0}
    {auto oEmpty : Computon.o obj = 0}

public export
record Primitive where
    constructor MkPrimitive
    obj : Computon
    sInjective : Injective (Computon.s obj)
    tInjective : Injective (Computon.t obj)
    sigmaSurjective : Surjective (Computon.sigma obj)
    tauSurjective : Surjective (Computon.tau obj)
    rSurjective : Surjective (Computon.r obj)
    onlyInterfacePorts : (Computon.i obj) + (Computon.o obj) = (Computon.p obj)
    {auto unity : Computon.u obj = 1}

-----------------------------------------
-- OPERATIONS ON COMPUTONS
-----------------------------------------

public export
inports : (comp : Computon) -> List (Fin comp.p)
inports computon = imageComplement computon.t

public export
outports : (comp : Computon) -> List (Fin comp.p)
outports computon = imageComplement computon.s

public export
bP : (comp : Computon) -> Fin comp.p -> List (Fin comp.u)
bP computon port = foldl (\acc, outflow => if computon.t outflow == port then (computon.sigma outflow) :: acc else acc) [] (List.allFins computon.o)

public export
Pb : (comp : Computon) -> Fin comp.p -> List (Fin comp.u)
Pb computon port = foldl (\acc, inflow => if computon.s inflow == port then (computon.tau inflow) :: acc else acc) [] (List.allFins computon.i)

public export
bU : (comp : Computon) -> Fin comp.u -> List (Fin comp.p)
bU computon unit = foldl (\acc, inflow => if computon.tau inflow == unit then (computon.s inflow) :: acc else acc) [] (List.allFins computon.i)

public export
Ub : (comp : Computon) -> Fin comp.u -> List (Fin comp.p)
Ub computon unit = foldl (\acc, outflow => if computon.sigma outflow == unit then (computon.t outflow) :: acc else acc) [] (List.allFins computon.o)

public export
vecI : (comp1, comp2 : Computon) -> (Fin comp1.u -> Fin comp2.u) -> (Fin comp1.p -> Fin comp2.p) -> List (Fin comp1.p)
vecI computon1 computon2 mu mp = [port | port <- (List.allFins computon1.p), 
    length ((bP computon2 (mp port)) \\ restrictedImage mu (bP computon1 port)) > 0]

public export
vecO : (comp1, comp2 : Computon) -> (Fin comp1.u -> Fin comp2.u) -> (Fin comp1.p -> Fin comp2.p) -> List (Fin comp1.p)
vecO computon1 computon2 mu mp = [port | port <- (List.allFins computon1.p), 
    length ((Pb computon2 (mp port)) \\ restrictedImage mu (Pb computon1 port)) > 0]

public export
existsOutportFor : (comp : Computon) -> Fin comp.p -> Bool
existsOutportFor computon source = exploreUnits [source] (Pb computon source)
    where
        explorePorts : List (Fin computon.p) -> List (Fin computon.p) -> Bool
        exploreUnits : List (Fin computon.p) -> List (Fin computon.u) -> Bool

        explorePorts visitedPorts [] = False
        explorePorts visitedPorts (port :: ports) = 
            if isNil (Pb computon port) 
            then True -- port is outport
            else 
                if elem port visitedPorts 
                then False -- port has been visited
                else if exploreUnits (visitedPorts ++ [port]) (Pb computon port) then True else explorePorts visitedPorts ports
        
        exploreUnits visitedPorts [] = False -- reached end of list 
        exploreUnits visitedPorts (unit :: units) = if explorePorts visitedPorts (Ub computon unit) then True else exploreUnits visitedPorts units

public export
isConnected : Computon -> Bool
isConnected computon = foldr (\port, acc => if existsOutportFor computon port then acc else False) True (union (inports computon) (image computon.s))

public export
Connected : Type
Connected = (comp : Computon ** So (isConnected comp))

-----------------------------------------
-- COMPUTON MORPHISMS
-----------------------------------------

public export
record Morphism (comp1, comp2 : Computon) where
    constructor MkMorphism
    mu : Fin comp1.u -> Fin comp2.u
    mp : Fin comp1.p -> Fin comp2.p
    mi : Fin comp1.i -> Fin comp2.i
    mo : Fin comp1.o -> Fin comp2.o
    mn : Fin comp1.n -> Fin comp2.n
    mf : String -> String
    mfIncl : (s : String) -> mf s = s
    interfacePf : Subset (List.union (vecI comp1 comp2 mu mp) (vecO comp1 comp2 mu mp)) (List.union (inports comp1) (outports comp1))

public export
record Monomorphism (comp1, comp2 : Computon) where
    constructor MkMonomorphism
    morphism : Morphism comp1 comp2
    muInj : Injective (Morphism.mu morphism)
    mpInj : Injective (Morphism.mp morphism)
    miInj : Injective (Morphism.mi morphism)
    moInj : Injective (Morphism.mo morphism)
    mnInj : Injective (Morphism.mn morphism)  
    -- Component mf is already injective by the definition of computon morphism

public export
record InMarker (comp1 : Trivial) (comp2 : Computon) where
    constructor MkInMarker
    mono : Monomorphism (Trivial.obj comp1) comp2
    inportsPf : image (Morphism.mp (Monomorphism.morphism mono)) = inports comp2
    nPf : LTE (Computon.n (Trivial.obj comp1)) (Computon.n comp2)

public export
record OutMarker (comp1 : Trivial) (comp2 : Computon) where
    constructor MkOutMarker
    mono : Monomorphism (Trivial.obj comp1) comp2
    outportsPf : image (Morphism.mp (Monomorphism.morphism mono)) = outports comp2
    nPf : LTE (Computon.n (Trivial.obj comp1)) (Computon.n comp2)

-----------------------------------------
-- FACTORIES
-----------------------------------------

public export
-- pPf ensures a non-empty set of ports
-- nPf ensures a non-empty set of types (0 is always contained by the definition of Fin types)
-- As u=i=o=0, the restriction of sigma (and tau) to their fiber is vacuously surjective
mkTrivial : (p, n : Nat)
    -> {auto pPf : So(integerLessThanNat 0 p)} -> {auto nPf : So(integerLessThanNat 0 n)} -> (Fin p -> Fin n) 
    -> Trivial
mkTrivial p1 n1 typingFunction = MkTrivial computon
    where
        computon : Computon
        computon = MkComputon {
            u = 0,
            p = p1,
            i = 0,
            o = 0, 
            n = n1,
            s = emptyInto (Fin p1),
            t = emptyInto (Fin p1),
            sigma = emptyInto (Fin 0), -- vacuously surjective because o=0
            tau = emptyInto (Fin 0), -- vacuously surjective because i=0
            c = typingFunction,
            r = emptyInto (Fin 0), -- vacuously surjective because o=0
            f = emptyInto String,
            inLabels = Nil,
            pNotEmpty = pPf,
            nNotEmpty = nPf
        }

public export 
-- i1 + o1 = p1 is equivalent to Im(s) \symmdiff Im(t) = P
-- pPf ensures a non-empty set of ports
-- nPf ensures a non-empty set of types (0 is always contained by the definition of Fin types)
mkPrimitive : {p1, i1, o1, n1 : Nat} 
    -> {auto onlyInterfacePorts : i1 + o1 = p1} -> {auto pPf : So(integerLessThanNat 0 p1)} -> {auto nPf : So(integerLessThanNat 0 n1)}
    -> (sourcePort : Fin i1 -> Fin p1) -> (targetPort : Fin o1 -> Fin p1) -> (sourceUnit : Fin o1 -> Fin 1) -> (targetUnit : Fin i1 -> Fin 1) -> (Fin p1 -> Fin n1)
    -> (rFunc : Fin i1 -> Fin o1) -> (Fin o1 -> String) 
    -> Injective sourcePort -> Injective targetPort
    -> Surjective sourceUnit -> Surjective targetUnit -> Surjective rFunc
    -> Either String Primitive
mkPrimitive s t sigma tau c r f sInj tInj sigmaSurj tauSurj rSurj = 
    if errs == "" then Right (MkPrimitive computon sInj tInj sigmaSurj tauSurj rSurj onlyInterfacePorts) else Left errs
        where
            sigma0Surj = if isSurjectiveOn sigma (fiber (c . t) 0) (codomain sigma) then "" else "the unique unit must have control outflows |"
            tau0Surj = if isSurjectiveOn tau (fiber (c . s) 0) (codomain tau) then "" else "the unique unit must have control inflows"            
            inLabels : Vect 1 (List (Fin p1, String))
            inLabels = [foldl (\acc, inport => (inport, show (finToNat inport)) :: acc) [] (imageComplement t)]
            computon : Computon
            computon = MkComputon 1 p1 i1 o1 n1 s t sigma tau c r f inLabels pPf nPf -- ensures there is a single computation unit            
            errs = sigma0Surj ++ tau0Surj 

public export
mkComputonMorphism : (comp1, comp2 : Computon) -> (Fin comp1.u -> Fin comp2.u) -> (Fin comp1.p -> Fin comp2.p) -> (Fin comp1.i -> Fin comp2.i) -> (Fin comp1.o -> Fin comp2.o) -> (Fin comp1.n -> Fin comp2.n)     
    -> Maybe (Morphism comp1 comp2)
mkComputonMorphism computon1 computon2 mu mp mi mo mn = case interfacePf of
        No _ => Nothing 
        Yes pf => if isInclusion n1LTEn2Pf mn then Just (MkMorphism mu mp mi mo mn (\f => f) (\f => Refl) pf) else Nothing
            where                
                interfacePf = decSubset (List.union (vecI computon1 computon2 mu mp) (vecO computon1 computon2 mu mp)) (List.union (inports computon1) (outports computon1))                
                n1LTEn2Pf = case maybeLTE computon1.n computon2.n of
                    Just pf => pf
                    Nothing => ?errorLTE

public export    
mkComputonMonomorphism : (comp1, comp2 : Computon) -> (uMap : (Fin (Computon.u comp1) -> Fin (Computon.u comp2))) -> (pMap : (Fin (Computon.p comp1) -> Fin (Computon.p comp2))) -> (iMap : (Fin (Computon.i comp1) -> Fin (Computon.i comp2))) -> (oMap : (Fin (Computon.o comp1) -> Fin (Computon.o comp2))) -> (nMap : (Fin (Computon.n comp1) -> Fin (Computon.n comp2)))
    -> Injective uMap -> Injective pMap -> Injective iMap -> Injective oMap -> Injective nMap
    -> Maybe (Monomorphism comp1 comp2)
mkComputonMonomorphism computon1 computon2 mu mp mi mo mn muInj mpInj miInj moInj mnInj = 
    if isInclusion n1LTEn2Pf mn then Just (MkMonomorphism (MkMorphism mu mp mi mo mn (\f => f) (\f => Refl) interfacePf) muInj mpInj miInj moInj mnInj) else Nothing
        where
            interfacePf = case decSubset (List.union (vecI computon1 computon2 mu mp) (vecO computon1 computon2 mu mp)) (List.union (inports computon1) (outports computon1)) of
                Yes pf => pf
                No _ => ?error
            n1LTEn2Pf = case maybeLTE computon1.n computon2.n of
                Just pf => pf
                Nothing => ?errorLTE2 

public export
mkInMarker : (comp1 : Trivial) -> (comp2 : Computon) 
    -> (pMap : (Fin (Computon.p (Trivial.obj comp1)) -> Fin (Computon.p comp2))) 
    -> (nMap : (Fin (Computon.n (Trivial.obj comp1)) -> Fin (Computon.n comp2)))
    -> Injective pMap -> Injective nMap
    -> image pMap = inports comp2
    -> Maybe (InMarker comp1 comp2)
mkInMarker computon1 computon2 mp mn mpInj mnInj inportsPf = case maybeLTE (Computon.n (Trivial.obj computon1)) (Computon.n computon2) of
    Just nPf => if isInclusion n1LTEn2Pf mn then Just (MkInMarker {
        mono = MkMonomorphism {
            morphism = MkMorphism mu mp (emptyFrom (Trivial.iEmpty computon1)) (emptyFrom (Trivial.oEmpty computon1)) mn (\f => f) (\f => Refl) interfacePf, 
            muInj = muInj,
            mpInj = mpInj,
            miInj = miInj, 
            moInj = moInj,
            mnInj = mnInj
        },
        nPf = nPf,
        inportsPf
    }) else Nothing
    Nothing => Nothing
        where 
            mu = emptyFrom (Trivial.uEmpty computon1)
            muInj = emptyFromInjective {a = Computon.u (Trivial.obj computon1), b = Computon.u computon2} (Trivial.uEmpty computon1)
            miInj = emptyFromInjective {a = Computon.i (Trivial.obj computon1), b = Computon.i computon2} (Trivial.iEmpty computon1)
            moInj = emptyFromInjective {a = Computon.o (Trivial.obj computon1), b = Computon.o computon2} (Trivial.oEmpty computon1)
            interfacePf = case decSubset (List.union (vecI (Trivial.obj computon1) computon2 mu mp) (vecO (Trivial.obj computon1) computon2 mu mp)) (List.union (inports (Trivial.obj computon1)) (outports (Trivial.obj computon1))) of
                Yes pf => pf
                No _ => ?error2
            n1LTEn2Pf = case maybeLTE (Computon.n (Trivial.obj computon1)) computon2.n of
                    Just pf => pf
                    Nothing => ?errorLTE3

public export
mkOutMarker : (comp1 : Trivial) -> (comp2 : Computon) 
    -> (pMap : (Fin (Computon.p (Trivial.obj comp1)) -> Fin (Computon.p comp2))) 
    -> (nMap : (Fin (Computon.n (Trivial.obj comp1)) -> Fin (Computon.n comp2)))
    -> Injective pMap -> Injective nMap
    -> image pMap = outports comp2
    -> Maybe (OutMarker comp1 comp2)
mkOutMarker computon1 computon2 mp mn mpInj mnInj outportsPf = case maybeLTE (Computon.n (Trivial.obj computon1)) (Computon.n computon2) of
    Just nPf => if isInclusion n1LTEn2Pf mn then Just (MkOutMarker {
        mono = MkMonomorphism {
            morphism = MkMorphism mu mp (emptyFrom (Trivial.iEmpty computon1)) (emptyFrom (Trivial.oEmpty computon1)) mn (\f => f) (\f => Refl) interfacePf, 
            muInj = muInj,
            mpInj = mpInj,
            miInj = miInj, 
            moInj = moInj,
            mnInj = mnInj
        },
        nPf = nPf,
        outportsPf = outportsPf
    }) else Nothing
    Nothing => Nothing
        where 
            mu = emptyFrom (Trivial.uEmpty computon1)
            muInj = emptyFromInjective {a = Computon.u (Trivial.obj computon1), b = Computon.u computon2} (Trivial.uEmpty computon1)
            miInj = emptyFromInjective {a = Computon.i (Trivial.obj computon1), b = Computon.i computon2} (Trivial.iEmpty computon1)
            moInj = emptyFromInjective {a = Computon.o (Trivial.obj computon1), b = Computon.o computon2} (Trivial.oEmpty computon1)
            interfacePf = case decSubset (List.union (vecI (Trivial.obj computon1) computon2 mu mp) (vecO (Trivial.obj computon1) computon2 mu mp)) (List.union (inports (Trivial.obj computon1)) (outports (Trivial.obj computon1))) of
                Yes pf => pf
                No _ => ?error3
            n1LTEn2Pf = case maybeLTE (Computon.n (Trivial.obj computon1)) computon2.n of
                    Just pf => pf
                    Nothing => ?errorLTE4