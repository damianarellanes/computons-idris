module Category.ComputonColimits

import Category.Finset
import Category.Computons
import Utils.FinsetOperations
import Utils.Proofs
import Data.Fin
import Data.List
import Data.Vect
import Data.Nat
import Decidable.Equality

-----------------------------------------
-- DIAGRAMS
-----------------------------------------

public export 
record Span where 
    constructor MkSpan
    apex : Computon
    base1 : Computon
    base2 : Computon
    leg1 : Morphism apex base1
    leg2 : Morphism apex base2

public export 
record CompCoproduct (uSize, pSize, iSize, oSize, nSize : Nat) where 
    constructor MkCompCoproduct
    coapex : Computon
    cobase1 : Computon
    cobase2 : Computon
    coleg1 : Morphism cobase1 coapex
    coleg2 : Morphism cobase2 coapex
    uPf : uSize = Computon.u coapex
    pPf : pSize = Computon.p coapex
    iPf : iSize = Computon.i coapex
    oPf : oSize = Computon.o coapex
    nPf : nSize = Computon.n coapex

public export 
record CompPushout where 
    constructor MkCompPushout
    coapex : Computon
    cobase1 : Computon
    cobase2 : Computon
    coleg1 : Morphism cobase1 coapex
    coleg2 : Morphism cobase2 coapex

-----------------------------------------
-- COPRODUCT
-----------------------------------------

public export
computonCoproduct : (comp1, comp2 : Computon) -> CompCoproduct ((Computon.u comp1) + (Computon.u comp2)) ((Computon.p comp1) + (Computon.p comp2)) ((Computon.i comp1) + (Computon.i comp2)) ((Computon.o comp1) + (Computon.o comp2)) (maximum (Computon.n comp1) (Computon.n comp2))
computonCoproduct computon1 computon2 = coproduct
    where      
        U1 = Computon.u computon1
        P1 = Computon.p computon1
        i1 = Computon.i computon1
        o1 = Computon.o computon1
        n1 = Computon.n computon1
        c1 = Computon.c computon1
        s1 = Computon.s computon1
        t1 = Computon.t computon1
        sigma1 = Computon.sigma computon1
        tau1 = Computon.tau computon1
        r1 = Computon.r computon1
        f1 = Computon.f computon1
        inLabels1 = Computon.inLabels computon1
        U2 = Computon.u computon2
        P2 = Computon.p computon2
        i2 = Computon.i computon2
        o2 = Computon.o computon2
        n2 = Computon.n computon2
        c2 = Computon.c computon2
        s2 = Computon.s computon2
        t2 = Computon.t computon2
        sigma2 = Computon.sigma computon2
        tau2 = Computon.tau computon2
        r2 = Computon.r computon2
        f2 = Computon.f computon2
        inLabels2 = Computon.inLabels computon2        
        funcBuilder : (dj1, dj2 : DisjUnion) -> (Fin (DisjUnion.left dj1) -> Fin (DisjUnion.left dj2)) -> (Fin (DisjUnion.right dj1) -> Fin (DisjUnion.right dj2)) -> (Fin ((DisjUnion.left dj1) + (DisjUnion.right dj1)) -> Fin ((DisjUnion.left dj2) + (DisjUnion.right dj2)))
        funcBuilder copr1 copr2 generator1 generator2 = (\coprEl => index coprEl mapping)
            where
                findEq : Fin ((DisjUnion.left copr1) + (DisjUnion.right copr1)) -> Fin ((DisjUnion.left copr2) + (DisjUnion.right copr2))
                findEq aEl = case List.find (\a1El => aEl == (DisjUnion.inj1 copr1) a1El) (allFins (DisjUnion.left copr1)) of       
                    Just a1El => ((DisjUnion.inj1 copr2) . generator1) a1El
                    Nothing => case List.find (\a2El => aEl == (DisjUnion.inj2 copr1) a2El) (allFins (DisjUnion.right copr1)) of
                        Just a2El => ((DisjUnion.inj2 copr2) . generator2) a2El
                        Nothing => ?coproductAlways
                mapping : Vect ((DisjUnion.left copr1) + (DisjUnion.right copr1)) (Fin ((DisjUnion.left copr2) + (DisjUnion.right copr2)))
                mapping = map (\coprEl => findEq coprEl) (Vect.allFins ((DisjUnion.left copr1) + (DisjUnion.right copr1)))
        uCopr = disjointUnionOf U1 U2
        pCopr = disjointUnionOf P1 P2
        iCopr = disjointUnionOf i1 i2
        oCopr = disjointUnionOf o1 o2
        nUnion = unionOf n1 n2
        sCopr = funcBuilder iCopr pCopr s1 s2
        tCopr = funcBuilder oCopr pCopr t1 t2
        sigmaCopr = funcBuilder oCopr uCopr sigma1 sigma2
        tauCopr = funcBuilder iCopr uCopr tau1 tau2
        cCopr = \pEl => index pEl cMapping
            where
                findEq pEl = case List.find (\p1El => pEl == (DisjUnion.inj1 pCopr) p1El) (allFins P1) of        
                    Just p1El => ((Union.inj1 nUnion) . c1) p1El
                    Nothing => case List.find (\p2El => pEl == (DisjUnion.inj2 pCopr) p2El) (allFins P2) of
                        Just p2El => ((Union.inj2 nUnion) . c2) p2El
                        Nothing => ?unionAlways
                cMapping = map (\pEl => findEq pEl) (Vect.allFins (P1 + P2))        
        rCopr = funcBuilder iCopr oCopr r1 r2
        fCopr = \oEl => index oEl fMapping
            where
                findEq oEl = case List.find (\o1El => oEl == (DisjUnion.inj1 oCopr) o1El) (allFins o1) of        
                    Just o1El => f1 o1El
                    Nothing => case List.find (\o2El => oEl == (DisjUnion.inj2 oCopr) o2El) (allFins o2) of
                        Just o2El => f2 o2El
                        Nothing => ?coproductAlways2
                fMapping = map (\oEl => findEq oEl) (Vect.allFins (o1 + o2))
        createList : {a1 ,a2 : Nat} -> (Fin a1 -> Fin a2) -> List (Fin a1, String) -> List (Fin a2, String)
        createList generator list = foldl (\acc, (a1El, id) => acc ++ [(generator a1El, id)]) [] list                
        coprEqs : Vect (U1 + U2) (List (Fin (P1 + P2), String))
        coprEqs = foldl (\acc,uEl =>
            case List.find (\u1El => uEl == (DisjUnion.inj1 uCopr) u1El) (allFins U1) of
                Just u1El => replaceAt uEl (createList (DisjUnion.inj1 pCopr) (index u1El inLabels1)) acc                
                Nothing => case List.find (\u2El => uEl == (DisjUnion.inj2 uCopr) u2El) (allFins U2) of
                    Just u2El => replaceAt uEl (createList (DisjUnion.inj2 pCopr) (index u2El inLabels2)) acc
                    Nothing => ?coproductAlways3
            ) (replicate (U1 + U2) []) (List.allFins (U1 + U2))
                
        CompCopr : Computon 
        CompCopr = MkComputon (U1 + U2) (P1 + P2) (i1 + i2) (o1 + o2) (maximum n1 n2) sCopr tCopr sigmaCopr tauCopr cCopr rCopr fCopr coprEqs (isLT0 (P1 + P2)) (isLT0 (maximum n1 n2)) --(ltPlusZero computon1.p computon2.p computon1.pNotEmpty) --(gtZeroPlus computon1.p computon1.pNotEmpty computon2.p)
        interfacePf1 = case decSubset (List.union (vecI computon1 CompCopr (DisjUnion.inj1 uCopr) (DisjUnion.inj1 pCopr)) (vecO computon1 CompCopr (DisjUnion.inj1 uCopr) (DisjUnion.inj1 pCopr))) (List.union (inports computon1) (outports computon1)) of
            Yes pf => pf
            No _ => ?impossibleByCoproductProof
        interfacePf2 = case decSubset (List.union (vecI computon2 CompCopr (DisjUnion.inj2 uCopr) (DisjUnion.inj2 pCopr)) (vecO computon2 CompCopr (DisjUnion.inj2 uCopr) (DisjUnion.inj2 pCopr))) (List.union (inports computon2) (outports computon2)) of
            Yes pf => pf
            No _ => ?impossibleByCoproductProof2
        beta1 : Morphism computon1 CompCopr
        beta1 = MkMorphism (DisjUnion.inj1 uCopr) (DisjUnion.inj1 pCopr) (DisjUnion.inj1 iCopr) (DisjUnion.inj1 oCopr) (Union.inj1 nUnion) (\f => f) (\str => Refl) interfacePf1
        beta2 : Morphism computon2 CompCopr
        beta2 = MkMorphism (DisjUnion.inj2 uCopr) (DisjUnion.inj2 pCopr) (DisjUnion.inj2 iCopr) (DisjUnion.inj2 oCopr) (Union.inj2 nUnion) (\f => f) (\str => Refl) interfacePf2
        coproduct = MkCompCoproduct {
            coapex = CompCopr,
            cobase1 = computon1,
            cobase2 = computon2,
            coleg1 = beta1,
            coleg2 = beta2,
            uPf = Refl,
            pPf = Refl,
            iPf = Refl,
            oPf = Refl,
            nPf = Refl
        }

-- Universal property of coproduct in the category of computons
public export
uniqueFromCoproduct : 
    (comp1, comp2, comp3 : Computon)
    -> (copr : CompCoproduct ((Computon.u comp1) + (Computon.u comp2)) ((Computon.p comp1) + (Computon.p comp2)) ((Computon.i comp1) + (Computon.i comp2)) ((Computon.o comp1) + (Computon.o comp2)) (maximum (Computon.n comp1) (Computon.n comp2)))
    -> Morphism comp1 comp3 -> Morphism comp2 comp3 -> LTE (maximum (Computon.n comp1) (Computon.n comp2)) (Computon.n comp3) -> Morphism (CompCoproduct.coapex copr) comp3
uniqueFromCoproduct computon1 computon2 computon3 coproduct morphism13 morphism23 inclPf = 
    MkMorphism (rewrite sym (CompCoproduct.uPf coproduct) in muUnique) (rewrite sym (CompCoproduct.pPf coproduct) in mpUnique) (rewrite sym (CompCoproduct.iPf coproduct) in miUnique) (rewrite sym (CompCoproduct.oPf coproduct) in moUnique) (rewrite sym (CompCoproduct.nPf coproduct) in mnUnique) (\f => f) (\f => Refl) interfacePf
    where   
        muUnique = uniqueFromDisj (Morphism.mu morphism13) (Morphism.mu morphism23)
        mpUnique = uniqueFromDisj (Morphism.mp morphism13) (Morphism.mp morphism23)
        miUnique = uniqueFromDisj (Morphism.mi morphism13) (Morphism.mi morphism23)
        moUnique = uniqueFromDisj (Morphism.mo morphism13) (Morphism.mo morphism23)
        mnUnique = uniqueFromUnion inclPf
        interfacePf = case decSubset (List.union (vecI (CompCoproduct.coapex coproduct) computon3 (rewrite sym (CompCoproduct.uPf coproduct) in muUnique) (rewrite sym (CompCoproduct.pPf coproduct) in mpUnique)) (vecO (CompCoproduct.coapex coproduct) computon3 (rewrite sym (CompCoproduct.uPf coproduct) in muUnique) (rewrite sym (CompCoproduct.pPf coproduct) in mpUnique))) (List.union (inports (CompCoproduct.coapex coproduct)) (outports (CompCoproduct.coapex coproduct))) of
            Yes pf => pf
            No _ => ?impossibleByCoproductProof3

-----------------------------------------
-- PUSHOUT
-----------------------------------------

public export
computePushout : Span -> CompPushout
computePushout span = cospan 
    where
        Computon1 = Span.base1 span
        Computon2 = Span.base2 span
        U1 = Computon.u Computon1
        P1 = Computon.p Computon1
        i1 = Computon.i Computon1
        o1 = Computon.o Computon1
        n1 = Computon.n Computon1
        c1 = Computon.c Computon1
        s1 = Computon.s Computon1
        t1 = Computon.t Computon1
        sigma1 = Computon.sigma Computon1
        tau1 = Computon.tau Computon1
        r1 = Computon.r Computon1
        f1 = Computon.f Computon1
        inLabels1 = Computon.inLabels Computon1
        U2 = Computon.u Computon2
        P2 = Computon.p Computon2
        i2 = Computon.i Computon2
        o2 = Computon.o Computon2
        n2 = Computon.n Computon2
        c2 = Computon.c Computon2
        s2 = Computon.s Computon2
        t2 = Computon.t Computon2
        sigma2 = Computon.sigma Computon2
        tau2 = Computon.tau Computon2
        r2 = Computon.r Computon2
        f2 = Computon.f Computon2
        inLabels2 = Computon.inLabels Computon2
        UPush = pushout (Morphism.mu (Span.leg1 span)) (Morphism.mu (Span.leg2 span))
        PPush = pushout (Morphism.mp (Span.leg1 span)) (Morphism.mp (Span.leg2 span))
        iPush = pushout (Morphism.mi (Span.leg1 span)) (Morphism.mi (Span.leg2 span))
        oPush = pushout (Morphism.mo (Span.leg1 span)) (Morphism.mo (Span.leg2 span))
        nPush = pushout (Morphism.mn (Span.leg1 span)) (Morphism.mn (Span.leg2 span))
        uBeta1 = Pushout.beta1 UPush
        pBeta1 = Pushout.beta1 PPush
        iBeta1 = Pushout.beta1 iPush
        oBeta1 = Pushout.beta1 oPush
        nBeta1 = Pushout.beta1 nPush
        uBeta2 = Pushout.beta2 UPush
        pBeta2 = Pushout.beta2 PPush
        iBeta2 = Pushout.beta2 iPush
        oBeta2 = Pushout.beta2 oPush
        nBeta2 = Pushout.beta2 nPush
        USize = Pushout.size UPush
        PSize = Pushout.size PPush
        iSize = Pushout.size iPush
        oSize = Pushout.size oPush
        nSize = Pushout.size nPush
        funcBuilder : (left1, right1, left2, right2 : Nat) 
            -> (push1 : Pushout left1 right1) -> (push2 : Pushout left2 right2) 
            -> (Fin left1 -> Fin left2) -> (Fin right1 -> Fin right2) -> (Fin (Pushout.size push1) -> Fin (Pushout.size push2))
        funcBuilder left1 right1 left2 right2 pushout1 pushout2 generator1 generator2 = (\pushEl => index pushEl mapping)
            where
                findEq : Fin (Pushout.size pushout1) -> Fin (Pushout.size pushout2)
                findEq aEl = case List.find (\left1El => aEl == (Pushout.beta1 pushout1) left1El) (allFins left1) of 
                    Just left1El => ((Pushout.beta1 pushout2) . generator1) left1El
                    Nothing => case List.find (\right1El => aEl == (Pushout.beta2 pushout1) right1El) (allFins right1) of
                        Just right1El => ((Pushout.beta2 pushout2) . generator2) right1El
                        Nothing => ?impossibleInPushouts
                mapping : Vect (Pushout.size pushout1) (Fin (Pushout.size pushout2))
                mapping = map (\pushEl => findEq pushEl) (Vect.allFins (Pushout.size pushout1)) 
        sPush = funcBuilder i1 i2 P1 P2 iPush PPush s1 s2
        tPush = funcBuilder o1 o2 P1 P2 oPush PPush t1 t2
        sigmaPush = funcBuilder o1 o2 U1 U2 oPush UPush sigma1 sigma2
        tauPush = funcBuilder i1 i2 U1 U2 iPush UPush tau1 tau2
        cPush = funcBuilder P1 P2 n1 n2 PPush nPush c1 c2
        rPush = funcBuilder i1 i2 o1 o2 iPush oPush r1 r2
        fPush = \oEl => index oEl fMapping
            where
                findEq oEl = case List.find (\o1El => oEl == oBeta1 o1El) (allFins o1) of
                    Just o1El => f1 o1El
                    Nothing => case List.find (\o2El => oEl == oBeta2 o2El) (allFins o2) of
                        Just o2El => f2 o2El
                        Nothing => ?byPushoutCommutativity
                fMapping = map (\oEl => findEq oEl) (Vect.allFins oSize)        
        createList : {px : Nat} -> (Fin px -> Fin PSize) -> List (Fin px, String) -> List (Fin PSize, String)
        createList pMorph list = foldl (\acc, (pxEl, id) => acc ++ [(pMorph pxEl, id)]) [] list                
        pushEqsFrom : {ux, px : Nat} -> (Fin ux -> Fin USize) -> (Fin px -> Fin PSize) -> Vect ux (List (Fin px, String)) -> Vect USize (List (Fin PSize, String))
        pushEqsFrom uMorph pMorph eqsx = foldl (\acc, uxEl => replaceAt (uMorph uxEl) (createList pMorph (index uxEl eqsx)) acc) (replicate USize []) (List.allFins ux)
        pushEqs : Vect USize (List (Fin PSize, String))
        pushEqs = zipWith (\listLeft,listRight => listLeft ++ listRight) (pushEqsFrom uBeta1 pBeta1 inLabels1) (pushEqsFrom uBeta2 pBeta2 inLabels2)        
        CompPush : Computon
        CompPush = MkComputon USize PSize iSize oSize nSize sPush tPush sigmaPush tauPush cPush rPush fPush pushEqs (isLT0 PSize) (isLT0 nSize) --(isGT0 (Pushout.size PPush))
        interfacePf1 = case decSubset (List.union (vecI Computon1 CompPush uBeta1 pBeta1) (vecO Computon1 CompPush uBeta1 pBeta1)) (List.union (inports Computon1) (outports Computon1)) of
            Yes pf => pf
            No _ => ?impossibleByPushoutProof
        interfacePf2 = case decSubset (List.union (vecI Computon2 CompPush uBeta2 pBeta2) (vecO Computon2 CompPush uBeta2 pBeta2)) (List.union (inports Computon2) (outports Computon2)) of
            Yes pf => pf
            No _ => ?impossibleByPushoutProof2
        beta1 : Morphism Computon1 CompPush
        beta1 = MkMorphism uBeta1 pBeta1 iBeta1 oBeta1 nBeta1 (\f => f) (\f => Refl) interfacePf1
        beta2 : Morphism Computon2 CompPush
        beta2 = MkMorphism uBeta2 pBeta2 iBeta2 oBeta2 nBeta2 (\f => f) (\f => Refl) interfacePf2
        cospan = MkCompPushout {
            coapex = CompPush,
            cobase1 = Computon1,
            cobase2 = Computon2,
            coleg1 = beta1,
            coleg2 = beta2
        }

---------------------------------------------------
-- SEQUENCING
---------------------------------------------------

public export
SEQ : (comp0 : Trivial) -> (comp1, comp2 : Computon)
    -> (alpha1 : Monomorphism (Trivial.obj comp0) comp1) 
    -> (alpha2 : Monomorphism (Trivial.obj comp0) comp2)
    -> Subset (image (Morphism.mp (Monomorphism.morphism alpha1))) (outports comp1)
    -> Subset (image (Morphism.mp (Monomorphism.morphism alpha2))) (inports comp2)
    -> Computon
SEQ apex leftOperand rightOperand leftM rightM outPf inPf = CompPushout.coapex (computePushout span)
    where
        span : Span
        span = MkSpan {
            apex = Trivial.obj apex, 
            base1 = leftOperand,
            base2 = rightOperand,
            leg1 = Monomorphism.morphism leftM,
            leg2 = Monomorphism.morphism rightM
        }

---------------------------------------------------
-- ASYNCHRONOUS PARALLELISING
---------------------------------------------------

public export
PAR : Computon -> Computon -> Computon
PAR comp1 comp2 = CompCoproduct.coapex (computonCoproduct comp1 comp2)

---------------------------------------------------
-- BRANCHING
---------------------------------------------------

public export
BRA_CLOSED : (comp0, comp1 : Trivial) -> (comp2, comp3 : Computon)    
    -> InMarker comp0 comp2 -> InMarker comp0 comp3 -> OutMarker comp1 comp2 -> OutMarker comp1 comp3
    -> So (isConnected comp2) -> So (isConnected comp3)
    -> Computon
BRA_CLOSED computon0 computon1 computon2 computon3 in2 in3 out2 out3 conn2Pf conn3Pf = CompPushout.coapex (computePushout bSpan) 
    where
        Copr = computonCoproduct (Trivial.obj computon0) (Trivial.obj computon1)
        maxn0n1_le_n2 = supremum (Computon.n (Trivial.obj computon0)) (Computon.n (Trivial.obj computon1)) (Computon.n computon2) (nPf in2) (nPf out2)
        CoprToComp2 = uniqueFromCoproduct (Trivial.obj computon0) (Trivial.obj computon1) computon2  Copr (Monomorphism.morphism (InMarker.mono in2)) (Monomorphism.morphism (OutMarker.mono out2)) maxn0n1_le_n2
        maxn0n1_le_n3 = supremum (Computon.n (Trivial.obj computon0)) (Computon.n (Trivial.obj computon1)) (Computon.n computon3) (nPf in3) (nPf out3)        
        CoprToComp3 = uniqueFromCoproduct (Trivial.obj computon0) (Trivial.obj computon1) computon3 Copr (Monomorphism.morphism (InMarker.mono in3)) (Monomorphism.morphism (OutMarker.mono out3)) maxn0n1_le_n3
        bSpan : Span 
        bSpan = MkSpan (CompCoproduct.coapex Copr) computon2 computon3 CoprToComp2 CoprToComp3

public export
BRA_OPEN : (comp0 : Trivial) -> (comp1, comp2 : Computon)    
    -> InMarker comp0 comp1 -> InMarker comp0 comp2
    -> Computon
BRA_OPEN computon0 computon1 computon2 in1 in2 = CompPushout.coapex (computePushout bSpan)
    where
        bSpan : Span 
        bSpan = MkSpan (Trivial.obj computon0) computon1 computon2 (Monomorphism.morphism (InMarker.mono in1)) (Monomorphism.morphism (InMarker.mono in2))

public export
BRA_J : (comp0 : Trivial) -> (comp1, comp2 : Computon)    
    -> OutMarker comp0 comp1 -> OutMarker comp0 comp2
    -> Computon
BRA_J computon0 computon1 computon2 in1 in2 = CompPushout.coapex (computePushout bSpan)
    where
        bSpan : Span 
        bSpan = MkSpan (Trivial.obj computon0) computon1 computon2 (Monomorphism.morphism (OutMarker.mono in1)) (Monomorphism.morphism (OutMarker.mono in2))