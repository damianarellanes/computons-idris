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
-- ASYNCHRONOUS PARALLELISING: Computon1 + Computon2
---------------------------------------------------

Async : Computon
Async = PAR (Primitive.obj Comp1) (Primitive.obj Comp2)

---------------------------------------------------
-- EXECUTING OUR ASYNC COMPUTON
-- It computes (x1*x2) and (x6+x7) at the same time
-- In this example: x1=6, x2=3, x6=4 and x7=2.5
-- So the result is: x4=x1*x2=18, x9=x6+x7=6.5
---------------------------------------------------

initialState : Vect 10 (Maybe (IO String))
initialState = [Just (pure "*"), Just (pure "6"), Just (pure "3"), -- inputs of comp1 (x0,x1,x2)
    Nothing, Nothing, -- outputs of comp1 (x3,x4)
    Just (pure "*"), Just (pure "4"), Just (pure "2.5"), -- inputs of comp2 (x5,x6,x7)
    Nothing, Nothing] -- outputs of comp2 (x8,x9)

execute : IO () 
execute = do
    finalState <- compute Async initialState
    case finalState of
        Just s => do
            traverse_ printElem s
        Nothing => printLn "Result: Nothing"