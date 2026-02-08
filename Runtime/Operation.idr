module Runtime.Operation

import Category.Computons
import Utils.FinsetOperations
import Runtime.Tools
import Data.Fin
import Data.List
import Data.Vect
import Data.SortedMap

-------------------------------------------------------
-- Operational Semantics
-------------------------------------------------------

public export
record FlatComputon (comp : Computon) where
    constructor MkFlatComputon
    computonOutports : List (Fin (Computon.p comp))
    isControlPort : Vect (Computon.p comp) Bool
    inports : Vect (Computon.u comp) (List (Fin (Computon.p comp))) -- units to their corresponding inports
    outports : Vect (Computon.u comp) (List (Fin (Computon.p comp))) -- units to their corresponding outports
    behaviours : Vect (Computon.p comp) (SortedMap (Fin (Computon.u comp)) String) -- outports to the unit-indexed functions they can read from (inports always have [])
    enabledUnits : Vect (Computon.u comp) Bool

enabledUnitsIn : {comp : Computon} -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> Vect (Computon.u comp) Bool
enabledUnitsIn computon state = foldl (\acc, unit => replaceAt unit (enabled unit state) acc) (enabledUnits computon) (List.allFins (Computon.u comp))
    where
        enabled : Fin (Computon.u comp) -> Vect (Computon.p comp) (Maybe (IO String)) -> Bool
        enabled unit state = case List.find (\inport => isNothing (index inport state)) (index unit (inports computon)) of
            Just unavailableInport => False
            Nothing => True

export
isInitial : {comp : Computon} -> Vect (Computon.p comp) (Maybe (IO String)) -> Bool
isInitial state =     
    case find (\port => isNothing (index port state)) (inports comp) of
        Just port => False
        Nothing => case find (\port => not (isNothing (index port state))) (image (Computon.t comp)) of
            Just port => False
            Nothing => True

export
isFinal : {comp : Computon} -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> Bool
isFinal computon state = 
    case find (== True) (enabledUnitsIn computon state) of 
        Just enabledUnit => False
        Nothing => True
      
public export 
unitsPartition : {comp : Computon} -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> List (List (Fin (Computon.u comp)))        
unitsPartition computon state = partition 
    where
        compatible : Fin (Computon.u comp) -> Fin (Computon.u comp) -> Bool
        compatible unit1 unit2 = (index unit1 (inports computon) == index unit2 (inports computon)) 
        fitsBranching : Fin (Computon.u comp) -> List (Fin (Computon.u comp)) -> Bool
        fitsBranching unit units = all (compatible unit) units
        partition : List (List (Fin (Computon.u comp)))
        partition = partitionMany fitsBranching (findIndices (\index => index) (enabledUnitsIn computon state)) 

export
unitsReadyIn : {comp : Computon} -> RNG -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> (List (Fin (Computon.u comp)), RNG)
unitsReadyIn seed computon state = (fst choice, snd choice)
    where
        choice = choiceAxiom (unitsPartition computon state) seed

export 
triggerFor : String -> IO (String) -> IO (String)
triggerFor endpoint inputs = do
  ins <- pure inputs
  jsonResponse <- postJson endpoint ins
  case getJsonField jsonResponse of
    Just field => pure field
    Nothing => pure ""

export
evaluate : {comp : Computon} -> FlatComputon comp -> Fin (Computon.p comp) -> Fin (Computon.u comp) -> Vect (Computon.p comp) (Maybe (IO String)) -> Maybe (IO String)
evaluate computon port unit currentState = nextPortState 
    where
        idOf : Fin (Computon.p comp) -> String 
        idOf inport = case List.find (\(port, id) => port == inport) (Vect.index unit (Computon.inLabels comp)) of 
            Just (port, id) => "p" ++ id
            Nothing => "?error"
        stateOf : Fin (Computon.p comp) -> IO String
        stateOf inport = do 
            state <- case index inport currentState of
                Just inportState => inportState
                Nothing => ?impossiblecasestr
            pure state
        buildField : Fin (Computon.p comp) -> IO String
        buildField inport = do
            value <- stateOf inport
            let inportId = idOf inport
            let jsonField = "\"" ++ inportId ++ "\":\"" ++ value ++ "\","
            pure jsonField
        payload : List (Fin (Computon.p comp)) -> IO String -> IO String
        payload [] currentJson = do
            currentPayload <- currentJson
            let finalJson = (dropLast currentPayload)             
            pure finalJson
        payload (x :: xs) currentJson = do
            currentPayload <- currentJson
            jsonField <- buildField x
            let tmpJson = currentPayload ++ jsonField           
            payload xs (pure tmpJson)
        nextPortState = case lookup unit (index port (behaviours computon)) of
            Just behaviour => Just (triggerFor behaviour (payload (Vect.index unit (inports computon)) (pure "")))
            Nothing => Nothing
export
nextState : {comp : Computon} -> RNG -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> Vect (Computon.p comp) (Maybe (IO String))
nextState seed computon currentState = foldl (\acc, unit => updateInportsFor unit (updateOutportsFor unit currentState)) currentState (fst readyUnits)
    where
        readyUnits = unitsReadyIn seed computon currentState
        updateOutportsFor : Fin (Computon.u comp) -> Vect (Computon.p comp) (Maybe (IO String)) -> Vect (Computon.p comp) (Maybe (IO String))
        updateOutportsFor unit state = foldl (\acc, outport => if index outport (isControlPort computon) then replaceAt outport (Just (pure "*")) acc else replaceAt outport (evaluate computon outport unit currentState) acc) state (Vect.index unit (outports computon))
        updateInportsFor : Fin (Computon.u comp) -> Vect (Computon.p comp) (Maybe (IO String)) -> Vect (Computon.p comp) (Maybe (IO String))
        updateInportsFor unit state = foldl (\acc, inport => replaceAt inport Nothing acc) state (Vect.index unit (inports computon))
        
export
step : {comp : Computon} -> RNG -> FlatComputon comp -> Vect (Computon.p comp) (Maybe (IO String)) -> Vect (Computon.p comp) (Maybe (IO String))
step seed computon currentState = if not (isFinal computon currentState) then step seed computon (nextState seed computon currentState) else currentState

export
flatten : (comp : Computon) -> {auto controlTypeExists : So (integerLessThanNat 0 (Computon.n comp))} ->  FlatComputon comp
flatten computon = MkFlatComputon (outports computon) isControlRel inRel outRel behRel (replicate (Computon.u computon) False)
    where
        isControlRel = foldl (\acc, port => if (Computon.c computon) port == 0 then replaceAt port True acc else acc) (Vect.replicate (Computon.p computon) False) (List.allFins (Computon.p computon))
        inRel = foldl (\acc, unit => replaceAt unit (bU computon unit) acc) (replicate (Computon.u computon) []) (List.allFins (Computon.u computon))
        outRel = foldl (\acc, unit => replaceAt unit (Ub computon unit) acc) (replicate (Computon.u computon) []) (List.allFins (Computon.u computon))        
        behRel : Vect (Computon.p computon) (SortedMap (Fin (Computon.u computon)) String)
        behRel = foldl (\acc, outflow => replaceAt ((Computon.t computon) outflow) (insert ((Computon.sigma computon) outflow) ((Computon.f computon) outflow) (index ((Computon.t computon) outflow) acc)) acc) (replicate (Computon.p computon) empty) (List.allFins (Computon.o computon))

export                  
compute : (comp : Computon) -> {auto controlTypeExists : So (integerLessThanNat 0 (Computon.n comp))} -> Vect (Computon.p comp) (Maybe (IO String)) -> IO (Maybe (Vect (Computon.p comp) (Maybe (IO String))))
compute computon initialState = do
    seed <- getTimestamp
    if isInitial {comp = computon} initialState then pure (Just (step (MkRNG seed) (flatten computon) initialState)) else pure Nothing