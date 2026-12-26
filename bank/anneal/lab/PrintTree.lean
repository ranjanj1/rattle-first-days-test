-- Lab only, not part of any proof: print the symbolic steps Anneal's own library computes for the captured program.
import Lean
import Anneal.MirSymExec.V2
import Captured
open Lean Meta Elab Command Anneal.MirSymExec.V2

noncomputable def T := symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 400 (initSymFrameV2 0 Captured.body_0) []

def kw (env : Environment) (e : Expr) : Expr :=
  match Kernel.whnf env {} e with | .ok e' => e' | .error _ => e

partial def pr (env : Environment) (e : Expr) : String :=
  let e' := kw env e
  match e' with
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => s.quote
  | _ =>
    match e'.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.ctorInfo ci) =>
        let args := e'.getAppArgs.toList.drop ci.numParams
        if c == ``List.nil then "[]"
        else if c == ``List.cons then
          let rec items (e : Expr) (acc : List String) : List String :=
            let e := kw env e
            if e.isAppOfArity ``List.cons 3 then items e.appArg! (pr env e.appFn!.appArg! :: acc) else acc.reverse
          "[" ++ String.intercalate ", " (items e' []) ++ "]"
        else if c == ``BitVec.ofFin then "(BitVec.ofNat 128 " ++ pr env (kw env args.head!).getAppArgs[1]! ++ ")"
        else if args.isEmpty then "." ++ c.getString!
        else "(." ++ c.getString! ++ " " ++ String.intercalate " " (args.map (pr env)) ++ ")"
      | _ => "?" ++ toString c
    | _ => "?"

run_cmd do
  let env ← getEnv
  logInfo m!"{pr env (mkConst ``T)}"
