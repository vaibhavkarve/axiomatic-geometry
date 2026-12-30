/- The `copy_to_model` command, which carries definitions built from axioms over to a model. -/
import ConsistencyCheck.Check

open Lean Meta Elab Command

namespace ConsistencyCheck

/-- Copy the definition or structure `n` of `ns`, and what it depends on, into `model`, using
`translate`. So a model can talk about things such as `Segment` without writing them out again. -/
partial def copy (ns model n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := counterpart ns model n
  if env.contains m then return
  let some info := env.find? n | throwError "unknown constant `{n}`"
  -- Copy the definitions that `e` uses first. Proofs do not need copies: `translate` unfolds them.
  let deps (e : Expr) : CommandElabM Unit := do
    for d in e.getUsedConstants do
      if ns.isPrefixOf d && d != n then
        if let some (.defnInfo _) := (← getEnv).find? d then copy ns model d
  let tr (e : Expr) : CommandElabM Expr := liftTermElabM do return (← translate ns model e).1
  match info with
  | .defnInfo d =>
    deps d.type; deps d.value
    liftCoreM <| addDecl <| .defnDecl
      { d with name := m, type := ← tr d.type, value := ← tr d.value, all := [] }
  -- Projections of fields that are statements.
  | .thmInfo d =>
    deps d.type; deps d.value
    liftCoreM <| addDecl <| .thmDecl
      { d with name := m, type := ← tr d.type, value := ← tr d.value, all := [] }
  | .inductInfo i =>
    let [ctor] := i.ctors | throwError "`{n}` is not a structure"
    let some (.ctorInfo c) := env.find? ctor | throwError "unknown constructor `{ctor}`"
    deps c.type
    -- The structure refers to itself in the type of its constructor. Set those references
    -- aside while translating, since the copy does not exist yet.
    let self := `_self
    let swap (a b : Name) (e : Expr) := e.replace fun
      | .const k us => if k == a then some (.const b us) else none
      | _ => none
    let ctorType := swap self m (← tr (swap n self c.type))
    liftCoreM <| addDecl <| .inductDecl i.levelParams i.numParams
      [{ name := m, type := i.type,
         ctors := [{ name := counterpart ns model ctor, type := ctorType }] }] false
    -- The projections are ordinary definitions.
    if let some s := getStructureInfo? env n then
      for f in s.fieldNames do copy ns model (n ++ f)
  | _ => throwError "cannot copy `{n}`"

/-- `copy_to_model Foo FooModel a b` copies `Foo.a` and `Foo.b` into `FooModel`. -/
elab "copy_to_model " nsStx:ident modelStx:ident names:ident+ : command => do
  for x in names do copy nsStx.getId modelStx.getId (nsStx.getId ++ x.getId)

end ConsistencyCheck
