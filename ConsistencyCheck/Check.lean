/- The `#check_model` command, which checks that a namespace of axioms has a model. -/
import Lean

open Lean Meta Elab Command

namespace ConsistencyCheck

/-- The only axioms that a model may use: the standard ones of Lean and Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declaration in the namespace `model` that stands for `n`, a declaration in `ns`. -/
def counterpart (ns model n : Name) : Name := n.replacePrefix ns model

/-- Rewrite `e`, a statement about the axioms in `ns`, into the same statement about `model`.
A constant with a counterpart is replaced by it. A definition without one is unfolded. Returns the
new expression and the constants that were replaced.

A polymorphic axiom such as `C : {A : Type} → A → A → Prop` can be modelled once per type that it
is used at: `FooModel.C_Segment` then stands for `@Foo.C Foo.Segment`. -/
partial def translate (ns model : Name) (e : Expr) : MetaM (Expr × NameSet) := do
  let used ← IO.mkRef ({} : NameSet)
  let e' ← Core.transform e (pre := fun e => do
    match e with
    | .app .. =>
      let Expr.const n _ := e.getAppFn | return .continue
      let args := e.getAppArgs
      let some (Expr.const A _) := args[0]? | return .continue
      unless ns.isPrefixOf n && ns.isPrefixOf A do return .continue
      if (← getEnv).contains (counterpart ns model n) then return .continue
      let m := (counterpart ns model n).appendAfter s!"_{A.getString!}"
      unless (← getEnv).contains m do return .continue
      used.modify (·.insert n)
      used.modify (·.insert A)
      return .visit (mkAppN (.const m []) (args.extract 1 args.size))
    | .const n us =>
      unless ns.isPrefixOf n do return .continue
      let m := counterpart ns model n
      if (← getEnv).contains m then
        used.modify (·.insert n)
        return .done (.const m us)
      match ← getConstInfo n with
      | .defnInfo info =>
        if info.value.getUsedConstants.contains ``sorryAx then
          throwError "`{n}` is defined using `sorry`, so the model must define `{m}`"
        return .visit (info.value.instantiateLevelParams info.levelParams us)
      -- Proofs that Lean has split out of a definition or a statement.
      | .thmInfo info =>
        if info.value.getUsedConstants.contains ``sorryAx then
          throwError "`{n}` is proved using `sorry`, so the model must prove `{m}`"
        return .visit (info.value.instantiateLevelParams info.levelParams us)
      | _ => throwError "the model has no `{m}` to stand for `{n}`"
    | .proj s i b =>
      unless ns.isPrefixOf s do return .continue
      used.modify (·.insert s)
      return .visit (.proj (counterpart ns model s) i b)
    | _ => return .continue)
  return (e', ← used.get)

/-- `#check_model Foo FooModel` succeeds if every axiom `Foo.x` has a counterpart `FooModel.x`
that proves (or defines) the same thing about the model, without using any non-standard axiom.
The structures that the axioms mention must be copied into `FooModel` too, and are compared with
the originals. -/
elab "#check_model " nsStx:ident modelStx:ident : command => liftTermElabM do
  let ns := nsStx.getId
  let model := modelStx.getId
  let env ← getEnv
  let axioms := env.constants.fold (init := #[]) fun found n info =>
    if ns.isPrefixOf n && info matches .axiomInfo _ then found.push n else found
  if axioms.isEmpty then throwError "there are no axioms in `{ns}`"
  let mut todo := axioms.qsort Name.lt
  let mut seen : NameSet := {}
  -- Polymorphic axioms that are modelled per type, by `translate`.
  let mut perType : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let m := counterpart ns model n
    let info ← getConstInfo n
    if !(← getEnv).contains m then
      if let .forallE _ (.sort (.succ .zero)) _ _ := info.type then
        perType := perType.insert n
        continue
    let some modelInfo := (← getEnv).find? m
      | throwError "the model has no `{m}` to stand for `{n}`"
    let (expected, used) ← translate ns model info.type
    todo := todo ++ used.toArray
    unless info.levelParams.length == modelInfo.levelParams.length do
      throwError "`{m}` and `{n}` have different universe parameters"
    let actual := modelInfo.type.instantiateLevelParams modelInfo.levelParams
      (info.levelParams.map Level.param)
    unless ← isDefEq actual expected do
      throwError "`{m}` does not match `{n}`.\nIt has type{indentExpr actual}\n\
        but the axiom says{indentExpr expected}"
    -- A definition in the model that stands for a definition must say the same thing.
    if let .defnInfo d := info then
      unless d.value.getUsedConstants.contains ``sorryAx do
        let .defnInfo modelDef := modelInfo | throwError "`{m}` should be a definition"
        let (value, usedInValue) ← translate ns model d.value
        todo := todo ++ usedInValue.toArray
        unless ← isDefEq modelDef.value value do
          throwError "`{m}` is not the definition `{n}` carried over to the model"
    if let .inductInfo ind := info then
      let .inductInfo modelInd := modelInfo | throwError "`{m}` should be a structure"
      unless ind.ctors.map (counterpart ns model) == modelInd.ctors do
        throwError "`{m}` and `{n}` have different constructors"
      todo := todo ++ ind.ctors.toArray
    for a in ← collectAxioms m do
      unless standardAxioms.contains a do
        throwError "`{m}` uses the axiom `{a}`, so it is not a proof about a model"
  -- Each must have been used, and so checked, at some type.
  for n in perType do
    unless axioms.any (fun a => a != n && seen.contains a) do
      throwError "the model has nothing to stand for `{n}`"
  logInfo m!"`{model}` is a model of all {axioms.size} axioms in `{ns}`"

end ConsistencyCheck
