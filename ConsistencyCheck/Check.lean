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
new expression and the constants that were replaced. -/
partial def translate (ns model : Name) (e : Expr) : MetaM (Expr × NameSet) := do
  let used ← IO.mkRef ({} : NameSet)
  let e' ← Core.transform e (pre := fun e => do
    match e with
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
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let m := counterpart ns model n
    let info ← getConstInfo n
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
    if let .inductInfo ind := info then
      let .inductInfo modelInd := modelInfo | throwError "`{m}` should be a structure"
      unless ind.ctors.map (counterpart ns model) == modelInd.ctors do
        throwError "`{m}` and `{n}` have different constructors"
      todo := todo ++ ind.ctors.toArray
    for a in ← collectAxioms m do
      unless standardAxioms.contains a do
        throwError "`{m}` uses the axiom `{a}`, so it is not a proof about a model"
  logInfo m!"`{model}` is a model of all {axioms.size} axioms in `{ns}`"

end ConsistencyCheck
