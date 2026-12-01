import AFStability.TheoremOne
import Lean.Util.CollectAxioms
import Lean.Util.ForEachExpr

open Lean Elab Command

namespace ProofBodyAudit

def projectName (n : Name) : Bool := (`AFPart2).isPrefixOf n || (`AFStability).isPrefixOf n

def expected : Array Name := #[
  `AFStability.PartI.body_AF, `AFStability.PartI.convex_face_law,
  `AFStability.PartI.critical_volume_density_4_1, `AFStability.PartI.dimension_criterion,
  `AFStability.PartI.exists_area, `AFStability.PartI.expression_kernel,
  `AFStability.PartI.face_volume_laws, `AFStability.PartI.finite_surface_polytope,
  `AFStability.PartI.intrinsic_area_exists, `AFStability.PartI.intrinsic_area_finite_of_polytopes,
  `AFStability.PartI.locality, `AFStability.PartI.maximal_support, `AFStability.PartI.minkowski_intrinsic,
  `AFStability.PartI.monotone, `AFStability.PartI.polyhedral_area, `AFStability.PartI.polytopal_equality,
  `AFStability.PartI.saturated_projection, `AFStability.PartI.support_of_compatible, `AFStability.PartI.weak_area]

/-- Include the structure constants of primitive projection nodes as well as ordinary constants. -/
def exprDeps (e : Expr) : IO (Array Name) := do
  let a ← IO.mkRef ({} : NameSet)
  e.forEach fun
    | .const n _ | .proj n _ _ => a.modify (·.insert n)
    | _ => pure ()
  return (← a.get).toArray

structure Report where
  axioms : NameSet := {}
  external : NameSet := {}
  modules : NameSet := {}
  declarations : Nat := 0
  theoremBodies : Nat := 0
  definitionBodies : Nat := 0
  opaqueBodies : Nat := 0

def inspect (env : Environment) (root : Name) : IO Report := do
  let mut report : Report := {}
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let kernel := env.checked.get
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"No source module for {n}")
    let mod := env.header.moduleNames[idx.toNat]!
    if !(projectName mod) then
      if projectName n then throw (IO.userError s!"Project name in external module: {n} in {mod}")
      report := {report with external := report.external.insert n}
      continue
    let some ci := kernel.find? n | throw (IO.userError s!"No declaration for {n} from {mod}")
    report := {report with declarations := report.declarations+1, modules := report.modules.insert mod}
    todo := todo ++ (← exprDeps ci.type)
    match ci with
    | .thmInfo v =>
      report := {report with theoremBodies := report.theoremBodies+1}
      todo := todo ++ (← exprDeps v.value)
    | .defnInfo v =>
      report := {report with definitionBodies := report.definitionBodies+1}
      todo := todo ++ (← exprDeps v.value)
    | .opaqueInfo v =>
      report := {report with opaqueBodies := report.opaqueBodies+1}
      todo := todo ++ (← exprDeps v.value)
    | .axiomInfo _ => report := {report with axioms := report.axioms.insert n}
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v =>
      todo := todo ++ v.all.toArray
      for r in v.rules do
        todo := (todo.push r.ctor) ++ (← exprDeps r.rhs)
    | .quotInfo _ => pure ()
  return report

run_cmd do
  let root := `AFStability.theoremOne
  let env ← getEnv
  let r ← inspect env root
  let mut stockSet : NameSet := {}
  for n in r.external do
    for ax in ← Lean.collectAxioms n do
      stockSet := stockSet.insert ax
  let actual := r.axioms.toArray.qsort Name.lt
  let stock := stockSet.toArray.qsort Name.lt
  let expected := expected.qsort Name.lt
  liftIO <| IO.println s!"root={root}"
  liftIO <| IO.println s!"project_modules={r.modules.size} project_declarations={r.declarations} theorem_bodies={r.theoremBodies} definition_bodies={r.definitionBodies} opaque_bodies={r.opaqueBodies}"
  liftIO <| IO.println s!"external_boundary={r.external.size} stock_axioms={stock}"
  liftIO <| IO.println s!"project_axioms={actual.size}"
  for ax in actual do liftIO <| IO.println ax
  unless actual == expected do throwError "Actual project axioms differ from the 19-source whitelist: {actual}"
  unless stock == (#[`propext,`Classical.choice,`Quot.sound].qsort Name.lt) do throwError "Unexpected stock axiom: {stock}"
  liftIO <| IO.println "all_project_proof_bodies_available=true whitelist_exact=true"

end ProofBodyAudit
