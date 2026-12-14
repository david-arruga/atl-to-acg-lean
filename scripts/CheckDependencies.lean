import Lean

/-!
# Transitive axiom dependencies of compiled declarations

For each root, follow the kernel types, bodies and inductive constructors.
Build the reverse graph once. A visit to an unfinished constructor must not
cache an empty dependency set for its inductive type (Lean issue #15226).
-/

open Lean

namespace DependencyAudit

def references (ci : ConstantInfo) : Array Name :=
  let typeRefs := ci.type.getUsedConstants
  match ci with
  | .inductInfo i => typeRefs ++ i.ctors.toArray
  | .thmInfo t => typeRefs ++ t.value.getUsedConstants
  | .defnInfo d => typeRefs ++ d.value.getUsedConstants
  | .opaqueInfo o => typeRefs ++ o.value.getUsedConstants
  | _ => typeRefs

abbrev Edges := Std.HashMap Name (Array Name)

/-- Build reverse edges after all reachable declarations have been visited. -/
def graph (env : Environment) (roots : Array Name) :
    Except String (Edges × Array Name) := do
  let mut edges : Edges := {}
  let mut axs := #[]
  let mut stack := roots
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if edges.contains x then continue
    let some ci := env.checked.get.find? x | throw s!"unresolved declaration: {x}"
    if let .axiomInfo _ := ci then axs := axs.push x
    let deps := references ci
    edges := edges.insert x deps
    stack := stack ++ deps
  let mut rev : Edges := {}
  for (x, deps) in edges do
    for y in deps do
      rev := rev.alter y fun prior => some ((prior.getD #[]).push x)
  return (rev, axs)

/-- Compute all users of one axiom, including paths through cycles. -/
def callers (rev : Edges) (ax : Name) : Std.HashSet Name := Id.run do
  let mut seen := ({} : Std.HashSet Name).insert ax
  let mut queue := #[ax]
  let mut i := 0
  while i < queue.size do
    let x := queue[i]!
    i := i + 1
    for y in rev.getD x #[] do
      if !seen.contains y then
        seen := seen.insert y
        queue := queue.push y
  return seen

end DependencyAudit

open DependencyAudit

/-- Arguments: a JSON array of declaration names, then the modules to import. -/
def main (args : List String) : IO Unit := do
  let file :: modules := args | throw (IO.userError "missing inventory")
  if modules.isEmpty then throw (IO.userError "missing modules")
  let .ok json := Json.parse (← IO.FS.readFile file) | throw (IO.userError "invalid JSON")
  let .ok names := fromJson? (α := Array String) json | throw (IO.userError "expected names")
  if names.isEmpty then throw (IO.userError "empty inventory")
  let imports := modules.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules imports {}
  let (rev, axs) ← IO.ofExcept (graph env (names.map String.toName))
  let reached := (axs.qsort Name.lt).map fun x => (x, callers rev x)
  let rows := names.toList.map fun name =>
    let used := reached.filter fun t => t.2.contains name.toName
    (name, toJson (used.map fun t => toString t.1))
  IO.println (Json.mkObj rows).compress
