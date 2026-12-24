import Hmps.Main
import Hmps.Small.Main
import Lean

/-! The two counterexamples do not use each other's proofs. For every theorem listed at the end of
`Verify.lean` (99 vertices) and every `Hmps.Small` theorem listed in `VerifySmall.lean` (eight
questions), this walks all constants used by its type and proof, and fails if one of them is declared
in a module of the other example. Run from the project folder. -/

open Lean Elab Command

/-- The names with the given prefix in the `#print` lines of a file. -/
def listed (file : System.FilePath) (pre : Name) : IO (Array Name) := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  return (lines.filterMap fun l =>
    match l.trimAscii.toString.splitOn " " with
    | ["#print", _, n] => if pre.isPrefixOf n.toName then some n.toName else none
    | _ => none).toArray

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- All constants of `Hmps` modules on which `root` depends. Constants of other modules are not
expanded: no module outside `Hmps` imports one inside it. -/
def used (env : Environment) (root : Name) : CommandElabM (Array Name) := do
  let mut todo := #[root]
  let mut seen : NameSet := NameSet.empty.insert root
  let mut out := #[]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    unless (`Hmps).isPrefixOf (moduleOf env n) do continue
    out := out.push n
    let some info := env.find? n | throwError "unknown constant {n}"
    for m in info.getUsedConstantsAsSet do
      unless seen.contains m do
        seen := seen.insert m
        todo := todo.push m
  return out

/-- Check one list of theorems. `needed` guards against a walk that finds nothing. -/
def check (file : System.FilePath) (pre : Name) (banned : Name → Bool) (needed : Name) :
    CommandElabM Unit := do
  let env ← getEnv
  let roots ← listed file pre
  if roots.isEmpty then throwError "no theorem of {pre} listed in {file}"
  for root in roots do
    let consts ← used env root
    let mods := (consts.map (moduleOf env)).toList.eraseDups.toArray.qsort
      fun a b => a.toString < b.toString
    let bad := consts.filter fun n => banned (moduleOf env n)
    logInfo m!"{root} uses {mods.toList}"
    unless bad.isEmpty do
      throwError "{root} depends on {bad.toList.map fun n => (n, moduleOf env n)}"
    unless mods.contains needed do throwError "{root} does not reach {needed}"
  logInfo m!"{file}: {roots.size} theorems of {pre} independent of the other example"

run_cmd do
  check "VerifySmall.lean" `Hmps.Small
    ([`Hmps.Main, `Hmps.Readout, `Hmps.Model, `Hmps.ModelData, `Hmps.Colouring,
      `Hmps.Graph].contains ·) `Hmps.Small.Game
  check "Verify.lean" `Hmps.Published
    (fun m => m == `Hmps.Criterion || (`Hmps.Small).isPrefixOf m) `Hmps.Defs
