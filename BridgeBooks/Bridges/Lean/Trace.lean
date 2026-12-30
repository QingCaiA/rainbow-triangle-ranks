import Lean
import Lean.Util.FoldConsts
open Lean

/-- Export every direct project-to-project reference in types and proof terms. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Rainbow}] {} 0
  let mut ns : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Rainbow).isPrefixOf m then
      for ci in data.constants do
        ns := ns.insert ci.name
  for n in ns do
    let some ci := env.checked.get.find? n | throw <| IO.userError s!"unknown {n}"
    IO.println s!"NODE\t{n}"
    for a in ci.getUsedConstantsAsSet do
      if ns.contains a then IO.println s!"EDGE\t{n}\t{a}"
