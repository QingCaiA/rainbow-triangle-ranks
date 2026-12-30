import Lean
import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

def project (n : Name) := (`Rainbow).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Rainbow}] {} 0
  let mut deps : Array Import := #[]
  let mut ds : Std.HashMap Name ConstantInfo := {}
  let mut ax : CollectAxioms.State := {}
  let mut count := 0
  let mut slots := 0
  let mut ts := 0
  for m in source.header.moduleNames, data in source.header.moduleData do
    if project m then
      count := count + 1
      IO.println s!"MODULE {m} {data.constants.size}"
      for dep in data.imports do
        if !project dep.module && !deps.any (fun i => i.module == dep.module) then
          deps := deps.push dep
      for ci in data.constants do
        slots := slots + 1
        let n := ci.name
        IO.println s!"SLOT {m} {n}"
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsupported {n}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {n}"
        if let some prev := ds[n]? then
          match prev, ci with
          | .thmInfo x, .thmInfo y =>
            unless x.levelParams == y.levelParams && x.type == y.type && x.value == y.value && x.all == y.all do
              throw <| IO.userError s!"different duplicate {n}"
            IO.println s!"DUP {n}"
          | _, _ => throw <| IO.userError s!"unexpected duplicate {n}"
        else
          if let .thmInfo _ := ci then ts := ts + 1
          ds := ds.insert n ci
        ax := (((CollectAxioms.collect n).run source).run ax).2
  for a in ax.axioms do
    IO.println s!"AXIOM {a}"
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"rejected dependency {a}"
  for d in deps do IO.println s!"DIRECT {d.module}"
  let base ← importModules deps {} 0
  if base.header.moduleNames.any project then throw <| IO.userError "contaminated base"
  for m in base.header.moduleNames do
    IO.println s!"BASE {m}"
  for m in source.header.moduleNames do
    unless project m || base.header.moduleNames.contains m do throw <| IO.userError s!"unclassified {m}"
  for (n, _) in ds do
    if base.contains n || !ax.visited.contains n || !source.contains n then
      throw <| IO.userError s!"audit mismatch {n}"
  if count == 0 || ts == 0 then throw <| IO.userError "empty"
  let checked ← base.replay ds
  for (n, _) in ds do
    unless checked.contains n do throw <| IO.userError s!"missing {n}"
    IO.println s!"CHECKED {n}"
  IO.println s!"PASS modules={count} physical={slots} unique={ds.size} thms={ts} base={base.header.moduleNames.size}"
