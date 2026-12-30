import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
set_option maxHeartbeats 6000000
#eval IO.println "MAIN BEGIN"
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Crown.Eight.tri
#print Rainbow.Crown.Eight.e0
#print Rainbow.Crown.Eight.e1
#print Rainbow.Crown.Eight.e2
#print Rainbow.Crown.Eight.e3
#print Rainbow.Crown.Eight.graph
#print Rainbow.Book.Node
#print Rainbow.Book.l
#print Rainbow.Book.r
#print Rainbow.Book.leaf
#print Rainbow.Book.arc
#print Rainbow.Book.adj
#print Rainbow.Damage.many
#print Rainbow.Overlay.union
#print Rainbow.Bridge.sumGraph
#print Rainbow.Link.Unique
#print Rainbow.Link.Avoid
#print Rainbow.Link.Protected
#print Rainbow.Overlay.Fresh
#print Rainbow.Overlay.Stock
#print Rainbow.Overlay.Failure
#print Rainbow.RootCycle
#print Rainbow.RootSupply
#print Rainbow.abundant
#print Rainbow.FinishAt
#print Rainbow.Crown.good
#print Rainbow.ChainRate.Sizes
#print Rainbow.Dual.Seed
#print Rainbow.Dual.Chart
#print Rainbow.Dual.outsideCost
#print Rainbow.Dual.bill
#print Rainbow.Dual.window
#print Rainbow.Dual.Together
#print Rainbow.Dual.target
#print Rainbow.Dual.scaleD
#print Rainbow.Dual.Vertex
#print Rainbow.Dual.code
#print Rainbow.Dual.edges21
#print Rainbow.Dual.G21
#check Rainbow.Dual.inside
#check Rainbow.Dual.column
#check Rainbow.Dual.root_bound
#check Rainbow.Dual.root_rows
#check Rainbow.Dual.draw
#check Rainbow.Dual.stock_at
#check Rainbow.Dual.robust_interval
#check Rainbow.Dual.repeated_stock
#check Rainbow.Dual.repeated_top
#check Rainbow.Dual.plain
#check Rainbow.Dual.literal_eight
#check Rainbow.Dual.literal_book
#check Rainbow.Dual.literal_union
#check Rainbow.Dual.exact_order
#check Rainbow.Dual.outside
#check Rainbow.Dual.force_seed
#check Rainbow.Dual.rate_cube
#check Rainbow.Dual.le_cube
#check Rainbow.Dual.half
#check Rainbow.Dual.one_book
#check Rainbow.Dual.room
#check Rainbow.Dual.use_half
#check Rainbow.Dual.rim
#check Rainbow.Dual.together_of_joint
#check Rainbow.Dual.Together.bad
#check Rainbow.Dual.lower
#check Rainbow.Dual.upper
#check Rainbow.Dual.law
#check Rainbow.Dual.bijective
#check Rainbow.Dual.count_edges
#check Rainbow.Dual.adjacency
#check Rainbow.Dual.copies_iff
#check Rainbow.Dual.all_colours
#check Rainbow.Dual.tails_iff
#check Rainbow.Dual.numbered
#eval IO.println "MAIN END"
#print axioms Rainbow.Dual.inside
#print axioms Rainbow.Dual.column
#print axioms Rainbow.Dual.root_bound
#print axioms Rainbow.Dual.root_rows
#print axioms Rainbow.Dual.draw
#print axioms Rainbow.Dual.stock_at
#print axioms Rainbow.Dual.robust_interval
#print axioms Rainbow.Dual.repeated_stock
#print axioms Rainbow.Dual.repeated_top
#print axioms Rainbow.Dual.plain
#print axioms Rainbow.Dual.literal_eight
#print axioms Rainbow.Dual.literal_book
#print axioms Rainbow.Dual.literal_union
#print axioms Rainbow.Dual.exact_order
#print axioms Rainbow.Dual.outside
#print axioms Rainbow.Dual.force_seed
#print axioms Rainbow.Dual.rate_cube
#print axioms Rainbow.Dual.le_cube
#print axioms Rainbow.Dual.half
#print axioms Rainbow.Dual.one_book
#print axioms Rainbow.Dual.room
#print axioms Rainbow.Dual.use_half
#print axioms Rainbow.Dual.rim
#print axioms Rainbow.Dual.together_of_joint
#print axioms Rainbow.Dual.Together.bad
#print axioms Rainbow.Dual.lower
#print axioms Rainbow.Dual.upper
#print axioms Rainbow.Dual.law
#print axioms Rainbow.Dual.bijective
#print axioms Rainbow.Dual.count_edges
#print axioms Rainbow.Dual.adjacency
#print axioms Rainbow.Dual.copies_iff
#print axioms Rainbow.Dual.all_colours
#print axioms Rainbow.Dual.tails_iff
#print axioms Rainbow.Dual.numbered
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for ci in info.constants do
        let deps ← collectAxioms ci.name
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unapproved axiom {ax} at {ci.name}"
        IO.println s!"PROJECT_AX {moduleName} {ci.name} {deps.toList}"
        if let .thmInfo _ := ci then
          IO.println s!"PROJECT_THM {moduleName} {ci.name}"
          if (`_private).isPrefixOf ci.name then
            let axs ← collectAxioms ci.name
            IO.println s!"PRIVATE_THM {moduleName} {ci.name} {axs.toList}"
      for id in info.constNames do
        IO.println s!"PROJECT_DECL {moduleName} {id}"
        decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
