import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#eval IO.println "MAIN BEGIN"
#print Rainbow.Matches
#print Rainbow.Link.Join
#print Rainbow.Link.Unique
#print Rainbow.Damage.many
#print Rainbow.Damage.family
#print Rainbow.Damage.Window
#print Rainbow.Link.Protected
#print Rainbow.Damage.Budget
#print Rainbow.Damage.thresholdB
#print Rainbow.Damage.scaleB
#print Rainbow.Damage.TriLaw
#print Rainbow.Damage.TwoLaw
#print Rainbow.Damage.FromGrid
#print Rainbow.Routes.Middle
#print Rainbow.Damage.Cyclic
#print Rainbow.Book.adj
#print Rainbow.Book.arc
#print Rainbow.Damage.joint
#print Rainbow.cubeScale
#check Rainbow.Damage.packB
#check Rainbow.Damage.gridMiddle
#check Rainbow.Book.spineRoutes
#check Rainbow.Book.bookTop
#check Rainbow.Book.bookCycle
#check Rainbow.Book.bookLaw
#check Rainbow.Damage.floorB
#check Rainbow.Damage.matchB
#check Rainbow.Damage.tri
#check Rainbow.Damage.familyB
#check Rainbow.Damage.held
#check Rainbow.Book.pagesB
#check Rainbow.Book.drawB
#check Rainbow.Book.bookGrid
#check Rainbow.Damage.budgetSide
#check Rainbow.Damage.smallBooks
#check Rainbow.Damage.floorPower
#check Rainbow.Damage.constrained
#check Rainbow.Damage.breaks
#check Rainbow.Damage.bridgeCounter
#check Rainbow.Damage.survivors
#check Rainbow.Damage.denseB
#check Rainbow.Damage.blend
#check Rainbow.Damage.takeFirst
#check Rainbow.Damage.cutB
#eval IO.println "MAIN END"
#check Rainbow.Routes.exact_host
#print axioms Rainbow.Routes.exact_host
#check Rainbow.Routes.rename
#print axioms Rainbow.Routes.rename
#check Rainbow.Routes.base_host
#print axioms Rainbow.Routes.base_host
#check Rainbow.Routes.grow
#print axioms Rainbow.Routes.grow
#check Rainbow.Routes.every_order
#print axioms Rainbow.Routes.every_order
#check Rainbow.Routes.parameters
#print axioms Rainbow.Routes.parameters
#check Rainbow.Routes.universal_fence
#print axioms Rainbow.Routes.universal_fence
#check Rainbow.Routes.allowance_count
#print axioms Rainbow.Routes.allowance_count
#check Rainbow.Routes.credit_step
#print axioms Rainbow.Routes.credit_step
#check Rainbow.Routes.band
#print axioms Rainbow.Routes.band
#check Rainbow.Routes.trimmed_sum
#print axioms Rainbow.Routes.trimmed_sum
#check Rainbow.Routes.terminal
#print axioms Rainbow.Routes.terminal
#check Rainbow.allocate
#print axioms Rainbow.allocate
#check Rainbow.upper_half
#print axioms Rainbow.upper_half
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Link.path_read
#print axioms Rainbow.Link.path_read
#check Rainbow.Link.pasting
#print axioms Rainbow.Link.pasting
#check Rainbow.Link.colour_glue
#print axioms Rainbow.Link.colour_glue
#check Rainbow.Link.copy
#print axioms Rainbow.Link.copy
#check Rainbow.Link.assemble
#print axioms Rainbow.Link.assemble
#check Rainbow.Damage.packB
#print axioms Rainbow.Damage.packB
#check Rainbow.Damage.gridMiddle
#print axioms Rainbow.Damage.gridMiddle
#check Rainbow.Book.spineRoutes
#print axioms Rainbow.Book.spineRoutes
#check Rainbow.Book.bookTop
#print axioms Rainbow.Book.bookTop
#check Rainbow.Book.bookCycle
#print axioms Rainbow.Book.bookCycle
#check Rainbow.Book.bookLaw
#print axioms Rainbow.Book.bookLaw
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget
#check Rainbow.Link.rectangle
#print axioms Rainbow.Link.rectangle
#check Rainbow.Link.certified_sub
#print axioms Rainbow.Link.certified_sub
#check Rainbow.Link.across_pair
#print axioms Rainbow.Link.across_pair
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price
#check Rainbow.Damage.star_capacity
#print axioms Rainbow.Damage.star_capacity
#check Rainbow.Damage.sharp_colour_converse
#print axioms Rainbow.Damage.sharp_colour_converse
#check Rainbow.Damage.ordered_no_ring
#print axioms Rainbow.Damage.ordered_no_ring
#check Rainbow.Damage.unit_cycle
#print axioms Rainbow.Damage.unit_cycle
#check Rainbow.Damage.reserve_obstruction
#print axioms Rainbow.Damage.reserve_obstruction
#check Rainbow.Damage.cycle_reserve_iff
#print axioms Rainbow.Damage.cycle_reserve_iff
#check Rainbow.bridge_room
#print axioms Rainbow.bridge_room
#check Rainbow.long_bridge
#print axioms Rainbow.long_bridge
#check Rainbow.Damage.Peels.blocks
#print axioms Rainbow.Damage.Peels.blocks
#check Rainbow.Damage.prescribed_reserve
#print axioms Rainbow.Damage.prescribed_reserve
#check Rainbow.Damage.blocks_at_reserve
#print axioms Rainbow.Damage.blocks_at_reserve
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss
#check Rainbow.Routes.missed
#print axioms Rainbow.Routes.missed
#check Rainbow.Routes.crossing
#print axioms Rainbow.Routes.crossing
#check Rainbow.Routes.alternative
#print axioms Rainbow.Routes.alternative
#check Rainbow.Damage.walk_from_pool
#print axioms Rainbow.Damage.walk_from_pool
#check Rainbow.Damage.spliced_grid
#print axioms Rainbow.Damage.spliced_grid
#check Rainbow.Damage.combined_cost
#print axioms Rainbow.Damage.combined_cost
#check Rainbow.Damage.recover
#print axioms Rainbow.Damage.recover
#check Rainbow.Damage.mask_control
#print axioms Rainbow.Damage.mask_control
#check Rainbow.Damage.survive_grid
#print axioms Rainbow.Damage.survive_grid
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Routes.narrow_of_failure
#print axioms Rainbow.Routes.narrow_of_failure
#check Rainbow.Routes.control_after
#print axioms Rainbow.Routes.control_after
#check Rainbow.Routes.exceptional_block
#print axioms Rainbow.Routes.exceptional_block
#check Rainbow.Routes.force_block
#print axioms Rainbow.Routes.force_block
#check Rainbow.Routes.profile_bound
#print axioms Rainbow.Routes.profile_bound
#check Rainbow.Routes.bounded_mass
#print axioms Rainbow.Routes.bounded_mass
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.cube_floor
#print axioms Rainbow.cube_floor
#check Rainbow.range_budget
#print axioms Rainbow.range_budget
#check Rainbow.scale_budget
#print axioms Rainbow.scale_budget
#check Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#print axioms Rainbow.Routes.fenced_paint
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force
#check Rainbow.Routes.divisor_pos
#print axioms Rainbow.Routes.divisor_pos
#check Rainbow.Routes.simultaneous_budget
#print axioms Rainbow.Routes.simultaneous_budget
#check Rainbow.Routes.cube_fit
#print axioms Rainbow.Routes.cube_fit
#check Rainbow.Routes.robust_budget
#print axioms Rainbow.Routes.robust_budget
#check Rainbow.free_bridge
#print axioms Rainbow.free_bridge
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Routes.survives
#print axioms Rainbow.Routes.survives
#check Rainbow.Routes.masked_caps
#print axioms Rainbow.Routes.masked_caps
#check Rainbow.Routes.masked_loss
#print axioms Rainbow.Routes.masked_loss
#check Rainbow.Routes.resilient
#print axioms Rainbow.Routes.resilient
#check Rainbow.Damage.floorB
#print axioms Rainbow.Damage.floorB
#check Rainbow.Damage.matchB
#print axioms Rainbow.Damage.matchB
#check Rainbow.Damage.tri
#print axioms Rainbow.Damage.tri
#check Rainbow.Damage.familyB
#print axioms Rainbow.Damage.familyB
#check Rainbow.Damage.local_obstruction
#print axioms Rainbow.Damage.local_obstruction
#check Rainbow.Damage.vertex_obstruction
#print axioms Rainbow.Damage.vertex_obstruction
#check Rainbow.Damage.cyclic_family
#print axioms Rainbow.Damage.cyclic_family
#check Rainbow.Damage.joint_law
#print axioms Rainbow.Damage.joint_law
#check Rainbow.Damage.family_law
#print axioms Rainbow.Damage.family_law
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists
#check Rainbow.Damage.by_degree
#print axioms Rainbow.Damage.by_degree
#check Rainbow.Damage.by_total
#print axioms Rainbow.Damage.by_total
#check Rainbow.Damage.trim
#print axioms Rainbow.Damage.trim
#check Rainbow.Damage.local_transfer
#print axioms Rainbow.Damage.local_transfer
#check Rainbow.Damage.held
#print axioms Rainbow.Damage.held
#check Rainbow.Damage.Window.pack
#print axioms Rainbow.Damage.Window.pack
#check Rainbow.Damage.joint_pos
#print axioms Rainbow.Damage.joint_pos
#check Rainbow.Damage.joint_floor
#print axioms Rainbow.Damage.joint_floor
#check Rainbow.Damage.many_lower
#print axioms Rainbow.Damage.many_lower
#check Rainbow.Link.grow_ratio
#print axioms Rainbow.Link.grow_ratio
#check Rainbow.Link.compare
#print axioms Rainbow.Link.compare
#check Rainbow.Link.mixed_sub
#print axioms Rainbow.Link.mixed_sub
#check Rainbow.Link.simple_sub
#print axioms Rainbow.Link.simple_sub
#check Rainbow.Link.mixed_sparse
#print axioms Rainbow.Link.mixed_sparse
#check Rainbow.Link.four_cycle
#print axioms Rainbow.Link.four_cycle
#check Rainbow.Link.example_family
#print axioms Rainbow.Link.example_family
#check Rainbow.Link.pos_zero
#print axioms Rainbow.Link.pos_zero
#check Rainbow.Link.pos_end
#print axioms Rainbow.Link.pos_end
#check Rainbow.Link.pos_mid
#print axioms Rainbow.Link.pos_mid
#check Rainbow.Link.restrict_left
#print axioms Rainbow.Link.restrict_left
#check Rainbow.Link.restrict_right
#print axioms Rainbow.Link.restrict_right
#check Rainbow.Link.upper
#print axioms Rainbow.Link.upper
#check Rainbow.Routes.moment
#print axioms Rainbow.Routes.moment
#check Rainbow.Routes.routed_copy
#print axioms Rainbow.Routes.routed_copy
#check Rainbow.Routes.from_block
#print axioms Rainbow.Routes.from_block
#check Rainbow.Routes.subdivision_budget
#print axioms Rainbow.Routes.subdivision_budget
#check Rainbow.Routes.middle_of_obstruction
#print axioms Rainbow.Routes.middle_of_obstruction
#check Rainbow.Routes.middle
#print axioms Rainbow.Routes.middle
#check Rainbow.Routes.many_edges
#print axioms Rainbow.Routes.many_edges
#check Rainbow.Routes.complete_order
#print axioms Rainbow.Routes.complete_order
#check Rainbow.Routes.both_large
#print axioms Rainbow.Routes.both_large
#check Rainbow.Link.lower
#print axioms Rainbow.Link.lower
#check Rainbow.Link.order_of_budget
#print axioms Rainbow.Link.order_of_budget
#check Rainbow.Link.transmission
#print axioms Rainbow.Link.transmission
#check Rainbow.Link.minimum_bound
#print axioms Rainbow.Link.minimum_bound
#check Rainbow.Link.flexible
#print axioms Rainbow.Link.flexible
#check Rainbow.Link.splice_order
#print axioms Rainbow.Link.splice_order
#check Rainbow.Link.local_density
#print axioms Rainbow.Link.local_density
#check Rainbow.Routes.light_at
#print axioms Rainbow.Routes.light_at
#check Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.unlisted
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing
#check Rainbow.Routes.routing
#print axioms Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#print axioms Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#print axioms Rainbow.Routes.overload
#check Rainbow.Book.pagesB
#print axioms Rainbow.Book.pagesB
#check Rainbow.Book.drawB
#print axioms Rainbow.Book.drawB
#check Rainbow.Book.bookGrid
#print axioms Rainbow.Book.bookGrid
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.Routes.residual
#print axioms Rainbow.Routes.residual
#check Rainbow.Routes.above_cap
#print axioms Rainbow.Routes.above_cap
#check Rainbow.Routes.Exception.restrict
#print axioms Rainbow.Routes.Exception.restrict
#check Rainbow.Routes.dark_centres
#print axioms Rainbow.Routes.dark_centres
#check Rainbow.Routes.regular_fiber
#print axioms Rainbow.Routes.regular_fiber
#check Rainbow.Routes.profile_layers
#print axioms Rainbow.Routes.profile_layers
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill
#check Rainbow.Damage.pack_copies
#print axioms Rainbow.Damage.pack_copies
#check Rainbow.Damage.avoid_many
#print axioms Rainbow.Damage.avoid_many
#check Rainbow.Damage.many_order
#print axioms Rainbow.Damage.many_order
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low
#check Rainbow.Routes.flip
#print axioms Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#print axioms Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#print axioms Rainbow.Routes.off_rich
#check Rainbow.Damage.Strong.stock
#print axioms Rainbow.Damage.Strong.stock
#check Rainbow.Damage.interval
#print axioms Rainbow.Damage.interval
#check Rainbow.Damage.promote_grid
#print axioms Rainbow.Damage.promote_grid
#check Rainbow.Damage.robust_join
#print axioms Rainbow.Damage.robust_join
#check Rainbow.Damage.growing_family
#print axioms Rainbow.Damage.growing_family
#check Rainbow.Link.pair_flip
#print axioms Rainbow.Link.pair_flip
#check Rainbow.Link.pair_ne
#print axioms Rainbow.Link.pair_ne
#check Rainbow.Link.local_lists
#print axioms Rainbow.Link.local_lists
#check Rainbow.Link.pin
#print axioms Rainbow.Link.pin
#check Rainbow.Link.choose_grid
#print axioms Rainbow.Link.choose_grid
#check Rainbow.Link.placement
#print axioms Rainbow.Link.placement
#check Rainbow.Link.rooted_grid
#print axioms Rainbow.Link.rooted_grid
#check Rainbow.Damage.small_product
#print axioms Rainbow.Damage.small_product
#check Rainbow.Damage.small_palette
#print axioms Rainbow.Damage.small_palette
#check Rainbow.Damage.bounded_cost
#print axioms Rainbow.Damage.bounded_cost
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Damage.budgetSide
#print axioms Rainbow.Damage.budgetSide
#check Rainbow.Damage.smallBooks
#print axioms Rainbow.Damage.smallBooks
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star
#check Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.realize_copy
#check Rainbow.Routes.place_available
#print axioms Rainbow.Routes.place_available
#check Rainbow.Damage.floorPower
#print axioms Rainbow.Damage.floorPower
#check Rainbow.Damage.constrained
#print axioms Rainbow.Damage.constrained
#check Rainbow.Damage.breaks
#print axioms Rainbow.Damage.breaks
#check Rainbow.Damage.bridgeCounter
#print axioms Rainbow.Damage.bridgeCounter
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold
#check Rainbow.Damage.cyclic_tight
#print axioms Rainbow.Damage.cyclic_tight
#check Rainbow.Damage.vertex_volume
#print axioms Rainbow.Damage.vertex_volume
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono
#check Rainbow.Link.ready_of_drop
#print axioms Rainbow.Link.ready_of_drop
#check Rainbow.Link.two
#print axioms Rainbow.Link.two
#check Rainbow.Link.bridge
#print axioms Rainbow.Link.bridge
#check Rainbow.Link.transmit
#print axioms Rainbow.Link.transmit
#check Rainbow.Link.promote
#print axioms Rainbow.Link.promote
#check Rainbow.Link.quota
#print axioms Rainbow.Link.quota
#check Rainbow.Damage.Peels.no_triangle
#print axioms Rainbow.Damage.Peels.no_triangle
#check Rainbow.Damage.clears_all
#print axioms Rainbow.Damage.clears_all
#check Rainbow.Damage.triangle_obstruction
#print axioms Rainbow.Damage.triangle_obstruction
#check Rainbow.Damage.triangle_fixed_exact
#print axioms Rainbow.Damage.triangle_fixed_exact
#check Rainbow.Damage.sharp_orders
#print axioms Rainbow.Damage.sharp_orders
#check Rainbow.Damage.triangle_reserve_exact
#print axioms Rainbow.Damage.triangle_reserve_exact
#check Rainbow.Link.reverse_reach
#print axioms Rainbow.Link.reverse_reach
#check Rainbow.Link.descend
#print axioms Rainbow.Link.descend
#check Rainbow.Link.clean_row
#print axioms Rainbow.Link.clean_row
#check Rainbow.Link.deep_room
#print axioms Rainbow.Link.deep_room
#check Rainbow.Link.wide
#print axioms Rainbow.Link.wide
#check Rainbow.Link.mixed
#print axioms Rainbow.Link.mixed
#check Rainbow.Link.connect
#print axioms Rainbow.Link.connect
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Damage.survivors
#print axioms Rainbow.Damage.survivors
#check Rainbow.Damage.denseB
#print axioms Rainbow.Damage.denseB
#check Rainbow.Damage.blend
#print axioms Rainbow.Damage.blend
#check Rainbow.Damage.takeFirst
#print axioms Rainbow.Damage.takeFirst
#check Rainbow.Damage.cutB
#print axioms Rainbow.Damage.cutB
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend
#check Rainbow.Damage.colour_block
#print axioms Rainbow.Damage.colour_block
#check Rainbow.Damage.transversal
#print axioms Rainbow.Damage.transversal
#check Rainbow.Damage.uniform_many
#print axioms Rainbow.Damage.uniform_many
#check Rainbow.Damage.many_sqrt
#print axioms Rainbow.Damage.many_sqrt
#check Rainbow.Damage.many_upper
#print axioms Rainbow.Damage.many_upper
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.Routes.weighted_cover
#print axioms Rainbow.Routes.weighted_cover
#check Rainbow.Routes.weighted_tail
#print axioms Rainbow.Routes.weighted_tail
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
