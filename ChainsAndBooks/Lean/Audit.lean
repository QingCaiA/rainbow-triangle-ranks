import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#eval IO.println "MAIN BEGIN"
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Matches
#print Folio.pairs
#print Folio.mass
#print Folio.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.ChainRate.loose
#print Rainbow.Long.Inside
#print Folio.Book.Node
#print Folio.Book.l
#print Folio.Book.r
#print Folio.Book.leaf
#print Folio.Book.arc
#print Folio.Book.adj
#print Folio.Link.Unique
#print Folio.Link.Avoid
#print Folio.Link.Protected
#print Folio.Link.Pair
#print Folio.Routes.Block
#print Folio.Damage.FromGrid
#print Folio.Damage.many
#print Rainbow.Large.Cyclic
#print Rainbow.Shared.unionGraph
#print Rainbow.Shared.target
#print Rainbow.Shared.Fresh
#print Rainbow.Shared.threshold
#print Rainbow.Shared.Conclusion
#print Rainbow.Shared.magnitude
#print Rainbow.Shared.capacity
#print Rainbow.Shared.blend
#print Rainbow.Shared.mult
#print Rainbow.Shared.fee
#print Rainbow.Shared.ratio
#print Rainbow.Shared.startZ
#print Rainbow.Shared.startK
#print Rainbow.Shared.rate
#print Rainbow.Shared.windowCost
#check Rainbow.Shared.t5_b3_threshold
#check Rainbow.Shared.requested_witness
#check Rainbow.Shared.t5_b3
#check Rainbow.Shared.matches_iff
#check Rainbow.Shared.mass_eq
#check Rainbow.Shared.after_damage
#check Rainbow.Shared.finance_at
#check Rainbow.Shared.first_component
#check Rainbow.Shared.last_at
#check Rainbow.Shared.last_component
#check Rainbow.Shared.combine
#check Rainbow.Shared.common
#check Rainbow.Shared.round_down
#check Rainbow.Shared.between
#check Rainbow.Shared.law
#check Rainbow.Shared.at_width
#check Rainbow.Shared.growth
#check Rainbow.Shared.chain_books
#check Rainbow.Shared.t5_many_b3
#check Rainbow.Long.hierarchy
#check Rainbow.Cascade.deepUpper
#check Folio.Damage.survive_grid
#check Folio.Book.bookGrid
#check Folio.Damage.packB
#check Rainbow.Large.many_sqrt
#eval IO.println "MAIN END"
#check Rainbow.Shared.t5_b3_threshold
#print axioms Rainbow.Shared.t5_b3_threshold
#check Folio.Routes.allowance_count
#print axioms Folio.Routes.allowance_count
#check Folio.Routes.credit_step
#print axioms Folio.Routes.credit_step
#check Folio.Routes.band
#print axioms Folio.Routes.band
#check Folio.Routes.trimmed_sum
#print axioms Folio.Routes.trimmed_sum
#check Folio.Routes.terminal
#print axioms Folio.Routes.terminal
#check Folio.Damage.packB
#print axioms Folio.Damage.packB
#check Folio.Link.pair_flip
#print axioms Folio.Link.pair_flip
#check Folio.Link.pair_ne
#print axioms Folio.Link.pair_ne
#check Folio.Link.local_lists
#print axioms Folio.Link.local_lists
#check Folio.Book.simple
#print axioms Folio.Book.simple
#check Folio.Book.diamond_graph
#print axioms Folio.Book.diamond_graph
#check Rainbow.Shared.within_capacity
#print axioms Rainbow.Shared.within_capacity
#check Rainbow.Shared.above_capacity
#print axioms Rainbow.Shared.above_capacity
#check Rainbow.Shared.scaled
#print axioms Rainbow.Shared.scaled
#check Rainbow.Shared.one_capacity
#print axioms Rainbow.Shared.one_capacity
#check Rainbow.Shared.project_right
#print axioms Rainbow.Shared.project_right
#check Rainbow.Shared.upper_blend
#print axioms Rainbow.Shared.upper_blend
#check Rainbow.original
#print axioms Rainbow.original
#check Rainbow.finance
#print axioms Rainbow.finance
#check Rainbow.totalGroup
#print axioms Rainbow.totalGroup
#check Folio.mem_pairs
#print axioms Folio.mem_pairs
#check Folio.mem_nbr
#print axioms Folio.mem_nbr
#check Folio.mem_pairs_eq
#print axioms Folio.mem_pairs_eq
#check Folio.mem_nbr_eq
#print axioms Folio.mem_nbr_eq
#check Folio.mass_mono
#print axioms Folio.mass_mono
#check Folio.Caps.sub
#print axioms Folio.Caps.sub
#check Folio.mass_sum
#print axioms Folio.mass_sum
#check Folio.mass_le
#print axioms Folio.mass_le
#check Folio.mass_bound
#print axioms Folio.mass_bound
#check Folio.mass_rows
#print axioms Folio.mass_rows
#check Folio.across
#print axioms Folio.across
#check Folio.degree_bound
#print axioms Folio.degree_bound
#check Folio.mass_drop
#print axioms Folio.mass_drop
#check Folio.remove_loss
#print axioms Folio.remove_loss
#check Folio.Routes.missed
#print axioms Folio.Routes.missed
#check Folio.Routes.crossing
#print axioms Folio.Routes.crossing
#check Folio.Routes.alternative
#print axioms Folio.Routes.alternative
#check Folio.Damage.combined_cost
#print axioms Folio.Damage.combined_cost
#check Folio.Damage.recover
#print axioms Folio.Damage.recover
#check Folio.Damage.mask_control
#print axioms Folio.Damage.mask_control
#check Folio.Damage.survive_grid
#print axioms Folio.Damage.survive_grid
#check Rainbow.Cascade.atPeak
#print axioms Rainbow.Cascade.atPeak
#check Rainbow.Cascade.deepUpper
#print axioms Rainbow.Cascade.deepUpper
#check Folio.Routes.narrow_of_failure
#print axioms Folio.Routes.narrow_of_failure
#check Folio.Routes.control_after
#print axioms Folio.Routes.control_after
#check Folio.Routes.exceptional_block
#print axioms Folio.Routes.exceptional_block
#check Folio.Routes.force_block
#print axioms Folio.Routes.force_block
#check Folio.Routes.profile_bound
#print axioms Folio.Routes.profile_bound
#check Folio.Routes.bounded_mass
#print axioms Folio.Routes.bounded_mass
#check Rainbow.Cascade.allowMore
#print axioms Rainbow.Cascade.allowMore
#check Rainbow.Cascade.outerPay
#print axioms Rainbow.Cascade.outerPay
#check Rainbow.Cascade.capital
#print axioms Rainbow.Cascade.capital
#check Rainbow.Cascade.payIdentity
#print axioms Rainbow.Cascade.payIdentity
#check Rainbow.Cascade.exchangeBank
#print axioms Rainbow.Cascade.exchangeBank
#check Rainbow.Shared.window_pos
#print axioms Rainbow.Shared.window_pos
#check Rainbow.Shared.growth
#print axioms Rainbow.Shared.growth
#check Rainbow.Shared.chain_books
#print axioms Rainbow.Shared.chain_books
#check Rainbow.Shared.t5_many_b3
#print axioms Rainbow.Shared.t5_many_b3
#check Rainbow.Long.centralFan
#print axioms Rainbow.Long.centralFan
#check Rainbow.Long.hierarchy
#print axioms Rainbow.Long.hierarchy
#check Folio.Routes.survives
#print axioms Folio.Routes.survives
#check Folio.Routes.masked_caps
#print axioms Folio.Routes.masked_caps
#check Folio.Routes.masked_loss
#print axioms Folio.Routes.masked_loss
#check Folio.Routes.resilient
#print axioms Folio.Routes.resilient
#check Rainbow.Large.star_capacity
#print axioms Rainbow.Large.star_capacity
#check Rainbow.Large.sharp_colour_converse
#print axioms Rainbow.Large.sharp_colour_converse
#check Rainbow.Large.colour_block
#print axioms Rainbow.Large.colour_block
#check Rainbow.Large.transversal
#print axioms Rainbow.Large.transversal
#check Rainbow.Large.uniform_many
#print axioms Rainbow.Large.uniform_many
#check Rainbow.Large.many_sqrt
#print axioms Rainbow.Large.many_sqrt
#check Folio.Book.bookCycle
#print axioms Folio.Book.bookCycle
#check Rainbow.Shared.common
#print axioms Rainbow.Shared.common
#check Rainbow.Shared.finish
#print axioms Rainbow.Shared.finish
#check Rainbow.Shared.law
#print axioms Rainbow.Shared.law
#check Rainbow.Shared.six_fifths
#print axioms Rainbow.Shared.six_fifths
#check Rainbow.Shared.t5_b3
#print axioms Rainbow.Shared.t5_b3
#check Rainbow.Shared.requested_witness
#print axioms Rainbow.Shared.requested_witness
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
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover
#check Rainbow.Nested.Few.add
#print axioms Rainbow.Nested.Few.add
#check Rainbow.Nested.Few.imp
#print axioms Rainbow.Nested.Few.imp
#check Rainbow.Nested.Few.bound
#print axioms Rainbow.Nested.Few.bound
#check Rainbow.Nested.Few.swap
#print axioms Rainbow.Nested.Few.swap
#check Rainbow.Nested.rows
#print axioms Rainbow.Nested.rows
#check Rainbow.Nested.MapCap.rest
#print axioms Rainbow.Nested.MapCap.rest
#check Rainbow.Nested.liftPairs
#print axioms Rainbow.Nested.liftPairs
#check Rainbow.Nested.mentionsSum
#print axioms Rainbow.Nested.mentionsSum
#check Rainbow.Nested.mutualCost
#print axioms Rainbow.Nested.mutualCost
#check Rainbow.Nested.byRow
#print axioms Rainbow.Nested.byRow
#check Rainbow.Nested.Few.weaken
#print axioms Rainbow.Nested.Few.weaken
#check Rainbow.Nested.repeatCost
#print axioms Rainbow.Nested.repeatCost
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists
#check Rainbow.bridge_bad
#print axioms Rainbow.bridge_bad
#check Rainbow.ChainRate.three_colours
#print axioms Rainbow.ChainRate.three_colours
#check Rainbow.assignEdges
#print axioms Rainbow.assignEdges
#check Rainbow.upper_half
#print axioms Rainbow.upper_half
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Long.places
#print axioms Rainbow.Long.places
#check Rainbow.Long.fundAll
#print axioms Rainbow.Long.fundAll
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
#check Rainbow.Cuts.packets_commute
#print axioms Rainbow.Cuts.packets_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Nested.bill_next
#print axioms Rainbow.Nested.bill_next
#check Rainbow.Long.units
#print axioms Rainbow.Long.units
#check Rainbow.Long.safe6
#print axioms Rainbow.Long.safe6
#check Rainbow.Long.outside6
#print axioms Rainbow.Long.outside6
#check Rainbow.Cascade.targets
#print axioms Rainbow.Cascade.targets
#check Rainbow.Cuts.auxiliary
#print axioms Rainbow.Cuts.auxiliary
#check Rainbow.Cuts.fullPlan
#print axioms Rainbow.Cuts.fullPlan
#check Rainbow.Cuts.extendPlan
#print axioms Rainbow.Cuts.extendPlan
#check Rainbow.triangleOfCopy
#print axioms Rainbow.triangleOfCopy
#check Rainbow.leastThreshold
#print axioms Rainbow.leastThreshold
#check ShortChain.mem_vert
#print axioms ShortChain.mem_vert
#check ShortChain.mem_link
#print axioms ShortChain.mem_link
#check ShortChain.verts_le
#print axioms ShortChain.verts_le
#check ShortChain.links_le
#print axioms ShortChain.links_le
#check ShortChain.Trail.start
#print axioms ShortChain.Trail.start
#check ShortChain.snoc_old
#print axioms ShortChain.snoc_old
#check ShortChain.snoc_last
#print axioms ShortChain.snoc_last
#check ShortChain.add_inj
#print axioms ShortChain.add_inj
#check ShortChain.Trail.diff_snoc
#print axioms ShortChain.Trail.diff_snoc
#check ShortChain.Trail.step
#print axioms ShortChain.Trail.step
#check ShortChain.Trail.close
#print axioms ShortChain.Trail.close
#check ShortChain.verts_snoc
#print axioms ShortChain.verts_snoc
#check ShortChain.links_snoc
#print axioms ShortChain.links_snoc
#check ShortChain.Trail.clean
#print axioms ShortChain.Trail.clean
#check ShortChain.RingIn.mono
#print axioms ShortChain.RingIn.mono
#check ShortChain.mem_pairs
#print axioms ShortChain.mem_pairs
#check ShortChain.mem_nbr
#print axioms ShortChain.mem_nbr
#check ShortChain.mass_mono
#print axioms ShortChain.mass_mono
#check ShortChain.Caps.sub
#print axioms ShortChain.Caps.sub
#check ShortChain.mass_sum
#print axioms ShortChain.mass_sum
#check ShortChain.mass_le
#print axioms ShortChain.mass_le
#check ShortChain.mass_bound
#print axioms ShortChain.mass_bound
#check ShortChain.mass_rows
#print axioms ShortChain.mass_rows
#check ShortChain.across
#print axioms ShortChain.across
#check ShortChain.degree_bound
#print axioms ShortChain.degree_bound
#check ShortChain.mass_drop
#print axioms ShortChain.mass_drop
#check ShortChain.remove_loss
#print axioms ShortChain.remove_loss
#check ShortChain.Sparse.used
#print axioms ShortChain.Sparse.used
#check ShortChain.Sparse.room
#print axioms ShortChain.Sparse.room
#check ShortChain.fresh
#print axioms ShortChain.fresh
#check ShortChain.next_trail
#print axioms ShortChain.next_trail
#check ShortChain.Sparse.path
#print axioms ShortChain.Sparse.path
#check ShortChain.collision
#print axioms ShortChain.collision
#check ShortChain.Sparse.cycle
#print axioms ShortChain.Sparse.cycle
#check ShortChain.big_star
#print axioms ShortChain.big_star
#check ShortChain.low
#print axioms ShortChain.low
#check ShortChain.core_loss
#print axioms ShortChain.core_loss
#check ShortChain.peel
#print axioms ShortChain.peel
#check ShortChain.deep_sub
#print axioms ShortChain.deep_sub
#check ShortChain.deep_loss
#print axioms ShortChain.deep_loss
#check ShortChain.step_out
#print axioms ShortChain.step_out
#check ShortChain.return_path
#print axioms ShortChain.return_path
#check ShortChain.seed
#print axioms ShortChain.seed
#check ShortChain.return_forced
#print axioms ShortChain.return_forced
#check ShortChain.square_low
#print axioms ShortChain.square_low
#check ShortChain.double_bound
#print axioms ShortChain.double_bound
#check ShortChain.targets_cover
#print axioms ShortChain.targets_cover
#check ShortChain.sparse_lists
#print axioms ShortChain.sparse_lists
#check ShortChain.bridge_bad
#print axioms ShortChain.bridge_bad
#check ShortChain.Blade.five
#print axioms ShortChain.Blade.five
#check ShortChain.Fan.mono
#print axioms ShortChain.Fan.mono
#check ShortChain.butterfly_iff
#print axioms ShortChain.butterfly_iff
#check ShortChain.fan_transversals
#print axioms ShortChain.fan_transversals
#check ShortChain.fan_blocks
#print axioms ShortChain.fan_blocks
#check ShortChain.fan_ring
#print axioms ShortChain.fan_ring
#check ShortChain.ChainRate.three_colours
#print axioms ShortChain.ChainRate.three_colours
#check ShortChain.ChainRate.rigid
#print axioms ShortChain.ChainRate.rigid
#check ShortChain.ChainRate.rim
#print axioms ShortChain.ChainRate.rim
#check ShortChain.ChainRate.close_fork
#print axioms ShortChain.ChainRate.close_fork
#check ShortChain.ChainRate.cross_find
#print axioms ShortChain.ChainRate.cross_find
#check ShortChain.ChainRate.disagree
#print axioms ShortChain.ChainRate.disagree
#check ShortChain.guards
#print axioms ShortChain.guards
#check Rainbow.Long.Run.ends
#print axioms Rainbow.Long.Run.ends
#check Rainbow.Long.Run.count
#print axioms Rainbow.Long.Run.count
#check Rainbow.Long.single
#print axioms Rainbow.Long.single
#check Rainbow.Long.Run.join
#print axioms Rainbow.Long.Run.join
#check Rainbow.Long.Run.reverse
#print axioms Rainbow.Long.Run.reverse
#check Rainbow.Long.Clear.reverse
#print axioms Rainbow.Long.Clear.reverse
#check Rainbow.Long.Clear.join
#print axioms Rainbow.Long.Clear.join
#check Rainbow.Long.clearOne
#print axioms Rainbow.Long.clearOne
#check Rainbow.Long.Port.reverse
#print axioms Rainbow.Long.Port.reverse
#check Rainbow.Long.front
#print axioms Rainbow.Long.front
#check Rainbow.Long.label
#print axioms Rainbow.Long.label
#check Rainbow.Long.Inside.copy
#print axioms Rainbow.Long.Inside.copy
#check Rainbow.Long.Run.sub
#print axioms Rainbow.Long.Run.sub
#check Rainbow.Long.copy
#print axioms Rainbow.Long.copy
#check Rainbow.Long.register
#print axioms Rainbow.Long.register
#check Rainbow.Long.Cheap.rest
#print axioms Rainbow.Long.Cheap.rest
#check Rainbow.Long.thin
#print axioms Rainbow.Long.thin
#check Rainbow.Long.Gate.eq
#print axioms Rainbow.Long.Gate.eq
#check Rainbow.Long.scan
#print axioms Rainbow.Long.scan
#check Rainbow.Long.compareAt
#print axioms Rainbow.Long.compareAt
#check Rainbow.Long.excluded
#print axioms Rainbow.Long.excluded
#check Rainbow.Long.direct
#print axioms Rainbow.Long.direct
#check Rainbow.Long.fixedRanks
#print axioms Rainbow.Long.fixedRanks
#check Rainbow.Long.Gate.cut
#print axioms Rainbow.Long.Gate.cut
#check Rainbow.Long.blockCost
#print axioms Rainbow.Long.blockCost
#check Rainbow.Long.bounded
#print axioms Rainbow.Long.bounded
#check Rainbow.Long.push
#print axioms Rainbow.Long.push
#check Rainbow.Long.shade
#print axioms Rainbow.Long.shade
#check Rainbow.Long.leaf
#print axioms Rainbow.Long.leaf
#check Rainbow.Long.firm
#print axioms Rainbow.Long.firm
#check Rainbow.Long.twoSteps
#print axioms Rainbow.Long.twoSteps
#check Rainbow.Long.SparseSide.cut
#print axioms Rainbow.Long.SparseSide.cut
#check Rainbow.Long.reflected
#print axioms Rainbow.Long.reflected
#check Rainbow.Long.window
#print axioms Rainbow.Long.window
#check Rainbow.Long.fan
#print axioms Rainbow.Long.fan
#check Rainbow.Long.bottleneck
#print axioms Rainbow.Long.bottleneck
#check Rainbow.Long.limited
#print axioms Rainbow.Long.limited
#check Rainbow.Long.extendTo
#print axioms Rainbow.Long.extendTo
#check Rainbow.Long.plainExtend
#print axioms Rainbow.Long.plainExtend
#check Rainbow.Long.terminal
#print axioms Rainbow.Long.terminal
#check Rainbow.Long.firstFailure
#print axioms Rainbow.Long.firstFailure
#check Rainbow.Long.profile
#print axioms Rainbow.Long.profile
#check Rainbow.Long.Profile.gate
#print axioms Rainbow.Long.Profile.gate
#check Rainbow.Long.Profile.hit
#print axioms Rainbow.Long.Profile.hit
#check Rainbow.Long.Profile.positive
#print axioms Rainbow.Long.Profile.positive
#check Rainbow.Long.nearRaise
#print axioms Rainbow.Long.nearRaise
#check Rainbow.Long.top
#print axioms Rainbow.Long.top
#check Rainbow.Long.rangeIndex
#print axioms Rainbow.Long.rangeIndex
#check Rainbow.Long.barrier
#print axioms Rainbow.Long.barrier
#check Rainbow.Long.blockRaise
#print axioms Rainbow.Long.blockRaise
#check Rainbow.Long.tie
#print axioms Rainbow.Long.tie
#check Rainbow.Long.protectedIndices
#print axioms Rainbow.Long.protectedIndices
#check Rainbow.Long.singletonMap
#print axioms Rainbow.Long.singletonMap
#check Rainbow.Long.matched
#print axioms Rainbow.Long.matched
#check Rainbow.Long.surround
#print axioms Rainbow.Long.surround
#check Rainbow.Long.rowBound
#print axioms Rainbow.Long.rowBound
#check Rainbow.Long.crowd
#print axioms Rainbow.Long.crowd
#check Rainbow.Long.tallCost
#print axioms Rainbow.Long.tallCost
#check Rainbow.Long.listed
#print axioms Rainbow.Long.listed
#check Rainbow.Long.overflow
#print axioms Rainbow.Long.overflow
#check Rainbow.Long.paid
#print axioms Rainbow.Long.paid
#check Rainbow.Long.anchor
#print axioms Rainbow.Long.anchor
#check Rainbow.Long.strongWidth
#print axioms Rainbow.Long.strongWidth
#check Rainbow.Long.margin
#print axioms Rainbow.Long.margin
#check Rainbow.Long.selectIndex
#print axioms Rainbow.Long.selectIndex
#check Rainbow.Long.conflict
#print axioms Rainbow.Long.conflict
#check Rainbow.Long.populations
#print axioms Rainbow.Long.populations
#check Rainbow.Long.twoArms
#print axioms Rainbow.Long.twoArms
#check Rainbow.Long.evenPop
#print axioms Rainbow.Long.evenPop
#check Rainbow.Cascade.rows
#print axioms Rainbow.Cascade.rows
#check Rainbow.Cascade.batch
#print axioms Rainbow.Cascade.batch
#check Rainbow.Cascade.openBank
#print axioms Rainbow.Cascade.openBank
#check Rainbow.Nested.flip
#print axioms Rainbow.Nested.flip
#check Rainbow.Nested.esym
#print axioms Rainbow.Nested.esym
#check Rainbow.Nested.keep
#print axioms Rainbow.Nested.keep
#check Rainbow.Nested.mass_step
#print axioms Rainbow.Nested.mass_step
#check Rainbow.Nested.initial
#print axioms Rainbow.Nested.initial
#check Rainbow.Cascade.front_le
#print axioms Rainbow.Cascade.front_le
#check Rainbow.Cascade.indexSet
#print axioms Rainbow.Cascade.indexSet
#check Rainbow.Cascade.Live.flip
#print axioms Rainbow.Cascade.Live.flip
#check Rainbow.Cascade.baseSize
#print axioms Rainbow.Cascade.baseSize
#check Rainbow.Cascade.centre
#print axioms Rainbow.Cascade.centre
#check Rainbow.Cascade.bank
#print axioms Rainbow.Cascade.bank
#check Rainbow.Cascade.payments
#print axioms Rainbow.Cascade.payments
#check Rainbow.Cascade.addPoint
#print axioms Rainbow.Cascade.addPoint
#check Rainbow.Cascade.build
#print axioms Rainbow.Cascade.build
#check Rainbow.Cascade.stock
#print axioms Rainbow.Cascade.stock
#check Rainbow.Cascade.splitPieces
#print axioms Rainbow.Cascade.splitPieces
#check Rainbow.Cascade.prepay
#print axioms Rainbow.Cascade.prepay
#check Rainbow.Cascade.reflectRows
#print axioms Rainbow.Cascade.reflectRows
#check Folio.Routes.moment
#print axioms Folio.Routes.moment
#check Folio.Routes.light_at
#print axioms Folio.Routes.light_at
#check Folio.Routes.short_lists
#print axioms Folio.Routes.short_lists
#check Folio.Routes.unlisted
#print axioms Folio.Routes.unlisted
#check Folio.Book.pagesB
#print axioms Folio.Book.pagesB
#check Folio.Book.drawB
#print axioms Folio.Book.drawB
#check Folio.Book.bookGrid
#print axioms Folio.Book.bookGrid
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Folio.Routes.residual
#print axioms Folio.Routes.residual
#check Folio.Routes.above_cap
#print axioms Folio.Routes.above_cap
#check Folio.Routes.Exception.restrict
#print axioms Folio.Routes.Exception.restrict
#check Folio.Routes.dark_centres
#print axioms Folio.Routes.dark_centres
#check Folio.Routes.regular_fiber
#print axioms Folio.Routes.regular_fiber
#check Folio.Routes.profile_layers
#print axioms Folio.Routes.profile_layers
#check Folio.Routes.flip
#print axioms Folio.Routes.flip
#check Folio.Routes.distinct
#print axioms Folio.Routes.distinct
#check Folio.Routes.off_rich
#print axioms Folio.Routes.off_rich
#check Rainbow.Shared.round_down
#print axioms Rainbow.Shared.round_down
#check Rainbow.Shared.order_eq
#print axioms Rainbow.Shared.order_eq
#check Rainbow.Shared.kfloor
#print axioms Rainbow.Shared.kfloor
#check Rainbow.Shared.can_fund
#print axioms Rainbow.Shared.can_fund
#check Rainbow.Shared.upper_input
#print axioms Rainbow.Shared.upper_input
#check Rainbow.Shared.between
#print axioms Rainbow.Shared.between
#check Rainbow.Long.scaleMono
#print axioms Rainbow.Long.scaleMono
#check Rainbow.Long.pairEqual
#print axioms Rainbow.Long.pairEqual
#check Rainbow.Long.pairMono
#print axioms Rainbow.Long.pairMono
#check Rainbow.Long.oneTwo
#print axioms Rainbow.Long.oneTwo
#check Rainbow.Long.pairThree
#print axioms Rainbow.Long.pairThree
#check Rainbow.Long.threeFour
#print axioms Rainbow.Long.threeFour
#check Rainbow.Long.cubeFour
#print axioms Rainbow.Long.cubeFour
#check Rainbow.Long.raiseCap
#print axioms Rainbow.Long.raiseCap
#check Rainbow.Long.cutpos
#print axioms Rainbow.Long.cutpos
#check Rainbow.Long.amountPos
#print axioms Rainbow.Long.amountPos
#check Rainbow.Long.amountLe
#print axioms Rainbow.Long.amountLe
#check Rainbow.Long.amountLast
#print axioms Rainbow.Long.amountLast
#check Rainbow.Long.unionSmall
#print axioms Rainbow.Long.unionSmall
#check Rainbow.Long.bigRows
#print axioms Rainbow.Long.bigRows
#check Rainbow.Shared.matches_iff
#print axioms Rainbow.Shared.matches_iff
#check Rainbow.Shared.mass_eq
#print axioms Rainbow.Shared.mass_eq
#check Rainbow.Shared.after_damage
#print axioms Rainbow.Shared.after_damage
#check Rainbow.Shared.fee_four
#print axioms Rainbow.Shared.fee_four
#check Rainbow.Shared.ratio_pos
#print axioms Rainbow.Shared.ratio_pos
#check Rainbow.Shared.finance_at
#print axioms Rainbow.Shared.finance_at
#check Rainbow.Shared.finance_all
#print axioms Rainbow.Shared.finance_all
#check Rainbow.Shared.first_component
#print axioms Rainbow.Shared.first_component
#check Rainbow.Shared.last_at
#print axioms Rainbow.Shared.last_at
#check Rainbow.Shared.last_component
#print axioms Rainbow.Shared.last_component
#check Folio.Book.count_same
#print axioms Folio.Book.count_same
#check Folio.Book.row_palette
#print axioms Folio.Book.row_palette
#check Folio.Book.few_light
#print axioms Folio.Book.few_light
#check Folio.Book.small_row
#print axioms Folio.Book.small_row
#check Folio.Book.mem_sel
#print axioms Folio.Book.mem_sel
#check Folio.Book.all_count
#print axioms Folio.Book.all_count
#check Folio.Book.smaller
#print axioms Folio.Book.smaller
#check Folio.Book.split_count
#print axioms Folio.Book.split_count
#check Folio.Book.swap_count
#print axioms Folio.Book.swap_count
#check Folio.Book.times
#print axioms Folio.Book.times
#check Folio.Book.below
#print axioms Folio.Book.below
#check Folio.Book.by_label
#print axioms Folio.Book.by_label
#check Folio.Book.freq_sum
#print axioms Folio.Book.freq_sum
#check Folio.Book.mem_pop
#print axioms Folio.Book.mem_pop
#check Folio.Book.pop_bound
#print axioms Folio.Book.pop_bound
#check Folio.Book.total_rows
#print axioms Folio.Book.total_rows
#check Folio.Book.both
#print axioms Folio.Book.both
#check Rainbow.Shared.combine
#print axioms Rainbow.Shared.combine
#check Rainbow.Shared.batch
#print axioms Rainbow.Shared.batch
#check Rainbow.Shared.restrict
#print axioms Rainbow.Shared.restrict
#check Rainbow.Shared.project_upper
#print axioms Rainbow.Shared.project_upper
#check Folio.Book.bright_size
#print axioms Folio.Book.bright_size
#check Folio.Book.cap_many
#print axioms Folio.Book.cap_many
#check Folio.Book.star_fiber
#print axioms Folio.Book.star_fiber
#check Folio.Book.short_lists
#print axioms Folio.Book.short_lists
#check Folio.Book.unlisted
#print axioms Folio.Book.unlisted
#check Rainbow.Cascade.Live.charge
#print axioms Rainbow.Cascade.Live.charge
#check Rainbow.Cascade.Live.locked
#print axioms Rainbow.Cascade.Live.locked
#check Rainbow.Cascade.flexible
#print axioms Rainbow.Cascade.flexible
#check Rainbow.Shared.rate_pos
#print axioms Rainbow.Shared.rate_pos
#check Rainbow.Shared.rate_covers
#print axioms Rainbow.Shared.rate_covers
#check Rainbow.Shared.choose_width
#print axioms Rainbow.Shared.choose_width
#check Rainbow.Shared.pay_rows
#print axioms Rainbow.Shared.pay_rows
#check Rainbow.Shared.at_width
#print axioms Rainbow.Shared.at_width
#check Folio.Routes.weighted_cover
#print axioms Folio.Routes.weighted_cover
#check Folio.Routes.weighted_tail
#print axioms Folio.Routes.weighted_tail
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
