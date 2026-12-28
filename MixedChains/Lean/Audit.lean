import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#eval IO.println "MAIN BEGIN"
#print Rainbow.ChainRate.loose
#print Rainbow.Matches
#print Rainbow.Loose.Row
#print Rainbow.Loose.Batch
#print Rainbow.Loose.Has
#print Rainbow.Loose.Works
#print Rainbow.Loose.G
#print Rainbow.Loose.dep
#print Rainbow.Loose.Profile
#print Rainbow.Loose.Fits
#print Rainbow.Loose.rank
#print Rainbow.Loose.stage
#print Rainbow.Loose.capacity
#print Rainbow.Loose.tasks
#print Rainbow.Loose.size
#print Rainbow.Loose.rootAt
#print Rainbow.Loose.value
#print Rainbow.Loose.unit
#print Rainbow.Loose.slot
#print Rainbow.Loose.upperFactor
#print Rainbow.Loose.Full
#print Rainbow.Packing.Strong
#print Rainbow.Packing.Stock
#print Rainbow.Long.Run
#print Rainbow.Packing.Piece
#print Rainbow.Packing.Twin
#check Rainbow.Loose.cover
#check Rainbow.Loose.sizeAt
#check Rainbow.Loose.prefixStop
#check Rainbow.Loose.topStop
#check Rainbow.Loose.depthTop
#check Rainbow.Loose.cutStop
#check Rainbow.Loose.block
#check Rainbow.Loose.centre
#check Rainbow.Loose.centrePeak
#check Rainbow.Loose.funds
#check Rainbow.Loose.nextRow
#check Rainbow.Loose.afterDrop
#check Rainbow.Loose.assemble
#check Rainbow.Loose.common
#check Rainbow.Loose.Row.inside
#check Rainbow.Loose.Row.change
#check Rainbow.Loose.Batch.first
#check Rainbow.Loose.Batch.prefix
#check Rainbow.Loose.Batch.hit
#check Rainbow.Loose.pieceRow
#check Rainbow.Loose.firstRow
#check Rainbow.Loose.ranked
#check Rainbow.Loose.repeated
#check Rainbow.Loose.flatFits
#check Rainbow.Loose.pairLaw
#check Rainbow.Loose.even
#check Rainbow.Loose.odd
#check Rainbow.Loose.rootPow
#check Rainbow.Loose.phase
#check Rainbow.Loose.fundAll
#check Rainbow.Loose.auxRate
#check Rainbow.Loose.stockBoth
#check Rainbow.Loose.tasksNE
#check Rainbow.Loose.taskPos
#check Rainbow.Loose.fits_iff
#check Rainbow.Loose.dilate
#check Rainbow.Loose.breakPoint
#check Rainbow.Loose.capScale
#check Rainbow.Loose.window
#check Rainbow.Loose.below
#check Rainbow.Loose.above
#check Rainbow.Loose.readSize
#check Rainbow.Loose.mixedLaw
#eval IO.println "MAIN END"
#check Rainbow.Loose.cover
#print axioms Rainbow.Loose.cover
#check Rainbow.Loose.sizeAt
#print axioms Rainbow.Loose.sizeAt
#check Rainbow.Loose.prefixStop
#print axioms Rainbow.Loose.prefixStop
#check Rainbow.Loose.topStop
#print axioms Rainbow.Loose.topStop
#check Rainbow.Loose.depthTop
#print axioms Rainbow.Loose.depthTop
#check Rainbow.Loose.cutStop
#print axioms Rainbow.Loose.cutStop
#check Rainbow.Loose.block
#print axioms Rainbow.Loose.block
#check Rainbow.Cascade.freeRows
#print axioms Rainbow.Cascade.freeRows
#check Rainbow.Cascade.freeBank
#print axioms Rainbow.Cascade.freeBank
#check Rainbow.Packing.payFirst
#print axioms Rainbow.Packing.payFirst
#check Rainbow.Packing.nextJoint
#print axioms Rainbow.Packing.nextJoint
#check Rainbow.Packing.runWidth
#print axioms Rainbow.Packing.runWidth
#check Rainbow.Packing.populationBound
#print axioms Rainbow.Packing.populationBound
#check Rainbow.Loose.centre
#print axioms Rainbow.Loose.centre
#check Rainbow.Loose.centrePeak
#print axioms Rainbow.Loose.centrePeak
#check Rainbow.ascending_size
#print axioms Rainbow.ascending_size
#check Rainbow.fillOutside
#print axioms Rainbow.fillOutside
#check Rainbow.Cascade.zeroCharge
#print axioms Rainbow.Cascade.zeroCharge
#check Rainbow.Cascade.avoid
#print axioms Rainbow.Cascade.avoid
#check Rainbow.Cascade.payCore
#print axioms Rainbow.Cascade.payCore
#check Rainbow.deletionLeast
#print axioms Rainbow.deletionLeast
#check Rainbow.clearing
#print axioms Rainbow.clearing
#check Rainbow.clearUpper
#print axioms Rainbow.clearUpper
#check Rainbow.original
#print axioms Rainbow.original
#check Rainbow.finance
#print axioms Rainbow.finance
#check Rainbow.totalGroup
#print axioms Rainbow.totalGroup
#check Rainbow.Cascade.atPeak
#print axioms Rainbow.Cascade.atPeak
#check Rainbow.Cascade.deepUpper
#print axioms Rainbow.Cascade.deepUpper
#check Rainbow.Packing.uniqueRank
#print axioms Rainbow.Packing.uniqueRank
#check Rainbow.Packing.narrow
#print axioms Rainbow.Packing.narrow
#check Rainbow.Packing.square
#print axioms Rainbow.Packing.square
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
#check Rainbow.Long.factorMin
#print axioms Rainbow.Long.factorMin
#check Rainbow.Loose.funds
#print axioms Rainbow.Loose.funds
#check Rainbow.Loose.nextRow
#print axioms Rainbow.Loose.nextRow
#check Rainbow.Loose.afterDrop
#print axioms Rainbow.Loose.afterDrop
#check Rainbow.Loose.assemble
#print axioms Rainbow.Loose.assemble
#check Rainbow.Loose.common
#print axioms Rainbow.Loose.common
#check Rainbow.Packing.Twin.expand
#print axioms Rainbow.Packing.Twin.expand
#check Rainbow.Packing.Piece.expand
#print axioms Rainbow.Packing.Piece.expand
#check Rainbow.Packing.survivingEdge
#print axioms Rainbow.Packing.survivingEdge
#check Rainbow.Packing.findPiece
#print axioms Rainbow.Packing.findPiece
#check Rainbow.Packing.greedy
#print axioms Rainbow.Packing.greedy
#check Rainbow.Packing.feePos
#print axioms Rainbow.Packing.feePos
#check Rainbow.Packing.costPos
#print axioms Rainbow.Packing.costPos
#check Rainbow.Packing.reindex
#print axioms Rainbow.Packing.reindex
#check Rainbow.Packing.whole
#print axioms Rainbow.Packing.whole
#check Rainbow.Packing.grid
#print axioms Rainbow.Packing.grid
#check Rainbow.Packing.Grid.rates
#print axioms Rainbow.Packing.Grid.rates
#check Rainbow.Long.centralFan
#print axioms Rainbow.Long.centralFan
#check Rainbow.Long.hierarchy
#print axioms Rainbow.Long.hierarchy
#check Rainbow.Packing.prices
#print axioms Rainbow.Packing.prices
#check Rainbow.Packing.Grid.payable
#print axioms Rainbow.Packing.Grid.payable
#check Rainbow.Packing.hard
#print axioms Rainbow.Packing.hard
#check Rainbow.Packing.Strong.pack
#print axioms Rainbow.Packing.Strong.pack
#check Rainbow.Packing.window
#print axioms Rainbow.Packing.window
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
#check Rainbow.Packing.mem_roots
#print axioms Rainbow.Packing.mem_roots
#check Rainbow.Packing.ordinary
#print axioms Rainbow.Packing.ordinary
#check Rainbow.Packing.transfer
#print axioms Rainbow.Packing.transfer
#check Rainbow.Packing.freshUp
#print axioms Rainbow.Packing.freshUp
#check Rainbow.Packing.unmask
#print axioms Rainbow.Packing.unmask
#check Rainbow.Packing.mask_mass
#print axioms Rainbow.Packing.mask_mass
#check Rainbow.Cascade.splitPieces
#print axioms Rainbow.Cascade.splitPieces
#check Rainbow.Cascade.prepay
#print axioms Rainbow.Cascade.prepay
#check Rainbow.Cascade.reflectRows
#print axioms Rainbow.Cascade.reflectRows
#check Rainbow.Loose.Row.inside
#print axioms Rainbow.Loose.Row.inside
#check Rainbow.Loose.Row.change
#print axioms Rainbow.Loose.Row.change
#check Rainbow.Loose.Batch.first
#print axioms Rainbow.Loose.Batch.first
#check Rainbow.Loose.Batch.prefix
#print axioms Rainbow.Loose.Batch.prefix
#check Rainbow.Loose.Batch.hit
#print axioms Rainbow.Loose.Batch.hit
#check Rainbow.Loose.pieceRow
#print axioms Rainbow.Loose.pieceRow
#check Rainbow.Loose.firstRow
#print axioms Rainbow.Loose.firstRow
#check Rainbow.Loose.ranked
#print axioms Rainbow.Loose.ranked
#check Rainbow.Loose.repeated
#print axioms Rainbow.Loose.repeated
#check Rainbow.Loose.flatFits
#print axioms Rainbow.Loose.flatFits
#check Rainbow.Loose.pairLaw
#print axioms Rainbow.Loose.pairLaw
#check Rainbow.Loose.even
#print axioms Rainbow.Loose.even
#check Rainbow.Loose.odd
#print axioms Rainbow.Loose.odd
#check Rainbow.Loose.rootPow
#print axioms Rainbow.Loose.rootPow
#check Rainbow.Loose.phase
#print axioms Rainbow.Loose.phase
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Packing.positive
#print axioms Rainbow.Packing.positive
#check Rainbow.Packing.basePrice
#print axioms Rainbow.Packing.basePrice
#check Rainbow.Packing.upperCover
#print axioms Rainbow.Packing.upperCover
#check Rainbow.Packing.Twin.root
#print axioms Rainbow.Packing.Twin.root
#check Rainbow.Packing.Twin.run
#print axioms Rainbow.Packing.Twin.run
#check Rainbow.Packing.Twin.size
#print axioms Rainbow.Packing.Twin.size
#check Rainbow.Packing.Piece.size
#print axioms Rainbow.Packing.Piece.size
#check Rainbow.Packing.Pack.size
#print axioms Rainbow.Packing.Pack.size
#check Rainbow.Packing.Twin.keep
#print axioms Rainbow.Packing.Twin.keep
#check Rainbow.Packing.Piece.keep
#print axioms Rainbow.Packing.Piece.keep
#check Rainbow.Packing.hit
#print axioms Rainbow.Packing.hit
#check Rainbow.Packing.twinAt
#print axioms Rainbow.Packing.twinAt
#check Rainbow.Packing.glue
#print axioms Rainbow.Packing.glue
#check Rainbow.Loose.fundAll
#print axioms Rainbow.Loose.fundAll
#check Rainbow.Loose.auxRate
#print axioms Rainbow.Loose.auxRate
#check Rainbow.Loose.stockBoth
#print axioms Rainbow.Loose.stockBoth
#check Rainbow.Packing.total
#print axioms Rainbow.Packing.total
#check Rainbow.Packing.capMass
#print axioms Rainbow.Packing.capMass
#check Rainbow.Packing.fromStock
#print axioms Rainbow.Packing.fromStock
#check Rainbow.Packing.reservoir
#print axioms Rainbow.Packing.reservoir
#check Rainbow.Long.depthConflict
#print axioms Rainbow.Long.depthConflict
#check Rainbow.Long.depthRows
#print axioms Rainbow.Long.depthRows
#check Rainbow.Long.truncate
#print axioms Rainbow.Long.truncate
#check Rainbow.Long.limitedProfile
#print axioms Rainbow.Long.limitedProfile
#check Rainbow.Long.deny
#print axioms Rainbow.Long.deny
#check Rainbow.Long.oneRoot
#print axioms Rainbow.Long.oneRoot
#check Rainbow.Loose.tasksNE
#print axioms Rainbow.Loose.tasksNE
#check Rainbow.Loose.taskPos
#print axioms Rainbow.Loose.taskPos
#check Rainbow.Loose.fits_iff
#print axioms Rainbow.Loose.fits_iff
#check Rainbow.Loose.dilate
#print axioms Rainbow.Loose.dilate
#check Rainbow.Loose.breakPoint
#print axioms Rainbow.Loose.breakPoint
#check Rainbow.Loose.capScale
#print axioms Rainbow.Loose.capScale
#check Rainbow.Loose.window
#print axioms Rainbow.Loose.window
#check Rainbow.Loose.below
#print axioms Rainbow.Loose.below
#check Rainbow.Loose.above
#print axioms Rainbow.Loose.above
#check Rainbow.Loose.readSize
#print axioms Rainbow.Loose.readSize
#check Rainbow.Loose.mixedLaw
#print axioms Rainbow.Loose.mixedLaw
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
#check Rainbow.Cascade.innerCut
#print axioms Rainbow.Cascade.innerCut
#check Rainbow.Packing.nestedCuts
#print axioms Rainbow.Packing.nestedCuts
#check Rainbow.Packing.upperRoots
#print axioms Rainbow.Packing.upperRoots
#check Rainbow.Packing.select
#print axioms Rainbow.Packing.select
#check Rainbow.Packing.poolSize
#print axioms Rainbow.Packing.poolSize
#check Rainbow.Packing.twiceOrdered
#print axioms Rainbow.Packing.twiceOrdered
#check Rainbow.Packing.mem_ordered
#print axioms Rainbow.Packing.mem_ordered
#check Rainbow.Packing.refinePool
#print axioms Rainbow.Packing.refinePool
#check Rainbow.Packing.Stops.bound
#print axioms Rainbow.Packing.Stops.bound
#check Rainbow.Packing.poolCover
#print axioms Rainbow.Packing.poolCover
#check Rainbow.Packing.least
#print axioms Rainbow.Packing.least
#check Rainbow.Packing.largeOrders
#print axioms Rainbow.Packing.largeOrders
#check Rainbow.Packing.fails
#print axioms Rainbow.Packing.fails
#check Rainbow.Packing.bracket
#print axioms Rainbow.Packing.bracket
#check Rainbow.Packing.twoSided
#print axioms Rainbow.Packing.twoSided
#check Rainbow.Packing.powerLaw
#print axioms Rainbow.Packing.powerLaw
#check Rainbow.Cascade.Live.charge
#print axioms Rainbow.Cascade.Live.charge
#check Rainbow.Cascade.Live.locked
#print axioms Rainbow.Cascade.Live.locked
#check Rainbow.Cascade.flexible
#print axioms Rainbow.Cascade.flexible
#check Rainbow.stretchPos
#print axioms Rainbow.stretchPos
#check Rainbow.inflationPos
#print axioms Rainbow.inflationPos
#check Rainbow.entryPos
#print axioms Rainbow.entryPos
#check Rainbow.lossPos
#print axioms Rainbow.lossPos
#check Rainbow.squareAbove
#print axioms Rainbow.squareAbove
#check Rainbow.selectScale
#print axioms Rainbow.selectScale
#print Rainbow.Loose.cover
#print Rainbow.Loose.sizeAt
#print Rainbow.Loose.prefixStop
#print Rainbow.Loose.topStop
#print Rainbow.Loose.depthTop
#print Rainbow.Loose.cutStop
#print Rainbow.Loose.block
#print Rainbow.Loose.centre
#print Rainbow.Loose.centrePeak
#print Rainbow.Loose.funds
#print Rainbow.Loose.nextRow
#print Rainbow.Loose.afterDrop
#print Rainbow.Loose.assemble
#print Rainbow.Loose.common
#print Rainbow.Loose.Row.inside
#print Rainbow.Loose.Row.change
#print Rainbow.Loose.Batch.first
#print Rainbow.Loose.Batch.prefix
#print Rainbow.Loose.Batch.hit
#print Rainbow.Loose.pieceRow
#print Rainbow.Loose.firstRow
#print Rainbow.Loose.ranked
#print Rainbow.Loose.repeated
#print Rainbow.Loose.flatFits
#print Rainbow.Loose.pairLaw
#print Rainbow.Loose.even
#print Rainbow.Loose.odd
#print Rainbow.Loose.rootPow
#print Rainbow.Loose.phase
#print Rainbow.Loose.fundAll
#print Rainbow.Loose.auxRate
#print Rainbow.Loose.stockBoth
#print Rainbow.Loose.tasksNE
#print Rainbow.Loose.taskPos
#print Rainbow.Loose.fits_iff
#print Rainbow.Loose.dilate
#print Rainbow.Loose.breakPoint
#print Rainbow.Loose.capScale
#print Rainbow.Loose.window
#print Rainbow.Loose.below
#print Rainbow.Loose.above
#print Rainbow.Loose.readSize
#print Rainbow.Loose.mixedLaw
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
