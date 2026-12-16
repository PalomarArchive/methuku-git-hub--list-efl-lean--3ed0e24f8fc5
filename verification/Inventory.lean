module

/-
Audit only. Inspect each loaded project theorem with Lean's axiom collector.
The three expanded statements are checked separately by Comparator.
-/

import Lean
import all ListEFL.BalancedDesign
import all ListEFL.BalancedSlots
import all ListEFL.BipartiteExtension
import all ListEFL.CentreCompletion
import all ListEFL.CentreRepairs
import all ListEFL.CentreRequests
import all ListEFL.CentreTests
import all ListEFL.CommonCompletion
import all ListEFL.CommonPreparation
import all ListEFL.CommonReserve
import all ListEFL.CompleteHoles
import all ListEFL.CompleteMatchings
import all ListEFL.CriticalPrefix
import all ListEFL.DeficitRepair
import all ListEFL.DesignConclusion
import all ListEFL.EarlyAssignment
import all ListEFL.EdgeOrder
import all ListEFL.ExchangeCosts
import all ListEFL.ExchangeIteration
import all ListEFL.ExchangePaths
import all ListEFL.ExchangeProgress
import all ListEFL.Extension
import all ListEFL.FewCopies
import all ListEFL.FibreEstimates
import all ListEFL.FiniteInstances
import all ListEFL.FlowAlternative
import all ListEFL.FractionalDivision
import all ListEFL.FractionalRows
import all ListEFL.FurtherResults
import all ListEFL.HeldStars
import all ListEFL.HigherCompletion
import all ListEFL.HigherEdges
import all ListEFL.HigherRepairs
import all ListEFL.JointEstimates
import all ListEFL.LatinPreparation
import all ListEFL.LatinRepairs
import all ListEFL.LatinTrades
import all ListEFL.LayerConstruction
import all ListEFL.MainResult
import all ListEFL.Matching
import all ListEFL.MixedAccounting
import all ListEFL.MixedCompletion
import all ListEFL.MixedPreparation
import all ListEFL.MixedTotals
import all ListEFL.PairRounding
import all ListEFL.PrefixAssignments
import all ListEFL.PrefixSampling
import all ListEFL.PreliminaryColouring
import all ListEFL.PriceEstimates
import all ListEFL.PrivateColouring
import all ListEFL.PrivateGap
import all ListEFL.RandomTransfers
import all ListEFL.Reduction
import all ListEFL.ReferenceSets
import all ListEFL.RegularFactors
import all ListEFL.RepairComplete
import all ListEFL.Requests
import all ListEFL.RoundRobin
import all ListEFL.ShortPrefix
import all ListEFL.SignedDesigns
import all ListEFL.SmallPalettes
import all ListEFL.SmallReserves
import all ListEFL.SpecialRequests
import all ListEFL.StarClassification
import all ListEFL.StarResidual
import all ListEFL.StarSupply
import all ListEFL.StarTransfers
import all ListEFL.Statement
import all ListEFL.StructuralAlternative
import all ListEFL.Supporting
import all ListEFL.TailEstimates
import all ListEFL.TestBudgets
import all ListEFL.TestFamilies
import all ListEFL.UniformDense
import all ListEFL.Weaving
import all ListEFL.WeightedMatching
import all ListEFL.WorkingLists
import all ListEFL
import all Solution

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut direct : Nat := 0
  let mut unexpected : Nat := 0
  for (m,data) in env.header.moduleNames.zip env.header.moduleData do
    if (`ListEFL).isPrefixOf m || m == `Solution then
      modules := modules + 1
      for decl in data.constants do
        if decl.isTheorem then
          count := count + 1
          if decl.type.isConstOf ``ListEFL.BoundedCodegree then
            direct := direct + 1
            logInfo m!"Direct goal theorem {decl.name}"
          let ax ← collectAxioms decl.name
          if ax.any (fun n => !permitted.contains n) then
            unexpected := unexpected + 1
            logInfo m!"Unexpected dependencies of {decl.name} in {m} are {ax}"
  logInfo m!"Inspected {modules} modules with {count} theorem declarations, {direct} directly typed as the final goal and {unexpected} using other axioms."
  if unexpected != 0 || direct == 0 || modules == 0 || count == 0 then
    throwError "Unexpected axiom dependencies or empty inventory"
