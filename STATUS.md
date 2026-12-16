# Proof status and correspondence

The three unconditional results in [MainResult.lean](ListEFL/MainResult.lean)
prove Theorem 1.1, the minimum-size formulation and Corollary 1.2.
The declarations in [Solution.lean](Solution.lean) restate the conclusions
with every combinatorial condition expanded. They can be read independently
in [Challenge.lean](Challenge.lean).

## Logical structure

For $N=tn$, [Finite](ListEFL/FiniteInstances.lean#L634) reduces the problem to
families of more than $N$ copies with exact lists, fewer colours than
copies, and a short edge. A failure for arbitrarily large orders gives a
sequence of unsolved instances. The proof of
[Theorem 5.1](ListEFL/StructuralAlternative.lean#L166) selects a strictly increasing
subsequence satisfying one of three alternatives. The [quantitative
argument](docs/PartI.md) explains the variation, price and rounding estimates.

[Completion](ListEFL/StructuralAlternative.lean#L246) makes the logical step explicit.

```lean
BoundedCodegree ↔ CommonCompletion ∧ MixedCompletion ∧ FractionalCompletion
```

For each alternative a single solved term contradicts the original sequence.
The order at index $j$ is at least $j+1$. The common and mixed errors are
bounded using the tolerance $1/(j+1)$, and the fractional alternative has
two fixed positive parameters. The multiplicities may vary without bound.

| Alternative | Proof of completion | Main arguments |
| --- | --- | --- |
| Common | [Repair.common](ListEFL/RepairComplete.lean#L932) | [Initial colouring](docs/CommonStart.md), [exchanges](docs/Exchange.md), [dense colouring](docs/Dense.md) |
| Mixed | [mixed_completion](ListEFL/MixedCompletion.lean#L879) | [Private palette](docs/PrivateGap.md), [earlier choices](docs/Earlier.md), [last graph](docs/Mixed.md), [parameter bounds](docs/Sizing.md) |
| Fractional | [Flow.Division.fractional](ListEFL/FlowAlternative.lean#L814) | [Preliminary colouring, matching and graph completion](docs/Fractional.md), [order thresholds](ListEFL/FlowAlternative.lean#L661), [variation estimates](ListEFL/FlowAlternative.lean#L751) |

The final proof term for `ListEFL.bounded_codegree` is
`Repair.reduce Flow.Division.fractional`. The first factor uses the
complete graph extension theorem and the common and mixed case proofs.
The second discharges the fractional alternative. The earlier implication
and equivalence lemmas remain useful intermediate results. Their
hypotheses are discharged in the final proof.

## Differences from the manuscript

* Finite families use labelled copies. Degree and codegree count selected
  indices. An edge of size zero has no neighbours. Singletons are restored
  individually. The main result imposes no minimum edge size.
* Section 5 uses a finite separation argument including equality multipliers
  for the row sums. The [pair-sum rounding](docs/Rounding.md) uses factors
  6 and 7 in the corresponding estimates. The trichotomy is used on
  [reduced instances](ListEFL/FiniteInstances.lean#L634).
* In Sections 6 and 7 several choices are made by controlling simultaneous
  sums of costs. For a nonempty prefix the proof uses the [ordering](docs/Order.md),
  [disjoint pairs](docs/Prefix.md) and [two sampled groups](docs/Band.md).
  The [weighted matching](docs/Flow.md) and [joint estimates](docs/Joint.md) supply
  the required tests directly. The general polynomial matching theorem
  cited in the manuscript is unnecessary for this proof.
* In Section 8 the design input follows from [sparse extension](docs/Complete.md).
  The [Latin square](docs/Latin.md) and [bipartite](docs/Cross.md) constructions
  allow the proof to work without a general labelled decomposition theorem.
* Section 9 uses a quadratic minimization to select receivers and an
  [exchange argument](docs/Exchange.md) to meet the requests. The proof permits
  a row to serve requests at both endpoints.
* In Section 10 the proof of [Lemma 10.2](docs/PrivateGap.md) uses cyclic
  labelling, balanced assignments and switches. It combines later private
  and common requests and proves a [matching estimate](docs/Charges.md)
  by exchanges.

The project proves the three stated results and the auxiliary facts used
by the formal argument. It leaves the manuscript's optional alternative
proofs and the full statements of external theorems outside this scope.
For the separate scopes of statement, dependency and replay checks see
[Verification](verification/README.md).

## Correspondence with the manuscript

| Step | What is proved | Lean source |
| --- | --- | --- |
| Theorem 1.1 and its reduction | Equivalence of the degree-capped and minimum-size forms. Codegree one is equivalent to linearity for these copies. | [Statement](ListEFL/Statement.lean), [Reduction](ListEFL/Reduction.lean#L271) |
| Theorem 1.1 and Corollary 1.2 | All three formulations with no extra hypotheses. | [MainResult](ListEFL/MainResult.lean), [Solution](Solution.lean) |
| Theorem 7.1 | Uniform order bound for fractional instances. | [Full guide](docs/Fractional.md), [FlowAlternative](ListEFL/FlowAlternative.lean#L814) |
| Critical subfamilies | List truncation, lower bounds on neighbours, strict Hall deficiency and finite palette reduction. | [Greedy](ListEFL/Reduction.lean#L14), [Palette](ListEFL/FiniteInstances.lean#L113), [Finite](ListEFL/FiniteInstances.lean#L634) |
| Two unconditional cases | Local and global capacities, bounded degree and large minimum edge size. | [Counting](ListEFL/Reduction.lean#L162), [SpecialCases](ListEFL/FiniteInstances.lean#L223) |
| (5.1) and (5.2) | Minimizing palettes, variation, local slack and the bounds on missing positions and listed incidences. | [Deficits](ListEFL/FiniteInstances.lean#L14), [Variation](ListEFL/PriceEstimates.lean#L11), [Positions](ListEFL/PriceEstimates.lean#L517) |
| (5.3) or small dual cost | Separation including row equalities, perturbations in a box, weights or nonnegative prices with $tP_R=1$. | [Separation](ListEFL/FiniteInstances.lean#L346), [Box](ListEFL/FiniteInstances.lean#L424), [Fractional](ListEFL/FiniteInstances.lean#L506), [Certificate](ListEFL/PriceEstimates.lean#L106) |
| Error before (5.4) | The total unordered error is at most $2N^2(D+2F)$. The ordered total counts each real and vacant position twice. | [PriceError](ListEFL/PriceEstimates.lean#L220), [TotalError](ListEFL/PriceEstimates.lean#L349), [ErrorSum](ListEFL/PriceEstimates.lean#L753) |
| (5.4) | A factor of 2 works in the comparison for real and vacant positions. | [Anchor](ListEFL/PriceEstimates.lean#L396), [AnchorEstimate](ListEFL/PriceEstimates.lean#L645) |
| Price concentration | An anchor with small total truncated price gap, the exceptional-set bound and $D_{\rm miss}<64\tau nN$. | [Concentration](ListEFL/PairRounding.lean#L15), [Missing](ListEFL/PairRounding.lean#L110) |
| Rounding | Cost at most $6E/m$ and a factor of seven in discrepancy. | [Rounding](ListEFL/PairRounding.lean#L185), [Averaging](ListEFL/PairRounding.lean#L272), [PairSums](ListEFL/PairRounding.lean#L387) |
| Common and private sets | Clipping on all vertices, rounding each colour and the exact discrepancy identity. | [Clipping](ListEFL/PairRounding.lean#L489), [Patterns](ListEFL/PairRounding.lean#L649) |
| Common palette | A large common part can be extended or trimmed. Small average variation yields one common centre. | [Common](ListEFL/PairRounding.lean#L759), [LowVariation](ListEFL/StructuralAlternative.lean#L11) |
| Theorem 5.1 | A quantitative finite alternative and a subsequence with fixed parameters on the reduced instances. | [Alternatives](ListEFL/StructuralAlternative.lean#L103), [TheoremF](ListEFL/StructuralAlternative.lean#L166) |
| Section 1.3 | The matching bound for colourings with a common list of size $k$. | [Sharpness](ListEFL/FurtherResults.lean#L83) |
| Lemma 6.1 | One test for all later exclusions. | [Exclusions](ListEFL/PrivateColouring.lean#L1120) |
| Lemma 6.2 | Exact finite parity adjustment by capacity matching and pairing. | [OddColumns](ListEFL/PrivateColouring.lean#L164), [PairOmissions](ListEFL/PrivateColouring.lean#L24), [Parity](ListEFL/PrivateColouring.lean#L768) |
| Section 6.3.1 | Ordered count on an arbitrary vertex subset. | [Truncation](ListEFL/HigherEdges.lean#L915) |
| Sections 8.1 and 8.3 | Integer span by a quotient-group argument, local density and extraction of a colouring from an integral decomposition. | [Lattice](ListEFL/SignedDesigns.lean#L259), [Density](ListEFL/SignedDesigns.lean#L408), [Decomposition](ListEFL/SignedDesigns.lean#L473) |
| Sections 4, 8 and 10 | Finite lopsided local lemma and forcing specified images in a family of permutations. | [LocalLemma](ListEFL/PrivateColouring.lean#L1304), [Permutation](ListEFL/PrivateColouring.lean#L1396) |
| Sections 9 and 10, special cases | Cyclic labels, simultaneous shifts, Hall's theorem for private entries, actual colouring at small common cost and at zero mixed error. | [Cyclic](ListEFL/BalancedDesign.lean#L675), [Transfer](ListEFL/BalancedDesign.lean#L734), [ExactCases](ListEFL/BalancedDesign.lean#L854) |
| Sections 8.2 and 8.3 | Quota-controlled removal, exact extension and the fixed multiplicity reduction. | [Prune](ListEFL/RandomTransfers.lean#L1859), [Pruned](ListEFL/SignedDesigns.lean#L15), [Cutoff](ListEFL/SignedDesigns.lean#L162), [Support](ListEFL/SignedDesigns.lean#L562), [DesignInput](ListEFL/SignedDesigns.lean#L906) |
| Section 8.4 | Uniform bounds on the group sizes, vertex demands and unsuitable groups. | [Partition](ListEFL/SignedDesigns.lean#L1039), [Suitability](ListEFL/SignedDesigns.lean#L1262) |
| Section 8.5 | Deterministic labels, paired transfers from prefix parities, packing of alternating paths and the prescribed group degrees. | [BalancedLabels](ListEFL/RandomTransfers.lean#L17), [Requests](ListEFL/RandomTransfers.lean#L1747), [Correction](ListEFL/RandomTransfers.lean#L1374), [Allocate](ListEFL/UniformDense.lean#L632) |
| Theorem 8.2 | One threshold for all positive multiplicities using the proved design result. | [DenseReduction](ListEFL/UniformDense.lean#L777), [LargeScale](ListEFL/UniformDense.lean#L1087), [UniformDense](ListEFL/UniformDense.lean#L1152), [TheoremA](ListEFL/MixedPreparation.lean#L12) |
| Section 8.6 | Events with many prescribed images, symmetric sums, quantitative incidence tests and bijections between group positions and labelled copies. | [LongEvents](ListEFL/RandomTransfers.lean#L547), [SymmetricSum](ListEFL/RandomTransfers.lean#L635), [Tests](ListEFL/RandomTransfers.lean#L703), [Rare](ListEFL/RandomTransfers.lean#L881), [Copies](ListEFL/RandomTransfers.lean#L1021) |
| Section 8.6, combining groups | Simultaneous distribution of copies and reindexing of the group colourings with their exact demands. | [Groups](ListEFL/RandomTransfers.lean#L1135), [Combine](ListEFL/SignedDesigns.lean#L1164) |
| Lemma 10.2, private colours | Weights for events in one or two coordinates, conflict bounds, endpoint capacities and an actual colouring. | [Loads](ListEFL/PrivateColouring.lean#L1519), [Conflicts](ListEFL/PrivateColouring.lean#L1709), [Private](ListEFL/PrivateColouring.lean#L1918), [Orientation](ListEFL/PrivateColouring.lean#L279), [Finish](ListEFL/PrivateColouring.lean#L2047) |
| Lemma 10.2, reserved rows | Grid construction with a sufficient cut estimate for every supergraph. | [Grid](ListEFL/PrivateColouring.lean#L439), [Cuts](ListEFL/PrivateColouring.lean#L542), [Reserve](ListEFL/PrivateColouring.lean#L666) |
| Lemma 10.2, general reduction | Temporary colours, common selection conditional on `Dense`, removal of temporary assignments, balance, uniform integer scales. | [Demands](ListEFL/PrivateColouring.lean#L940), [Residual](ListEFL/SmallPalettes.lean#L13), [Mixed](ListEFL/SmallPalettes.lean#L141), [Scales](ListEFL/SmallPalettes.lean#L193) |
| Section 10, restricted common palette | Perfect matchings, disjoint packing of rows, residual expansion and unconditional mixed list colouring. | [Switch](ListEFL/SmallPalettes.lean#L314), [DenseMatching](ListEFL/SmallPalettes.lean#L419), [Pack](ListEFL/SmallPalettes.lean#L526), [SmallCommon](ListEFL/SmallPalettes.lean#L675) |
| Section 9.1 | Common colours, active sets, exceptional vertices, working lists and the exact total payment for retiring colours. | [NearUniform](ListEFL/CommonPreparation.lean#L639), [NearPayment](ListEFL/CommonPreparation.lean#L413) |
| Sections 9.3–9.4 | Distribution of demand, optimum bounds, route invariants and first expansion with receiver exclusions. | [NearRequestSum](ListEFL/Requests.lean#L703), [ExchangeRoute](ListEFL/ExchangePaths.lean#L821), [NearExpansion](ListEFL/SpecialRequests.lean#L596) |
| Section 9.8 | Greedy colouring outside the palette, explicit surplus, column support, all copy bounds, and application of the last graph theorem using the proved design result. | [NearFront](ListEFL/CommonCompletion.lean#L1348), [NearAvailability](ListEFL/CommonCompletion.lean#L846), [CommonCompletion](ListEFL/CommonCompletion.lean#L1461) |
| Section 9.7 | Route losses, cancellation and finite termination for arbitrary multiplicity. | [NearLossEstimate](ListEFL/ExchangeIteration.lean#L626), [NearBalanceStep](ListEFL/ExchangeIteration.lean#L740), [NearTermination](ListEFL/CommonCompletion.lean#L10) |
| Section 9.6 | Regular subgraph on reached vertices, candidate counts, gains and penalties, and the lower bound before route restrictions. | [FactorSelect](ListEFL/RegularFactors.lean#L122), [NearSelected](ListEFL/RegularFactors.lean#L448), [NearSurplus](ListEFL/RegularFactors.lean#L1564) |
| Section 9.5 | Exceptional pairs, reverse charges, full receivers and upper count for charged trials. | [NearSpecialRoute](ListEFL/SpecialRequests.lean#L1051), [NearStartCounts](ListEFL/ExchangeCosts.lean#L448), [NearFullCost](ListEFL/ExchangeCosts.lean#L1142) |
| Section 9.2.3 | Simultaneous weighted colouring, priority assignments and (C6) on both families. | [NearPermanent](ListEFL/CommonReserve.lean#L422), [NearFamilies](ListEFL/CommonReserve.lean#L776) |
| Section 9.2.1 | Higher edges, internal exceptional pairs, support bounds, adaptive prohibitions and simultaneous weighted tests. | [HigherCount](ListEFL/HeldStars.lean#L90), [HigherChoices](ListEFL/HeldStars.lean#L440), [WeightGreedy](ListEFL/HeldStars.lean#L353) |
| Section 9.2.2 | Small reservations, large deficits, Hall completion and combining the held stars with the earlier colouring, under numerical bounds. | [HeldFirst](ListEFL/HigherEdges.lean#L82), [HeldHall](ListEFL/HeldStars.lean#L825), [HeldTogether](ListEFL/HigherEdges.lean#L485), [HigherHeld](ListEFL/HigherEdges.lean#L577) |
| Section 9.8 | Parity, count and assignment of exceptional requests, and restoration from the dense residual problem. | [Available](ListEFL/MixedPreparation.lean#L405), [UniformAvailable](ListEFL/MixedPreparation.lean#L575) |
| Lemma 10.2, all fixed positive private gaps | Unconditional cyclic construction with balanced slots, switches and a residual cut bound. | [SlotBalance](ListEFL/BalancedSlots.lean#L128), [SlotFrame](ListEFL/BalancedSlots.lean#L383), [SlotPath](ListEFL/BalancedSlots.lean#L815), [SlotEnd](ListEFL/BalancedSlots.lean#L901), [PrivateGap](ListEFL/PrivateGap.lean#L366) |
| Section 10.2, initial reference sets | Global and local control of private sizes, exclusions by frequency, low support and trimming. | [RefGlobal](ListEFL/ReferenceSets.lean#L588), [RefPrune](ListEFL/ReferenceSets.lean#L787), [RefPrepare](ListEFL/ReferenceSets.lean#L1059) |
| Section 10.2, held receivers | Simultaneous selection by exchanges and transfer from one minimizing set to all private sets. | [HoldEnergy](ListEFL/HigherEdges.lean#L1276), [HoldDistance](ListEFL/HigherEdges.lean#L1356), [HoldAll](ListEFL/HigherEdges.lean#L1503) |
| Section 10.2, return to actual rows | Classification on labelled rows, partition of the centres and bounds on the new reference sets. | [RefFrame](ListEFL/ReferenceSets.lean#L1253), [RefRecovered](ListEFL/ReferenceSets.lean#L1459), [RefOrganize](ListEFL/ReferenceSets.lean#L1528) |
| Section 10.2 | Optimal integer prices, the bound (M6), the high cost case and recovery of a private set. | [StarPrices](ListEFL/StarClassification.lean#L655), [StarEstimate](ListEFL/StarClassification.lean#L835), [StarBalance](ListEFL/StarClassification.lean#L1092), [StarReconstruct](ListEFL/StarClassification.lean#L1267) |
| Section 10.3, exceptional stars | Tight assignment via Hall, optimality, restoration of unit row sums and bounded cost after deletions. | [StarSupport](ListEFL/StarClassification.lean#L179), [StarIntegral](ListEFL/StarClassification.lean#L265), [StarDeletion](ListEFL/StarClassification.lean#L425), [StarInjection](ListEFL/StarClassification.lean#L1338) |
| Sections 10.3 to 10.6 | Classification of frequent colours, original lists, previous uses, low-support incidences, availability and full completion from numerical bounds. | [HeavyNames](ListEFL/WorkingLists.lean#L1296), [LowSupport](ListEFL/WorkingLists.lean#L867), [WorkingSupply](ListEFL/WorkingLists.lean#L778), [FromWorkingLists](ListEFL/WorkingLists.lean#L1207), [RawGraph](ListEFL/WorkingLists.lean#L1402), [RawStage](ListEFL/FurtherResults.lean#L7) |
| Section 10.4 | A matching estimate by exchanges, assignment of retired colours and construction of even common supports. | [MaxMatching](ListEFL/MixedAccounting.lean#L397), [RichEnds](ListEFL/MixedAccounting.lean#L500), [MatchingCount](ListEFL/MixedAccounting.lean#L623), [Retirement](ListEFL/MixedAccounting.lean#L736), [MixedParity](ListEFL/MixedAccounting.lean#L855) |
| Sections 10.4 and 10.5 | Surplus, inactive incidences, capped candidate counts, previous uses, matching gains and the combined finite theorem. | [Inactive](ListEFL/MixedAccounting.lean#L8), [CappedMass](ListEFL/MixedAccounting.lean#L93), [MassBound](ListEFL/MixedAccounting.lean#L243), [MixedAccounting](ListEFL/MixedAccounting.lean#L956), [FromCharges](ListEFL/WorkingLists.lean#L598), [ChargeStage](ListEFL/WorkingLists.lean#L639) |
| Section 10.5.1 | Finite Bernoulli weights, local alteration, degree and class bounds, preservation of eligible rows and elimination of the deficit. | [Sampling](ListEFL/DeficitRepair.lean#L13), [Alteration](ListEFL/DeficitRepair.lean#L129), [IntegerTests](ListEFL/DeficitRepair.lean#L248), [CandidateTests](ListEFL/DeficitRepair.lean#L542), [CandidateRows](ListEFL/DeficitRepair.lean#L670), [DeficitBudget](ListEFL/DeficitRepair.lean#L844) |
| Section 10.6, private additions | Local receiver quotas, assignments of the added private colours, preservation of old private and common colours, and combination with the selection theorem. | [LocalQuota](ListEFL/MixedTotals.lean#L1153), [Additions](ListEFL/MixedTotals.lean#L1201), [BeforeAdditions](ListEFL/DeficitRepair.lean#L353), [BeforeSelection](ListEFL/DeficitRepair.lean#L957), [DeficitStage](ListEFL/DeficitRepair.lean#L1005) |
| Section 10.6 after the private additions | Surplus accounting, common and private requests, marked rows, residual lists, local bounds and full extension. | [Surplus](ListEFL/MixedTotals.lean#L76), [Aggregate](ListEFL/MixedTotals.lean#L716), [FromTotals](ListEFL/MixedTotals.lean#L856), [Shared](ListEFL/MixedTotals.lean#L1052), [TotalsStage](ListEFL/MixedTotals.lean#L995) |
| Section 10.3 | Triple prohibitions, the higher-edge saving, the joint assignment on all retained rows meeting the exceptional set and the total cost estimate. | [HigherMissing](ListEFL/HigherEdges.lean#L1170), [CrossTogether](ListEFL/ReferenceSets.lean#L380), [EarlierFinish](ListEFL/EarlyAssignment.lean#L1061) |
| Section 10 | Working lists, balanced deletions, promotions, palette revision, all earlier assignments and the final graph with [uniform parameters](docs/Sizing.md). | [EarlierSelect](ListEFL/WorkingLists.lean#L410), [TailSetup](ListEFL/TailEstimates.lean#L1415), [TailScheme](ListEFL/TailEstimates.lean#L1588) |
| Earlier colourings | Restoring the earlier assignments and specifying the preparation statements. | [Stages](ListEFL/MixedPreparation.lean#L636), [Preparation](ListEFL/MixedPreparation.lean#L726) |
| Return to finite instances | The local case proves `Solved` on eligible reduced instances. A colouring of the last graph extends through an earlier colouring with compatible lists. | [Extension](ListEFL/Extension.lean) |
| Main reduction | After solving the mixed case, the common and fractional tasks suffice. | [MixedCompletion](ListEFL/MixedCompletion.lean#L879) |

## Source identity

The manuscript is distributed separately. The SHA-256 digest of the revised
`main_list.tex` used here is
`4a3583b081413f4ccf7984b716edf214fef638a68827a6f6f21186a1e6490138`.
The [supporting results](docs/Supporting.md) give a second index by declaration.
