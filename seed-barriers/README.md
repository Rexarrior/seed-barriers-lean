# Seed barriers and ignition windows in bootstrap percolation

Companion Lean 4 development for Aleksandr Rodionov’s *Seed barriers and ignition windows for bootstrap percolation with heterogeneous thresholds*.

The library combines the v59 OpenResearch archive with 34 checked supplemental source bundles. The umbrella module `GTAll.lean` imports the proofs in `GTAll/`. The audit queries the axioms of 2,853 theorem declarations. The [coverage register](docs/coverage.json) maps the base development to the earlier manuscript revision `f7c1005db552d939c219ce0b3690d8bc2ec16670`. The [supplement index](docs/supplements.json) lists the additional declarations and their source archive hashes. The revised arXiv manuscript states the explicit Gaussian center and distinguishes terminal counts by threshold type.

## Reproduction

The toolchain is Lean 4.19.0. Lake pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins its transitive packages in the manifest. From this directory, with the pinned toolchain available on PATH, run the following.

```sh
lake exe cache get
python3 verify.py
```

The first command downloads binary caches and is optional. Lake can compile the dependencies from their pinned source. The verification script builds the library with warnings treated as errors, checks that the audit covers every public theorem, and rejects any transitive axiom outside Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The archive omits compiled files, private caches and toolchain binaries.

## Provenance

The centered-cut and real spectral expansion in `GTAll/Completion.lean` adapt the N1 v3 `Completion.lean` development. The proof here uses the arbitrary positive thresholds and residual-size condition of GT-ALL. The Bernoulli payoff recursion and polynomial second-moment calculation in `GTAll/Rows.lean` adapt N1 v3 `Empirical.lean`. The mark-array construction uses fresh unordered graph edges and private fillers, implements the service rule, and extends the same sampled array to all natural times. The binomial law is checked both as a product-measure pushforward and against its explicit probability mass function. The coordinator contributed the exceptional-coordinate calculation in `GTAll/ExceptionalCost.lean`.

## Fixed-order cancellation

For the theorem in cubic.tex with m = k + 2, the entry points are
`GTAll.FixedOrder.fixed_order` and `GTAll.FixedOrder.leading_seed_margins`.
`PaperData` states the original endpoint conditions and smoothness on the
closed interval, `radius` and `epsilon` use the paper's positive real root
and exact derivative supremum, and `Conclusion` states strict uniqueness,
relative location and height bounds, and the drift margins at the exact
barrier. The second theorem also allows seed fractions set from the leading
height. The index can follow an arbitrary filter, including natural indices
tending to infinity.

## Local cubic fold

The asymptotic theorem in cubic.tex for signed curvature is
`GTAll.CubicFold.cubic_fold`. The constants are quantified before the varying
coefficients and responses. The two-root formula is expressed by every
positive relative tolerance, with both roots and their uniqueness at once.
`GTAll.CubicEndpoint.counterexample_family` proves that the unqualified
finite-index reading of the stationary-point sentence fails even for a
smooth monotone response with values below one. The example obeys the same
moving-parameter hypotheses along a family tending to infinity.

## Accessible prescribed-degree barrier

`GTAll.Prescribed.prescribed_barrier` proves the deterministic lemma on
the full accessible interval. Its constants precede the real mean degree,
finite vertex type, positive degree list and threshold CDF. Both signs of
the deficit, the uniform small-positive-deficit estimates, drift contact,
local quadratic envelope and tail margin are included. `binomial_payoff`
identifies the response recursion with the explicit binomial probability
weights. `moment_as_factorial` identifies the excess-degree moments with
the size-biased factorial moments in the paper.

## Independent monotone paths

The continuum maximal inequality in prescribed-windows.tex is
`GTAll.Path.monotone_paths`. For any finite family of independent paths
it controls the supremum over the entire closed real time interval by
16 times the sum of endpoint second moments. The result includes
measurability and integrability. `GTAll.Path.path_increments` applies
on arbitrary fixed closed subintervals using the actual increment
second moments. The corresponding almost-sure versions,
`monotone_paths_ae` and `path_increments_ae`, allow a common null set of
exceptional paths. Right continuity suffices throughout.

## Finite ER seed center

`GTAll.ERCenter.er_grid` proves that the actual finite binomial seed
heights have a positive maximum and either one interior maximizer or
two adjacent interior maximizers. Every maximizer satisfies the paper's
location estimate, with explicit constants uniform in the threshold law.
`response_integral` identifies the analytic response with the integral
under mathlib's Poisson measure. `response_iterated` and
`response_derivative_bound` hold at every order.
`binomial_poisson` proves the comparison with error at most t p².


`GTAll.ERCenter.er_center` combines the grid and continuous maxima, all
four terms of the seed-height expansion, and the variance of the actual
threshold-count variable on the random graph. Its uniform estimates
apply for all sufficiently large d and all n ≥ d⁵, simultaneously for
all admissible threshold laws. `paper_regime` transfers this bound to
the paper's sequences. `threshold_law_of_atoms` derives all coefficients
from the probability masses and `poisson_crossing_real` identifies the
Poisson crossing event under independent draws.

`PhysicalPeak` supplies strict uniqueness, the d⁻⁷ location error and
the d⁻⁹ seed-height error. `SeedCenter` includes the two-sided optimized
height comparison with absolute bound 4L/d + 16d²/n. Its exact normalized
variance and relative error are evaluated at the least maximizing integer
and the rounded exact center. `random_seed_variance` allows every independent
seed law concentrated on the prescribed cardinality, including uniform
sampling. The variance uses mathlib's probability variance of the latent graph
count, including times past stopping.

## Adaptive revealment after private averaging

`GTAll.Revealment.revealment_after_private_averaging` proves both bounds
in the private-averaging lemma for complex outputs, heterogeneous biased
independent bits, and any independent probability space of private inputs.
The private input selects a decision tree, whose leaves may depend on that
input. The final statement accepts global square-integrability of the
comparison observable on the product space. `query_event` identifies each
address revealment with its actual product probability. `marginal_energy`
expresses the bit difference integral under the marginal on all other bits.

`resample` proves the transcript/output identity by a mass-preserving
involution exchanging the unread coordinates of independent input pairs.
`surviving` identifies the remaining top-degree coefficients, and
`spectral_energy` proves the full degree-weighted Parseval identity.

## Original clocks and adaptive matching

The joint pushforward of original exponential counts is a product of binomial laws. The physical-time mean of inactive ends and the drift integral include uniform fixed-size seeds and heterogeneous thresholds. On the combinatorial side an adaptive, history-dependent reservation rule produces a complete matching. Under a uniform priority ordering the probability of each prescribed perfect matching is the even double factorial divided by the factorial of the number of ends. The stopped active-vertex dynamics and its coupling to physical time are separate obligations in the coverage register.

The physical pairing development proves positivity, absence of ties, and uniformity of the permutation sorting independent exponential times. For every fixed initial assignment it computes the probability of each complete matching on that continuous space. Conditioning on a simple matching preserves the complete initial assignment law for a graphical fixed degree sequence.

## Stopped configuration-model exploration

`GTAll.Clocks.uniform_completed_pairing` verifies lem:fm-clocks. It uses the same clock-sorted schedule for the uniform matching, the stopped queue and graph closure. It constructs the halt time and computes the physical queue at every real time before and at the halt. The two drift expectations integrate exactly the inactive count from that path. `GTAll.ClockQueue.bootstrap_conditioning` proves preservation of the initial assignment law on conditioning this specific completed matching on simplicity. The proof of the named lemma uses exchangeability of ranks. Residual exponential innovations conditional on a time transcript are a separate auxiliary claim in the inventory.

## Uniform fluctuations for fixed seeds

`GTAll.Clocks.fixed_seed_continuum` uses the manuscript's original heterogeneous row laws. It proves the uniform Bernstein part of lem:fm-concentration on the exact grid of N points, including a singleton interval. The center is the expectation given the particular seed set. The without-replacement seed deviation and the stopped-clock maximal inequality are further obligations. `GTAll.Clocks.winner_residuals` gives the one-step random-minimum disintegration for the full remaining vector of exponential clocks.

## Uniform sampling without replacement

`GTAll.SeedDraw.subset_mgf` proves the moment bound by conditioning on the first draw of an actual uniform subset and recursively bounding its remaining sample. `GTAll.Clocks.inactive_concentration` proves both grid terms of lem:fm-concentration on the joint law of exactly a uniformly sampled seeds and all original clock rows, with a 9e/4 uniform deviation threshold for H about its unconditional mean and a vanishing seed term at a=n. The stopped maximal estimate for W is a separate open obligation.

## Physical exponential races and stopped counts

`GTAll.Clocks.reserve_transition_law` proves that after deleting a prescribed reservation the designated winner has the exponential waiting measure of rate m+1 with mass 1/(m+1), independent of the full excess-lifetime vector. `branch_factorization` iterates the law over every finite prescribed branch and arbitrary measurable intervals or sets at each gap. `GTAll.ClockQueue.physical_integral_bounds` gives the pathwise integrating-factor identity and the intensity-squared integral bound on the actual greedy path up to its measurable halt. `GTAll.Clocks.gap_expectation` calculates the compensated exponential expectation over one gap. The full maximal inequality in the adaptive physical filtration is open. The positive-bracket tilt calculation has a separate verified r=0 argument.

## Joint law of the adaptive physical transcript

`GTAll.Clocks.physical_transcript_law` constructs the full product transcript on the original half-end clock array for the actual greedy reservation algorithm. Decoding recovers every paired global label and the original numerical waiting gaps, with deterministic truncation exactly at the physical halt. `GTAll.Clocks.prefix_residual_law` retains the entire independent array of still-available residual clocks after every fixed prefix under history-dependent reservations. The product laws apply to arbitrary measurable joint observations.

## Stopped queue concentration

`GTAll.Clocks.queue_concentration` proves the full three-term bound of
`lem:fm-concentration` on the original sampled seeds, heterogeneous thresholds
and clocks. It controls every time in the real interval through the actual
halt. The proof constructs an explicit first-crossing rule, proves its
likelihood has expectation one, and optimizes the signed crossing estimates.
`queue_parameters` constructs the half-end labeling and maximum degree bound
from any nonempty even degree total. `mean_profile_exact` identifies the center
as the unconditional mean. The zero horizon and the all-seed case are included.
The separate filtered-process compensator and predictable bracket identities in
the prose proof have only their pathwise integral and bracket-bound parts checked.

## Matching multiplicity and the simplicity expansion

`GTAll.GraphPorts.fiber_card` gives the exact number of labeled half-end
pairings realizing a specified graph. `conditioned_graph_atom` proves the
uniform simple graph law for the original adaptive construction. The general
asymptotic enumeration of simple pairings by McKay and Wormald remains open.
It appears as an explicit proposition in `EnumerationInput.lean`.
`GTAll.Enumeration.simplicity_from_mw51` proves the log asymptotic and
the exponential lower bound conditional on that proposition.
`degree_one_exact` proves the exact unrestricted pairing probability one
for lists of maximum degree at most one.

## V18 • maximal inequalities for the independent-edge process

`GTAll.HitTimes.er_empirical_maximal` bounds both the early maximum and the
all-time supremum of the centered nonseed count on the original graph coupling.
The finite first-hit partition proof also applies to arbitrary finite iid
category laws. `parameter_envelope` and `dyadic_budget` prove the binomial
and geometric bounds for the middle time scales. The fixed-margin passage
and terminal-size conclusions for independent edges remain open.

## V19 • endpoint counts and the bootstrap closure

`GTAll.Endpoints.er_terminal` gives the two simultaneous terminal-size
bounds on the original graph with an error equal to the probability of
early extinction plus the two sharp one-sided Hoeffding terms.
`hit_vertices_in_closure` identifies individual hits on this same coupling.
`clock_endpoint_deviation` applies to original clock rows with independent
heterogeneous thresholds. `clock_passage_hits` gives the physical pathwise
inclusion before stopping. The asymptotic probability of passage remains open.

Version 20 proves the full independent-edge fixed-margin theorem in `GTAll.ERFixedMargin.independent_edges`. The finite uniform estimates in `fixed_seed_er` choose both constants before the degree, population, threshold distribution and seed set. The proof combines the exact integer early maximum, a dyadic middle bound, a fixed late margin and the two terminal deviation estimates for the physical graph closure.

## V21 • nested uniform seeds and the threshold-two shortfall

`GTAll.SeedCoupling.segment_law` and `coupled_closure` implement the shared
uniform permutation at every size. `GTAll.Endpoints.typed_shortfall_eventually`
proves the heterogeneous threshold-two endpoint estimate under the original
square-root degree envelope, with constants 2 and beta/4. The prescribed
passage probability remains open.

## V22 • the exponential simplicity probability

`GTAll.Enumeration.direct_physical_lower` proves a finite lower bound
exp(-24 Delta^2) for the original uniform pairing, provided the total
number of ends L is at least 320 Delta^2 and Delta is positive.
`initial_lower_sparse` and `initial_lower_gaussian` give exp(-96 d^2)
for the prescribed regimes of the paper without invoking an external
enumeration theorem. The sharper logarithmic expansion in the first part
of the simplicity lemma remains open.

The typed threshold modules evaluate the original, degree-weighted physical
response with separate threshold measures for every vertex. The theorem
`GTAll.TypedMargin.typed_interval_drifts` selects fixed constants before the
population and proves signed early, middle and late margins. The accompanying
degree expansion proves the regular-case formulas and the near-regular
third factorial-moment estimate. The stochastic passage on the uniform
prescribed simple graph is proved in the v25 modules below.

The prescribed graph event law now accepts arbitrary original clock-row
indexings. The single-interval bound `GTAll.ClockMargins.physical_tile`
uses a common set of constants for early, middle and late intervals.
Its cost is C(1+d²) exp(-c n/d⁵) before conditioning. The early latent
endpoint count has tail exp(-n/d³). These estimates are individual steps
towards both prescribed fixed-margin results.

The named prescribed and typed fixed-margin theorems are
`GTAll.ClockMargins.prescribed_fixed_margins` and
`GTAll.ClockMargins.typed_fixed_margins`. Their common conclusion
`GTAll.ClockMargins.FixedConclusions` spells out both failure events,
including both upper-budget counts jointly, on the uniform labelled
simple-graph law for every deterministic target seed size. The exact
integer reference sizes, full physical-clock passage and conditional
graph transfer are internal theorems. The port indexing exists for
every graphical list by `GTAll.GraphPorts.original_port_index`.
`conditioned_endpoint_limits` and `passage_cost_tends_zero` prove the
vanishing errors under the stated d^7/n regime.

The early-history comparison uses a reversible two-edge switch for a uniform
simple completion after any achievable prefix, with arbitrary predictable
reservation and independent external marks. The finite cost is at most
24 m d/n under the stated degree cap and 4m ≤ M. The same comparison through
a real time h, with the actual decreasing exponential waiting rates, is in
`GTAll.Enumeration.early_history_transfer`. A separate raw physical-clock cap
is proved by `GTAll.ClockQueue.physical_cap`.
The full original-clock and initial-label law is verified in
`GTAll.Enumeration.physical_history_family`. It compares the conditional
and unconditional probabilities of each event tested on the actual exposed
pairs at the real time h. `GTAll.Clocks.raw_innovations` identifies the
joint law of the completed matching and all rate-one waiting innovations;
`GTAll.Enumeration.ceiling_regime` and `horizon_bigO` give the manuscript
time cap and asymptotic order for lem:pw-transfer.

The cubic passage estimates cover exact endpoint counts in both original
graph models, explicit binomial lower tails, the rounded signs at the fold,
the intermediate drift, late drift and early/middle maximal deviations.
`GTAll.CubicPassage.cubic_physical_tile` bounds each early/middle stopped
raw clock interval at the cubic scale. The complete named `thm:cubic-passage` is verified in
`GTAll.CubicPassage.er_cubic_graph` and `prescribed_cubic_family`.
`graphical_physical_index` supplies the original graph representation,
`er_delta_eventually` and `prescribed_delta_eventually` give the three-mark
limits, and `cubic_endpoint_fraction` allows the atom q3 to vary.

Version 30 formalizes the first-contact calendar, ordered bundle replay and the
incident-edge integrals in the all-parent energy appendix. The remaining all-parent contraction obligations
are the identification of the two score statistics with the complete physical
history and their comparison with the maxima over deterministic deletions.
See `GTAll/ServiceHistory.lean`, `GTAll/ServiceParents.lean` and
`GTAll/EnergyCaps.lean`. Earlier versions retain their original archives.

Version 31 completes the all-parent contraction lemma on the original graph's
unfixed undirected edge coordinates. The graph-level entry point is
`GTAll.Service.original_graph_contraction`. It constructs the components of the
fixed threshold-one graph, uses the original seed set and fixed delays, and
takes maxima over deterministic deletions after expectation. The companion
theorems identify the size-weighted component statistic and bound component
entry by the deadline. See `GTAll/OriginalEnergyContraction.lean`,
`GTAll/ServiceComponentScore.lean` and `GTAll/ServiceEntryBound.lean`.

Version 32 verifies further parts of the finite original-edge energy theorem.
The original service events have bounded recursive witnesses. An attained
forced-lower edge record leaves the unread cube independent. The compensated
entry field has an exact rank increment and each disjoint collection of live
edge blocks has the computed second moment. Integration of physical cap failure
over the delays yields the exceptional bound on the original coordinates.
Temporal witness replay and the identification of adaptive rows in the
coupled histories remain open. See `GTAll/PhysicalUnread.lean`,
`GTAll/StoppedRowIsometry.lean` and `GTAll/PhysicalExceptional.lean`.

Version 33 proves service-time monotonicity for the full original graph, the
timed witness property for every capped original service, and equation
(ae-rank) on the original unfixed undirected coordinates. The graph may be
changed arbitrarily outside the extracted support. The cumulative incidence
count is bounded by the original contraction constant Lambda. Direct-root
charging and the full physical upper-row energy calculation remain open.
See `GTAll/TimedHistory.lean`, `GTAll/PhysicalMonotonicity.lean` and
`GTAll/RankLambda.lean`.

Version 34 proves the direct-root energy bound on the original unfixed
edges. Each root is the actual first contact of its component in the capped
upper simulation and has a unique paying edge. The full lower record and
the upper pre-service record jointly determine the next winner. The
additional-source response and the final phase average remain open.
See `GTAll/RootMoment.lean`, `GTAll/PairedReadRecord.lean`, and
`GTAll/SuccessfulCounts.lean`.

Version 35 proves the full finite original-edge energy theorem for the fixed
threshold environment, uniform prescribed-size seeds and an independent
random delay vector. The upper-failure assumption is the joint probability
in edges and delays at each passing seed. The result includes the centered
field and the zero energy of an empty mask. See
`GTAll/OriginalPhaseEnergy.lean`, `GTAll/FrozenEnergy.lean` and
`GTAll/PhysicalField.lean`.
