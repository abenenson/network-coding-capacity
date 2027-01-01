# From the paper to the proofs

[Read the paper](papers/irrational-capacity/irrational-capacity.pdf) or
[open its source](papers/irrational-capacity/irrational-capacity.tex).
The [broadcast target](Verify/Targets.lean) and [two-pair target](Verify/PairTarget.lean)
each state the numerical claims without importing the corresponding headline
theorem. [Verify](Verify.lean) checks the library against them.

## Reading the vertices

[Challenge.lean](Challenge.lean) states that networks with these properties
exist. The library gives both explicitly. See the [broadcast graph](NetworkCoding/Irrational/GroupNetwork/Graph.lean)
and the [two-pair graph](NetworkCoding/Irrational/TwoPair/Graph.lean).
The [existence proofs](NetworkCoding/Irrational/Existence.lean) use those graphs.
Their vertex constructors belong to `GroupNetwork.Role` and `TwoPair.Node`,
respectively. Each name is relative to `NetworkCoding`.

| Paper | Lean |
|---|---|
| Broadcast source for word $z$, sink for request $r$ | `src z`, `dst r` |
| Broadcast encoder $e$ and relay $u$ | `encoder`, `hub` |
| Two-pair sources $A,B$ and sinks $A',B'$ | `src false`, `src true`, `dst false`, `dst true` |
| Hub on the edge from $A$ | `hub` in the two-pair graph |
| Track vertices $x_s,y_s,m_s,n_s,r_s$ | `x s`, `y s`, `mix s`, `out s`, `proc s` |
| Extra tracks $p,q$ | `Sum.inr false`, `Sum.inr true` in `TwoPair.Track` |
| Calculation for an argument set and output for a gate | `compute`, `gate` |

## Theorem 1, clause by clause

The two columns link to the declarations in `NetworkCoding.GroupNetwork`
and `NetworkCoding.TwoPair`. The [code structure](NetworkCoding/Code.lean#L24)
requires positive link width. Its [success fraction](NetworkCoding/Code.lean#L49)
counts inputs on which **all** sinks decode correctly.

| Paper, page 2 | Broadcast network | Two unicast pairs |
|---|---|---|
| Collected statement | [group_network_capacity](NetworkCoding/Irrational/GroupNetwork.lean#L81) | [two_pair_capacity](NetworkCoding/Irrational/TwoPair.lean#L73) |
| Simple acyclic graph and counts | [Graph](NetworkCoding/Irrational/GroupNetwork/Graph.lean#L104-L188) | [Graph](NetworkCoding/Irrational/TwoPair/Graph.lean#L186-L211) |
| Joint success at each length | [success_bound](NetworkCoding/Irrational/GroupNetwork.lean#L42) | [success_bound](NetworkCoding/Irrational/TwoPair/Converse.lean#L287) |
| Positive message length, zero error | [exactRates and exact_capacity](NetworkCoding/Irrational/GroupNetwork.lean#L52-L64) | [exactRates and exact_capacity](NetworkCoding/Irrational/TwoPair.lean#L44-L56) |
| Vanishing joint error | [reliable_capacity](NetworkCoding/Irrational/GroupNetwork.lean#L67) | [reliable_capacity](NetworkCoding/Irrational/TwoPair.lean#L59) |
| Vector-linear codes, zero error | [linear_capacity](NetworkCoding/Irrational/GroupNetwork.lean#L70) | [linear_capacity](NetworkCoding/Irrational/TwoPair.lean#L62) |
| Supremum over alphabets | [capacity](NetworkCoding/Irrational/GroupNetwork.lean#L74) | [capacity](NetworkCoding/Irrational/TwoPair.lean#L66) |
| Integer matrices for every tolerance | [integer_codes](NetworkCoding/Irrational/GroupNetwork/Attainment.lean#L102) | [integer_codes](NetworkCoding/Irrational/TwoPair/Rates.lean#L73) |
| Irrationality | [target_irrational](NetworkCoding/Irrational/GroupNetwork/Attainment.lean#L29) | [target_irrational](NetworkCoding/Irrational/TwoPair/Rates.lean#L31) |
| Strict inequality for each finite perfect code | [nonattainment](NetworkCoding/Irrational/GroupNetwork.lean#L47) | [nonattainment](NetworkCoding/Irrational/TwoPair.lean#L39) |
| Widths 1–25, including width 7 | — | [width_floor and width_seven](NetworkCoding/Irrational/TwoPair/Widths.lean#L126-L139) |
| Widths 1–122, including width 26 | — | [width_floor_extended](NetworkCoding/Irrational/TwoPair/ExtendedWidths.lean#L89) and [width_twenty_six](NetworkCoding/Irrational/TwoPair/Asymmetric.lean#L169) |

Both examples specialize the [matrix and linearity definitions](NetworkCoding/Common.lean#L48-L78)
and the [positive-length rate sets](NetworkCoding/Common.lean#L113-L124).
The [broadcast cells](NetworkCoding/Irrational/GroupNetwork/Counting.lean#L26-L39)
use the common side-information test.

The general [fixed-alphabet API](NetworkCoding/Capacity.lean#L38-L58)
also admits empty messages. Both `fixed_capacity` theorems give the
same value. In the [broadcast](NetworkCoding/Irrational/GroupNetwork/Rates.lean#L59-L70)
and [two-pair](NetworkCoding/Irrational/TwoPair/Rates.lean#L122-L133) definitions
of `reliable`, the alphabet is fixed and the rates converge while joint
success tends to one. In both proofs, a rate strictly above the target
would eventually contradict the finite success bound at an intermediate
rate. The lower bounds use perfect codes.

The extension to finite randomness at the end of §4.3 is in
[Randomized](NetworkCoding/Irrational/Randomized.lean#L20-L47).
Each namespace has a `randomized_success_bound` for an input-independent
finite mixture of codes with the same alphabet and lengths.

## Lemmas 2 and 3

Lemma 2 (§2.2) uses entropy in units of $\log |X|$, with $|X|\ge 2$.
Take the support of the law as the cell. Each request says that two
points agreeing on its side list agree on its output. The structure
`System.Based` records support and units. In both proofs `Q.E id` is
normalized joint entropy and `deficit Q` is eight minus the normalized
entropy of the frames.

| Step | Original list | Modified list |
|---|---|---|
| Side information | [rule](NetworkCoding/Irrational/GroupNetwork/Graph.lean#L41) | [info](NetworkCoding/Irrational/TwoPair/Graph.lean#L21) |
| Law and frame deficit | [Windows](NetworkCoding/Irrational/GroupNetwork/Windows.lean#L39-L51) | [Storage](NetworkCoding/Irrational/TwoPair/Storage.lean#L635-L647) |
| The two path comparisons | [Recurrence](NetworkCoding/Irrational/GroupNetwork/Recurrence.lean#L47-L69) | [Storage](NetworkCoding/Irrational/TwoPair/Storage.lean#L814-L836) |
| Boundary conditions and path bounds | [pathBounds](NetworkCoding/Irrational/GroupNetwork/Boundary.lean#L140) | [pathBounds](NetworkCoding/Irrational/TwoPair/Storage.lean#L966) |
| Helpers and Lemma 2 with the deficit retained | [payoff and entropy_bound_slack](NetworkCoding/Irrational/GroupNetwork/Storage.lean#L63-L85) | [payoff and entropy_bound_slack](NetworkCoding/Irrational/TwoPair/Storage.lean#L1038-L1060) |
| Uniform law and cell cardinality | [cell_size](NetworkCoding/Irrational/GroupNetwork/Storage.lean#L99) | [cell_size](NetworkCoding/Irrational/TwoPair/Storage.lean#L1074) |

Both columns use [PathBounds.storage](NetworkCoding/Irrational/GroupNetwork/Potential.lean#L73).
The left column uses `GroupNetwork.System.Based.entropy_bound_slack`.
All words take values in $X$. In §2.3, [each successful fiber](NetworkCoding/Irrational/GroupNetwork/Counting.lean#L94-L101)
uses $X=\Sigma^k$. The right column uses
`TwoPair.Storage.System.Based.entropy_bound_slack`. Only `DA`, `DB`,
`w` and `v` can use a second finite alphabet, as specified by
[Ty](NetworkCoding/Irrational/TwoPair/Storage.lean#L24-L36).
The [application in §4.2](NetworkCoding/Irrational/TwoPair/Shares.lean#L207)
uses tuples indexed by requests for that alphabet. Neither application
needs a bound for arbitrary entropy units.

Lemma 3 (§4.2) starts with [Sheet](NetworkCoding/Irrational/TwoPair/Shares.lean#L30).
The inputs distinguish the rows, each gate depends only on its arguments,
and the side signals determine each input. [Sheet.bound](NetworkCoding/Irrational/TwoPair/Shares.lean#L227)
removes a constant factor by taking powers and gives the exponent $34+c$.

## The 99-vertex network

All names in this section are in `NetworkCoding.GroupNetwork` unless qualified.
Start at [the theorem](NetworkCoding/Irrational/GroupNetwork.lean) or
[its client](Verify.lean).

| Paper claim | Lean declaration and definition |
|---|---|
| Table 1 specifies the network | [Graph](NetworkCoding/Irrational/GroupNetwork/Graph.lean) defines `rule`, `link` and `graph`. Theorems `card_label`, `card_request`, `distinct_requests`, `card_incidence`, `card_vertex`, `card_edge`, `simple` and `acyclic` check the layout. |
| Probability of correct decoding at every sink | [Counting](NetworkCoding/Irrational/GroupNetwork/Counting.lean) reduces each successful fiber to a cell. [Storage](NetworkCoding/Irrational/GroupNetwork/Storage.lean) bounds the cell. `success_bound` combines them. |
| Integer matrices approach capacity | [Integer](NetworkCoding/Irrational/GroupNetwork/Integer.lean) defines `Matrices` and `VectorLinear`. [Attainment](NetworkCoding/Irrational/GroupNetwork/Attainment.lean) proves `integer_codes`. For each tolerance the dimensions and matrices are chosen before the alphabet size or field. |
| Three suprema for a fixed alphabet or field | `exact_capacity`, `reliable_capacity` and `linear_capacity` use positive message lengths. [Rates](NetworkCoding/Irrational/GroupNetwork/Rates.lean) uses joint success tending to one for reliable sequences and zero error for vector-linear codes. |
| The rate is irrational and never attained | `target_irrational` and `nonattainment` separate the limiting value from any finite zero-error rate. |

### Follow the two inequalities

The converse begins with [the distribution on a successful cell](NetworkCoding/Irrational/GroupNetwork/Storage.lean).
For the path argument, read [the exchange](NetworkCoding/Irrational/GroupNetwork/Exchange.lean),
[the two comparisons](NetworkCoding/Irrational/GroupNetwork/Costs.lean) and
[the recurrence](NetworkCoding/Irrational/GroupNetwork/Recurrence.lean).
[Boundary](NetworkCoding/Irrational/GroupNetwork/Boundary.lean) handles the terminal
observations. These comparisons use the [finite entropy library](NetworkCoding/Entropy/Library.lean).

For the construction, [Strings](NetworkCoding/Irrational/GroupNetwork/Strings.lean)
describes the coordinates. [Model](NetworkCoding/Irrational/GroupNetwork/Model.lean)
checks the requests. [Residual](NetworkCoding/Irrational/GroupNetwork/Residual.lean)
turns a cell construction into a message sent across the broadcast edge.
The limit is `ratio_limit` in [Attainment](NetworkCoding/Irrational/GroupNetwork/Attainment.lean).

### Coordinate conventions

* In [Difference](NetworkCoding/Irrational/GroupNetwork/Difference.lean#L45-L47)
  each step subtracts the successor from its predecessor. Roots and
  terminal entries are handled separately.
* The [relay](NetworkCoding/Irrational/GroupNetwork/Residual.lean#L34-L42)
  copies the entire residual vector. Each sink uses its own side words.
* In the [padding block](NetworkCoding/Irrational/TwoPair/Pattern.lean#L67-L80)
  with no active positions, $J=A_0$ at site zero.
* The masks $P,M,N$ depend on one site. The two $T$ masks depend on
  the pair of sites. The modified lists for $T$ omit the local $B_0$.

## Two unicast pairs

Names here are in `NetworkCoding.TwoPair`. Start at
[TwoPair.lean](NetworkCoding/Irrational/TwoPair.lean) with `two_pair_capacity`.

| Paper claim | Lean declaration and definition |
|---|---|
| Figure 1 and the edge count | [Graph](NetworkCoding/Irrational/TwoPair/Graph.lean) defines `pred` and `graph`. Theorems `simple`, `acyclic`, `counts`, `card_vertex` and `card_edge` check the graph. [TwoPair](NetworkCoding/Irrational/TwoPair.lean) checks the fourteen changed side lists in `side_counts`. |
| Joint success bound | [Shares](NetworkCoding/Irrational/TwoPair/Shares.lean) proves `Sheet.bound`. [Converse](NetworkCoding/Irrational/TwoPair/Converse.lean) combines `Read.sum_d` and `Read.sum_inv` to prove `success_bound`. |
| Integer matrices | [Integer](NetworkCoding/Irrational/TwoPair/Integer.lean) turns local row tests into matrices in `matrices_of_test`. [Rates](NetworkCoding/Irrational/TwoPair/Rates.lean) gives `four_copies`, `code_at`, `ratio_limit` and `integer_codes`. |
| Limiting rates | [TwoPair](NetworkCoding/Irrational/TwoPair.lean) proves `exact_capacity`, `reliable_capacity`, `linear_capacity` and `capacity`. [Rates](NetworkCoding/Irrational/TwoPair/Rates.lean) proves `target_irrational` and `no_rate_eq`. |
| Finite widths | [Widths](NetworkCoding/Irrational/TwoPair/Widths.lean) gives `width_floor` for widths 1 through 25 and `width_seven` for the optimum of 256. |

## Theorem 4, unequal lengths

Import `NetworkCoding.Irrational.Region`. The names below are in
`NetworkCoding.TwoPair.Region`. The [independent targets](Verify/RegionTarget.lean)
give the six inequalities, sum and corner without importing the region theorem.

| Paper, §4.6 | Lean declaration and definition |
|---|---|
| Message lengths | [Rectangle](NetworkCoding/Irrational/Region/Rectangle.lean) defines `input`, `Exact`, `Block`, `Block.rate` and `Block.prob`. The width is positive. Either message may be empty. Both padded outputs must be correct on the rectangle. |
| Finite bounds | [Weighted](NetworkCoding/Irrational/Region/Weighted.lean) proves `weighted_count` on any subset of successes. [Rectangle](NetworkCoding/Irrational/Region/Rectangle.lean) proves `Block.finite_bounds`. The fourth bound controls the square of joint success probability. |
| Limiting rates | [Outer](NetworkCoding/Irrational/Region/Outer.lean) defines `polygon`, `exact`, `linear` and `reliable`. Reliability requires both rate coordinates to converge and joint success to tend to one on a fixed alphabet. |
| Integer codes | [Construction](NetworkCoding/Irrational/Region/Construction.lean) proves `pack` and [Density](NetworkCoding/Irrational/Region/Density.lean) proves `dense`. |
| Closed regions | [Region](NetworkCoding/Irrational/Region.lean) proves `exact_region`, `reliable_region` and `linear_region`. The linear region uses a fixed finite field, zero padding and zero error. |
| Sum and corner | [Region](NetworkCoding/Irrational/Region.lean) proves `sum_optimum`, `irrational_corner` and `finite_sum_strict`. The maximum sum belongs to the closure. Every finite zero-error block falls strictly below it. |

For both the padded and separate interfaces, import `NetworkCoding.Irrational.Region.Separate`.

[Separate](NetworkCoding/Irrational/Region/Separate.lean) gives each source
its own word length and each sink just the requested output length.
`Code.extend_success_iff` preserves joint success on each input pair when
extending such a code to padded words. In the other direction,
`restrict_success` preserves every successful pair. Discarding the suffixes
can turn a failure into a success. The rates are unchanged, and
`Code.extend_prob` and `restrict_prob` give the corresponding equality
and inequality for probabilities.

The [two translations](Verify.lean#L106-L130) preserve linearity with
zero padding. In `NetworkCoding.TwoPair.Region.Separate`, the
[equalities of rate sets](NetworkCoding/Irrational/Region/Separate.lean#L275-L301)
are `exact_eq`, `reliable_eq` and `linear_eq`. The exact and linear
sets agree even before taking closures. For reliability the success
probability after restriction lies between the original probability
and one, so convergence to one is preserved.

| Separate message lengths, §4.6 | Lean declarations in `Separate` | Client targets |
|---|---|---|
| Closed zero-error region, reliable limits and closed linear region | [`exact_region`, `reliable_region`, `linear_region`](NetworkCoding/Irrational/Region/Separate.lean#L303-L313) | [Three sets](Verify/SeparateTarget.lean#L18-L25) |
| Maximum sum, irrational corner and strict finite bound | [`sum_optimum`, `irrational_corner`, `finite_sum_strict`](NetworkCoding/Irrational/Region/Separate.lean#L315-L329) | [Three consequences](Verify/SeparateTarget.lean#L27-L36) |

[Verify](Verify.lean#L132-L152) checks the three equalities and applies
the six theorems to the same explicit bounds used for the padded inputs.

The [region client](Verify.lean#L69-L74) also checks that the padded
construction uses `Common.Matrices` and that the linearity predicate on
the underlying code is `Common.VectorLinear`.

## Exact lengths through width 122 (§4.7)

Import `NetworkCoding.Irrational.TwoPair.ExtendedWidths`. The original
`two_pair_capacity` includes the first 25 widths. The following results
extend the finite statement in the namespace `NetworkCoding.TwoPair`.

* [Asymmetric](NetworkCoding/Irrational/TwoPair/Asymmetric.lean) checks the
  width-13 coordinate table and the modified requests. `Widths.thirteen`
  leaves nine residuals. Two copies give `Widths.attain_twenty_six`,
  and `width_twenty_six` gives the optimum of 951 for each source.
* [ExtendedWidths](NetworkCoding/Irrational/TwoPair/ExtendedWidths.lean)
  proves `width_floor_extended` for every nontrivial finite alphabet.
  At each of these widths, `Region.realizes_iff_polygon` tests a pair of
  nonnegative integer lengths after dividing each by the width. The
  construction uses one set of integer matrices over all additive
  commutative groups, with zero padding in the rectangle model.

The [width checks](Verify.lean#L175-L183) apply these results to
[independent targets](Verify/WidthTarget.lean). The finite range ends
at 122. The closure statement of Theorem 4 has no such cutoff.

## Theorem 5, common zero-error capacity

Import `NetworkCoding.Scaling`. All four statements concern
[`Network.capacity`](NetworkCoding/Capacity.lean#L108), the zero-error
supremum over finite alphabets of size at least two. Empty messages supply
rate zero. The [four applications](Verify.lean#L90-L93) use independent
targets. Names below are relative to `NetworkCoding`.

| Paper, §5 | Lean statement | Target |
|---|---|---|
| Multiply any capacity by $n/m$ for positive integers $n,m$ | [`Network.exists_capacity_ratio`](NetworkCoding/Scaling.lean#L24) | [`capacityRatio`](Verify/ScalingTarget.lean#L18) |
| Multiply any capacity by a rational $q\gt 0$ | [`Network.exists_capacity_rat`](NetworkCoding/Scaling.lean#L30) | [`capacityRat`](Verify/ScalingTarget.lean#L22) |
| Find an irrational capacity in $(a,b)$ for $0\le a\lt b$ | [`Network.exists_irrational_capacity_between`](NetworkCoding/Scaling.lean#L40) | [`irrationalBetween`](Verify/ScalingTarget.lean#L26) |
| Two sources, two sinks, bijective demand, capacity $nC(\mathcal H)+m$ for integers $n\ge1,m\ge0$ | [`TwoPair.exists_affine_capacity`](NetworkCoding/Scaling.lean#L63) | [`affineCapacity`](Verify/ScalingTarget.lean#L30) |

[Wiring](NetworkCoding/Scaling/Wiring.lean) realizes each lane with a
separate relay. [Multiplication](NetworkCoding/Scaling/Multiply.lean#L47)
replicates lanes and [division](NetworkCoding/Scaling/Divide.lean#L154)
splits terminals. Adding [direct lanes](NetworkCoding/Scaling/Direct.lean#L149)
preserves the two pairs. The converse fixes a large set of messages with
identical direct transmissions at each source.

## Finite linear programs (§5)

The variables range over the reals. The constraint matrix, right-hand side and
linear objective have rational coefficients. The [elimination theorem](NetworkCoding/FiniteLP.lean)
`FiniteLP.exists_rat_isGreatest` gives a rational maximum when the feasible set
is nonempty and the objective is bounded above.

Import [NetworkCoding.Irrational.FiniteLP](NetworkCoding/Irrational/FiniteLP.lean).
For a network of irrational capacity, `Network.capacity_lt_finiteLP` assumes
that every positive-message perfect code over every finite nontrivial alphabet
has its rate represented at a feasible point. It produces a feasible point
strictly above capacity, including when the objective is unbounded.
The [client](Verify.lean#L165-L166) checks `GroupNetwork.capacity_lt_finiteLP` and
`TwoPair.capacity_lt_finiteLP` against the [coefficient-level statement](Verify/FiniteLPTarget.lean).
All names here are relative to `NetworkCoding`.
