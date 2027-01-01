# Network coding capacity

[![Lean CI](https://github.com/abenenson/network-coding-capacity/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/network-coding-capacity/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/network-coding-capacity)](https://github.com/abenenson/network-coding-capacity/releases/latest)

What kind of number can the coding capacity of a finite noiseless network be?
Every finite code sends an integer number of symbols in an integer number of
link uses. Its rate is rational.

**The supremum can be irrational.**

[The coding capacity of a network can be irrational (PDF)](papers/irrational-capacity/irrational-capacity.pdf) · [TeX source](papers/irrational-capacity/irrational-capacity.tex) · [Theorem map](THEOREMS.md) · [Downstream client](Verify.lean) · [Citation](CITATION.cff)

## Proved results

On a finite acyclic network, each source holds an independent uniform
word of length $k$ over the same finite alphabet of size at least two.
Every edge carries $\ell$ symbols. The common rate is $k/\ell$ with
$k,\ell\gt 0$. Success means every sink recovers its requested source word.

* **Two unicast pairs.** The [240-vertex network](NetworkCoding/Irrational/TwoPair.lean)
  has 651 unit edges and common capacity $(583+\sqrt{5})/16$. For each
  width from 1 through 122, multiplying capacity by width and rounding down
  gives the largest zero-error message length per source. Each source can
  send 256 symbols at width 7 and 951 at width 26, even over a binary alphabet.
  Start at `two_pair_capacity` for the capacity and
  [`width_floor_extended`](NetworkCoding/Irrational/TwoPair/ExtendedWidths.lean)
  for the full finite range.
* **One broadcast edge.** The [99-vertex network](NetworkCoding/Irrational/GroupNetwork.lean)
  has 36 sources and 61 receivers. Each receiver wants one source word and
  has direct links from a specified set of other sources. The common capacity
  is $1/(27-c)$ where $c=(\sqrt{5}-1)/4$. Start at `group_network_capacity`.

The success bounds apply to arbitrary encoding functions. For each network
one sequence of integer codes approaches its capacity over every alphabet
of size at least two and every finite field. The zero-error and vanishing
joint error suprema agree, as does the zero-error vector-linear supremum
over each finite field. No finite block attains the limit.

### Unequal message lengths

For the two-pair network, let $R_A$ and $R_B$ be the rates of $A$ and $B$.
On each fixed finite alphabet with at least two symbols, the closure of the
zero-error rate pairs is

$$
0\le R_A,R_B\le37,\qquad R_A+R_B\le73+c/2,\qquad 2R_A+R_B\le110.
$$

The same polygon describes limits with vanishing joint error and, over
each fixed finite field, the closure for zero-error vector-linear codes.
At $R_A=37$ the largest $R_B$ is $36$. At $R_B=37$ the largest $R_A$ is $36+c/2$.
For each width $1\le\ell\le122$, the polygon also describes exactly the
integer pairs of message lengths attainable by the integer construction
at that width. Test the point $(m/\ell,n/\ell)$ for lengths $m,n$.
See [the region theorems](NetworkCoding/Irrational/Region.lean),
[separate source lengths](NetworkCoding/Irrational/Region/Separate.lean) and
[the padded input model](NetworkCoding/Irrational/Region/Rectangle.lean).

### Which numbers occur?

Allowing the number of terminals to vary, we can multiply common zero-error
capacity by any positive rational. Here we take the supremum over finite
alphabets of size at least two. Thus **every open interval in the positive
reals contains an irrational capacity**. With two unicast pairs we can realize
$n(583+\sqrt{5})/16+m$ for integers $n\ge1$ and $m\ge0$.
See [the scaling theorems](NetworkCoding/Scaling.lean).

### How sharp can a finite linear program be?

For either example, take a finite linear program with rational data whose
objective values include every positive zero-error rate. Some feasible
point has objective **strictly above capacity**. Indeed a finite optimum
would be rational. See the [two applications](NetworkCoding/Irrational/FiniteLP.lean)
and [rational elimination](NetworkCoding/FiniteLP.lean).

## Related work

Cannons, Dougherty, Freiling and Zeger asked about rationality in 2006.
Dougherty, Freiling and Zeger also posed the question in their paper on
nonattainment. Ganz gives graphs with irrational fractional Haemers
bound over every finite field of odd characteristic. Nunley reduces normalized
entropy optimization to index
coding. Chen's prescribed marginal optima require extra constraints. We build
the networks directly, adapting Chen's chain comparison and the successful-set
and two-session arguments of anadim. See the [paper](papers/irrational-capacity/irrational-capacity.pdf)
for the precise hypotheses and references.

## Library

* [Network](NetworkCoding/Network.lean) and [Code](NetworkCoding/Code.lean)
  define the local information available to each function.
* [Capacity](NetworkCoding/Capacity.lean) defines the supremum for a fixed
  alphabet and over all finite alphabets.
* [Common](NetworkCoding/Common.lean) gives the integer matrices, field
  linearity and positive-length rate sets used by both examples.
* [Broadcast](NetworkCoding/Broadcast.lean) bounds the number of successful
  inputs from a bound on cells with fixed side-information rules.
* [Finite entropy](NetworkCoding/Entropy/Library.lean) provides the chain rule,
  conditioning, total correlation and gluing.

## Verify

Use the version of Lean specified in [lean-toolchain](lean-toolchain).
With Elan installed, run these commands from the root of a fresh checkout.

```sh
lake exe cache get
bash scripts/check.sh
```

The script builds the library and client with warnings treated as errors.
It also checks the challenge guards and builds the challenge separately.
The client checks the [broadcast](Verify/Targets.lean),
[two-pair](Verify/PairTarget.lean), [padded region](Verify/RegionTarget.lean),
[separate lengths](Verify/SeparateTarget.lean),
[scaling](Verify/ScalingTarget.lean), [finite widths](Verify/WidthTarget.lean)
and [linear program](Verify/FiniteLPTarget.lean)
targets and audits
the axioms of every imported library declaration. The permitted dependencies
are `propext`, `Classical.choice` and `Quot.sound`.

The client uses the namespace `NetworkCoding.Targets`. Its module name
`Verify` can clash with a local module of the same name. Downstream code
can import `NetworkCoding` directly without importing the client.

### Compare Theorem 1 over Mathlib

[Challenge.lean](Challenge.lean) states that networks with these properties
exist. The library gives both explicitly. See the [broadcast network](NetworkCoding/Irrational/GroupNetwork/Graph.lean)
and the [two-pair network](NetworkCoding/Irrational/TwoPair/Graph.lean).

The challenge uses only Mathlib. Each of its two statements has a guarded
`sorry` in place of the proof. The [proofs](NetworkCoding/Irrational/Existence.lean)
use the same network throughout each statement. Neither the library nor
the verification client imports the challenge.

On Linux with bubblewrap installed and user namespaces enabled, run
the default comparison from the repository root.

```sh
lake comparator
```

Lake compares the two statements and their definitions, checks the
allowed axioms and runs Lean's kernel on the solution. See the
[checking guide](docs/verification.md) for the exact comparison procedure,
the scope of the two targets and the release timestamp checks.

## Use the library

For a downstream Lake project using the same toolchain, add this dependency
to `lakefile.toml`.

```toml
[[require]]
name = "network_coding_capacity"
git = "https://github.com/abenenson/network-coding-capacity.git"
rev = "v1.0.0"
```

```lean
import NetworkCoding

open NetworkCoding.GroupNetwork

example : Irrational graph.capacity := by
  rw [capacity]
  exact target_irrational
```

Import `NetworkCoding.Irrational.GroupNetwork` directly for the broadcast example.
For the two unicast pairs import `NetworkCoding.Irrational.TwoPair`. For the
underlying model import `NetworkCoding.Capacity`. See [Examples](NetworkCoding/Examples.lean)
for the effect of an isolated sink and of sending each message directly.

## Citation

Adam Benenson, "The coding capacity of a network can be irrational" (2027), version 1.0.0. See [CITATION.cff](CITATION.cff) for metadata. For a proof check, include the commit you used.

[Apache 2.0 license](LICENSE). The entropy files retain their [notice](NetworkCoding/Entropy/NOTICE) and [license](NetworkCoding/Entropy/LICENSE).
