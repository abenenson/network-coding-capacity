module

public import NetworkCoding.Entropy.Uniform
public import NetworkCoding.Entropy.Chain

/-!
# Finite entropy

Import this module for the full finite entropy API in `NetworkCoding.Entropy`.
A law is a nonnegative function of unit sum. Entropies use natural logarithms.

* `Finite`, `Maps` and `Conditioning` provide entropy, deterministic images and
  conditioning on a fiber. `Uniform` computes the entropy of a finite cell.
* `TotalCorrelation` treats local functions and partitions of the coordinates.
* `Gluing` constructs the joint law over a common image. `Chain` iterates
  this construction and gives the exact entropy of the resulting joint law.
-/
