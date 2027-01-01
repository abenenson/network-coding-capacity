module

public import NetworkCoding.Network
public import NetworkCoding.Code
public import NetworkCoding.Relabel
public import NetworkCoding.Capacity
public import NetworkCoding.Broadcast
public import NetworkCoding.Common
public import NetworkCoding.Entropy.Library
public import NetworkCoding.Examples
public import NetworkCoding.Irrational.GroupNetwork
public import NetworkCoding.Irrational.TwoPair
public import NetworkCoding.Irrational.TwoPair.ExtendedWidths
public import NetworkCoding.Irrational.Existence
public import NetworkCoding.Irrational.Region
public import NetworkCoding.Irrational.Region.Separate
public import NetworkCoding.Irrational.Randomized
public import NetworkCoding.Scaling
public import NetworkCoding.Irrational.FiniteLP

/-!
# Finite network coding

The examples adapt Chen’s chain comparison and anadim’s two-session construction.

For two unicast pairs see `TwoPair.two_pair_capacity`.
For widths 1 through 122 see `TwoPair.width_floor_extended` and
`TwoPair.Region.realizes_iff_polygon`.
For unequal source rates see `TwoPair.Region.exact_region` and `TwoPair.Region.reliable_region`.
For separate input and output lengths see `TwoPair.Region.Separate.Code`.
For the 99-vertex example see `GroupNetwork.group_network_capacity`.
The separate theorem `GroupNetwork.capacity` also optimizes over alphabets.
For the strict gap in finite rational linear programming bounds see
`Network.capacity_lt_finiteLP` and its two applications.
For common zero-error capacity see `Network.exists_capacity_rat` and
`Network.exists_irrational_capacity_between`. The construction in
`TwoPair.exists_affine_capacity` keeps two unicast pairs.

Start with `NetworkCoding.Network` and its `Code` structure.
`Network.local_iff_code_on` connects global counting arguments to local encoders.
`Network.Code.success_cut` bounds joint success at finite lengths.
`Network.isLUB_capacity` and `Network.capacity_le` describe the zero-error supremum.
See `Network.directCode` for a complete construction.
-/
