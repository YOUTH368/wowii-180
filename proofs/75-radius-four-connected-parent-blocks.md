<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §75. Parent blocks that attach pivots by paths

In the fixed-root radius-four construction, let $X$ be the fourth-layer pivots chosen to cover all hard holes. For each block of active third-layer parent labels, take its two candidate retention choices from §65, with at most one extra label on the second side.

Each pivot need only reach a pivot with a retained parent along edges inside $X$, under either possible retention choice for its assigned block. The endpoints of the two paths may differ. Every omitted parent is still dominated by a pivot. Choosing a lower-cost side independently in each disjoint block uses the same cardinal budget as before. The prior pointwise theorem keeps its original interface.

For an odd parent cycle, cut the closing incidence edge and alternate parent colors along the resulting path. Every pivot but the closing pivot has neighbors of both colors. The closing pivot meets the color containing both path endpoints. It can attach to the other color without an extra parent if it is adjacent to another pivot on the cycle: that pivot has its own retained parent. The corollary also applies to any two sides with the same cover properties. The pivots must still cover all hard holes, and their number must fit the independent-witness budget.

[Lean source](../lean/RadiusFourCycle.lean): `conjecture180_witnesses_of_dist_le_four_of_connected_parent_blocks` and `conjecture180_witnesses_of_dist_le_four_of_connected_closing_pivot`. Both pass strict Lean 4.33.1 checking with only the standard three axioms. This is a conditional criterion, not a construction of the blocks in arbitrary graphs.
