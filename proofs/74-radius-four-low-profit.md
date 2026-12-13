<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §74. Trading third-layer representatives for low vertices

Assume the [§71](71-radius-four-free-cover.md) coverage hypotheses: the root has eccentricity at most four, and every fourth-layer vertex and every third-layer vertex in the independent set $I$ has a neighbor in the free third layer $Q$.

Take one representative per component of the graph induced by $Q$, forming the independent set $R$. Let $Y$ be any independent set outside $I$ drawn from layers zero through two. Write $E$ for the representatives that have a neighbor in $Y$. If $|Y|\ge |E|+2$, the pinned inequality holds. The connected dominating set still uses all of $Q$ and at most $|R|$ predecessors. In the bipartite witness alone, remove $E$ from the representative side, add $Y$ to that side, and keep $I$ unchanged on the other side. This gives a witness of order at least $|I|+|R|+2$ and pays for the rooted domination budget.

In particular, when the root is outside $I$, two distinct nonadjacent second-layer vertices outside $I$ suffice if all their neighbors in $Q$ are in a single component. Take $Y$ to consist of the root and those two vertices. The root has no edges to either of the two or to $Q$, and at most one representative is removed.

[Lean source](../lean/RadiusFourFreeCover.lean): `conjecture180_witnesses_of_dist_le_four_of_low_profit` and `conjecture180_witnesses_of_dist_le_four_of_two_low_same_component`. Both pass strict Lean 4.33.1 compilation with only the standard three axioms. This does not settle the unrestricted diameter-four case.
