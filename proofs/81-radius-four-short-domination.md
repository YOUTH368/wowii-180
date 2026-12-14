<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §81. Short domination in the hard-hole graph

For a fixed root of eccentricity at most four, let $W$ be the nonempty hard-hole graph, let $X$ be a dominating set of $W$ with $g=|X|$, and let $Y$ be an independent set in $W$.

Without normalization, $|Y|\ge 2g$ suffices. Retain one hard parent for each pivot (one parent can serve several pivots). Keeping these parents and the pivots costs at most $2g$ and directly covers the holes. More generally, the direct argument uses the exact cardinality of the retained parent set.

After the pin-preserving normalization, $|Y|\ge 2g-1$ suffices. If finite Hall gives a distinct parent to each pivot, the matched-pivot theorem applies. Otherwise choose a family $S$ of pivots with maximum positive Hall deficit and reserve its parent labels $C$. There are at most $|S|-1$ such labels. Keep all the pivots, attach those touching $C$ directly, and match the remaining pivots outside $C$ using maximality of the deficit. The mixed covering cost is $|C|+g\le 2g-1$.

The hereditary version applies to the original hard-hole graph if the shorter bound holds on every nonempty induced subset. One cannot assume the domination number is preserved when normalization shrinks the graph.

[Lean source](../lean/RadiusFourShortDomination.lean): `radius4_witnesses_of_short_hole_domination`, `conjecture180_witnesses_of_dist_le_four_of_hereditary_short_hole_domination`, and `conjecture180_witnesses_of_dist_le_four_of_twice_hole_domination`. The module passed strict Lean 4.33.1 compilation, with only the standard three axioms. These are sufficient conditions, not a solution of the full conjecture.
