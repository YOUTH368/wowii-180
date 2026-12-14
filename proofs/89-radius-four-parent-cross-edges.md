<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §89. A cross-edge rule for unsupported hard-hole edges

Use the fixed-root radius-four setting and the meaning of an unsupported edge from [§88](88-radius-four-unsupported-star.md). The following rule is sufficient for the pinned witnesses: whenever four distinct hard holes $x,y,a,b$ have $x,y$ nonadjacent and both $xa$ and $yb$ unsupported, at least one of $xb$ and $ya$ is an edge. The conclusion only requires an ordinary hole edge.

Work after pin-preserving normalization, which preserves all the parents of each surviving hard hole. Consider a deficient independent set $S$, and reserve its hard-parent set $C$. Let $L$ be the surviving holes which have no parent in $C$ but have a neighbor in $S$. The sets $S$ and $L$ are disjoint. Every edge crossing from $S$ to $L$ is unsupported, since a shared parent would belong to $C$.

The neighborhoods in $L$ of the vertices of $S$ are nested: two incomparable neighborhoods would supply distinct witnesses $a,b$ and violate the cross-edge rule. A vertex of $S$ with the largest such neighborhood covers all of $L$. Its single repair slot fits within the positive Hall deficiency, and the repair theorem of §88 supplies the witnesses.

For example, the rule is satisfied if the unsupported-edge graph is complete bipartite plus isolated vertices, which permits vertex-disjoint unsupported edges and need not have a common center. No conclusion is claimed for all hard-hole graphs or for the full conjecture.

[Lean source](../lean/RadiusFourCrossEdges.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. The theorem axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`.
