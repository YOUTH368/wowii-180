<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §71. Fourth-layer coverage by free third-layer vertices

Fix a root $r$ of eccentricity at most four and an independent set $I$ in a finite nontrivial connected simple graph. Let $Q$ be the vertices in layer three outside $I$. Assume every vertex in layer four has a neighbor in $Q$, and every vertex of $I$ in layer three has a neighbor in $Q$ (equivalently, $U=\varnothing$ in the earlier notation). Then the pinned inequality holds if at least one of the following applies:

1. Layer three contains a vertex of $I$.
2. The graph induced by the neighbors of $r$ is connected.
3. Two nonadjacent vertices outside $I$ lie in layers zero through two, and any of these vertices in layer two has no neighbor in $Q$.

A root in $I$ is already covered by §63 under the two coverage assumptions. The new argument deals with a root outside $I$.

Choose one representative from each connected component induced by $Q$. These representatives form an independent set $R$; attach all the components using at most $|R|$ predecessors in layer two. When constructing the connected dominating set, retain $Q$ but omit **all** vertices of $I$ in layer three. They are dominated by $Q$, as is all of layer four. An induced bipartite witness has one side $I$, and the other contains $R$ and the root. In case 1 the omitted paid third-layer vertices save the needed unit; in case 2 connectedness of the first layer lets us omit the root from the dominating set; in case 3 we can instead use the two specified vertices to the $R$ side of the bipartite witness. Each argument pays for the pinned estimate via the same connected-domination-to-leaves lemma.

Formalized in [RadiusFourFreeCover.lean](../lean/RadiusFourFreeCover.lean), theorem `conjecture180_witnesses_of_dist_le_four_of_free_cover`. Compiled with Lean 4.33.1 and `-DwarningAsError=true`; the theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. This is not a proof of all no-hard-hole cases or of the full conjecture.
