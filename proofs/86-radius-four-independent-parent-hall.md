<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §86. Hall's condition on independent hard-hole sets

Fix a root of eccentricity at most four, an independent set $I$, and its nonempty hard-hole set $W$. Suppose each independent subset $H$ of $W$ has at least $|H|$ distinct hard third-layer parents in total. Then the fixed-root pinned witnesses for #180 exist.

Each third-layer neighbor of a hard hole is a hard parent: the definitions exclude the other two types of third-layer neighbors. In particular, if a hole survives a pin-preserving normalization, its parent set is unchanged. Thus the original Hall condition continues to hold for every independent subset of the surviving holes.

If normalization has not already produced the witnesses, choose a maximum independent set $X$ of the surviving holes. It dominates them; otherwise an undominated hole could be added. Hall matches $X$ to distinct parents. The normalized matched-pivot theorem applies with the same $X$ as the independent witness, and the resulting witnesses retain the original pins.

A concrete sufficient condition is that each hard parent has a clique as its hard-hole neighborhood. Two different independent holes cannot then choose the same parent, so choosing a parent for each hole in an independent subset is injective. This is a condition on individual parents' hole neighborhoods, not on the entire hard-hole graph; for example it permits an induced seven-cycle of holes whose parent labels each meet only consecutive cycle vertices.

This establishes an additional radius-four class. It does not resolve Hall failure on independent subsets in general, nor the full conjecture.

[Lean source](../lean/RadiusFourIndependentHall.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. The four axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
