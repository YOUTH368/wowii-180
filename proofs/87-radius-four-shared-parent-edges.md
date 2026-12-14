<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §87. Shared parents on the edges of the hard-hole graph

Fix a root of eccentricity at most four and an independent set $I$ with nonempty hard-hole graph $W$. If the endpoints of every edge of $W$ have at least one common hard third-layer parent, the pinned witnesses for #180 exist. Independent sets can fail Hall under this hypothesis.

First normalize as in §62; by [§86](86-radius-four-independent-parent-hall.md), all surviving holes keep their original hard-parent labels, and the edge hypothesis is preserved. If normalization did not already give the witnesses, work in the surviving hard-hole graph. Among its independent subsets, choose $S$ maximizing $|S|-|N_U(S)|$, allowing the empty set. Reserve $C=N_U(S)$, so $|C|\le |S|$. Let $R$ consist of the holes with no parent in $C$. Each hole has a parent, so $R$ is disjoint from $S$. The edge hypothesis also rules out any edge from $S$ to $R$.

For an independent $T$ contained in $R$, the union $S\cup T$ is independent. Its maximum-deficiency comparison with $S$ gives $|T|\le |N_U(T)|$, because $N_U(T)$ is disjoint from $C$. Take a maximum independent set $X$ of $R$; it dominates $R$ and matches to distinct parents outside $C$. Now the reserved parents cover the remaining holes, and the independent witness $S\cup X$ pays for $C$ and $X$. The normalized mixed-cover theorem yields the witnesses, which transfer back with the original pins.

This criterion covers some parent-sharing patterns where §86's independent-set Hall condition fails. It does not assert that arbitrary hard-hole edges have a shared parent or that the unrestricted radius-four case has been proved.

[Lean source](../lean/RadiusFourSharedEdges.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. Both theorem axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
