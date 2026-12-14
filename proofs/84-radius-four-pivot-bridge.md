<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §84. One-vertex bridges for fourth-layer pivots

Use the fixed-root notation of [§82](82-radius-four-parent-surplus.md). Suppose a set of pivots $X$ contained in the hard holes $W$ dominates $W$, and an independent set $Y$ contained in $W$ has $|Y|$ at least $2|X|-1$. No normalization of the original independent set $I$ is assumed.

It suffices to have two distinct pivots $x,z$ and a vertex $w$ adjacent to $x$ such that either $w$ is adjacent to $z$, or $w$ is adjacent to a hard third-layer parent $q$ of $z$. The auxiliary vertex $w$ need not be a hard hole.

If two pivots share a hard parent, apply §82. Otherwise choose a hard parent $p$ of $x$ to omit, and retain one parent of each other pivot. In the second bridge case choose $q$ for $z$; it differs from $p$ because hard parents are not shared by pivots in this branch. Retain $X$ and add $w$. Now $x$ attaches by the path through $w$ to $z$ or directly through $w$ to the retained parent $q$. The other pivots attach as before. Since $x$ dominates $p$, omitting $p$ pays for one unit of the repair. This gives net cost at most $2|X|-1$ without losing the even-distance pins. If no hard parent demand survives, all hard holes have the unique hard parent $p$, so the one-parent case applies instead.

Within this short-domination regime, §§82–84 can only fail to apply when the pivots have distinct sole parents, no fourth-layer anchors, and pairwise distance at least three in the hard-hole graph. Their closed neighborhoods then partition $W$; edges between nonpivot members of distinct parts are still possible. This is not an unrestricted radius-four theorem.

[Lean source](../lean/RadiusFourPivotBridge.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. Both theorem axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
