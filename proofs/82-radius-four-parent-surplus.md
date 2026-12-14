<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §82. Paying for retained pivots with unused third-layer parents

Let $G$ be a finite connected simple graph with at least two vertices, and let the root $r$ have eccentricity at most four. Fix any independent set $I$, which need not be normalized. The hard fourth-layer holes $W$ and their hard third-layer parents $U$ are as in §59.

Let $X$ dominate $W$, let $Y$ be an independent subset of $W$, and put $N=N_U(X)$. Choose a nonempty set $P$ of hard parents meeting the parent neighborhood of every pivot in $X$. If

$$
|P|+|X|\le |Y|+|N\setminus P|,
$$

then the fixed-root pinned inequality holds, retaining the even-distance vertices of the original $I$ in the induced bipartite witness.

**Construction.** Retain the pivots $X$ and parents $P$, and omit the demands at $O=N\setminus P$. Each pivot attaches to a retained parent, and each omitted demand is dominated by a retained pivot. The surviving set of third-layer demands contains $P$, even when the root is outside $I$. The four-layer repair lemma charges one unit for each retained parent and pivot and credits one for each omitted demand.

For a nonempty dominating set $X$ contained in $W$, this yields two simple sufficient conditions:

1. Choosing one parent per pivot gives $|P|\le |X|$, so $3|X|\le |Y|+|N|$ suffices.
2. If two pivots share a parent or some pivot has at least two parents, $|Y|\ge 2|X|-1$ suffices. For a shared parent, assign it to both pivots and retain at most $|X|-1$ labels. If no parents are shared, leave a pivot's second parent unused and credit it in $O$.

The second criterion does not cover pivot sets whose members have only one parent each and all those parents are distinct. This is a conditional radius-four theorem, not a proof of the unrestricted diameter-four case or the full conjecture.

[Lean source](../lean/RadiusFourParentSurplus.lean). Checked with Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and `-DwarningAsError=true`. The three theorem axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
