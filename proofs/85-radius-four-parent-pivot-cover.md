<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §85. Covering fourth-layer holes with a mixture of parents and pivots

In the fixed-root radius-four setting of [§82](82-radius-four-parent-surplus.md), let $W$ be the hard holes and $U$ their hard third-layer parents. Fix an independent witness $Y$ contained in $W$. Choose nonempty retained parents $P$ contained in $U$ and retained pivots $F$. Require each pivot to have a parent in $P$, and require each hole to be a retained pivot or adjacent to a retained parent or pivot. No normalization of the given independent set is required.

Write $O=N_U(F)\setminus P$. Every parent in $O$ can be omitted because a retained pivot dominates it; every retained parent still supplies a third-layer demand. The pinned witnesses follow when

$$
|P|+|F|\le |Y|+|O|.
$$

In contrast with §82, the pivots alone need not dominate $W$. Two applications:

- If the chosen parents already cover the entire closed hole neighborhood of a pivot, drop that pivot. For an original dominating set $X$, the resulting repair fits $|P|+|X|\le |Y|+1$.
- If $R$ is the set of hard holes not adjacent to a retained parent, choose at most one pivot to cover each hole in $R$ from the original dominating set. The bound $|P|+|R|\le |Y|$ suffices if the original pivots attach to $P$.

These are sufficient conditions, not a universal bound on the mixed cover cost. The unrestricted diameter-four case and the full conjecture are not proved here.

[Lean source](../lean/RadiusFourParentPivotCover.lean). Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, verified with `-DwarningAsError=true`. All three theorem axiom audits list only `propext`, `Classical.choice` and `Quot.sound`.
