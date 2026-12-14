<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §90. A single reserve and the cost of repairing its boundary

Work in a normalized fixed-root radius-four instance, as in [§88](88-radius-four-unsupported-star.md). Choose one independent set $S$ maximizing the deficiency $|S|-|N_U(S)|$, and reserve $C=N_U(S)$. Among holes without a parent in $C$, let $L$ be those adjacent to $S$, and let $R$ be the others.

Suppose $A$ is a subset of $S$ covering $L$ by edges, and $X$ is an independent dominating set of $R$. Any independent subset $T$ of $R$ can be added to $S$ and has parents disjoint from $C$; comparing deficiencies shows that $T$ has at least $|T|$ parents. Thus $X$ matches to distinct parents. The pivots in $A$ already meet the reserve and do not need a matching.

The pinned witnesses follow if **any** independent set $Y$ of hard holes satisfies

$$
|C|+|A|+|X|\le |Y|.
$$

This asks for a repair only for the chosen reserve, rather than for every deficient independent set. It also permits a witness other than $S\cup X$ to pay for the repair.

An additional finite-relation lemma shows that a minimum cover $A$ of $L$ from the $S$ side has a private hole for every pivot: deleting a pivot must expose at least one hole that was adjacent to no other pivot in $A$. The private holes must be distinct and the resulting edges form an induced matching **across the cut**, ignoring edges inside $L$. Thus the maximum size of an induced matching across the cut is an upper bound on the minimum repair size. If that matching size is at most $k$, the third Lean theorem applies directly with budget $|C|+k+|X|\le |Y|$. The matching bound need not be tight.

This is a conditional certificate for the normalized instance, not a universal repair bound or a complete radius-four theorem.

[Lean source](../lean/RadiusFourOneReserve.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. The three axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
