<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §129. Exact local deficiency at an unsupported hard-hole edge

Let $W$ be the hard fourth-layer holes and $U$ their hard third-layer parents. For a marked hole $x$, consider an adjacent hole $y$ with no parent in common with $x$. Write $P=N_U(y)$, and let $Q$ consist of the holes other than $y$ that are nonadjacent to $y$ and use none of the parents of $x$.

The guarded-exchange condition of §110 is equivalent to this local budget at each such directed edge: every independent subset $A$ of $Q$ satisfies
$$|P| + |N_{U\setminus P}(A)| \ge |A|+2.$$

An independent exchange touching $x$ through $y$ and using none of $x$'s parents is exactly of the form $A\cup\{y\}$ for such an $A$. Its parent set is the disjoint union of $P$ and $N_{U\setminus P}(A)$, so it is nonexpanding precisely when the budget fails. Conversely, a failure of the guard supplies a neighbor $y$ and the companion set obtained by removing $y$ from the offending exchange.

Unlike §128, the exact test does not require a separate reserve exclusive to $y$ inside $Q$. With the other §110 assumptions (marked holes initially have no fourth-layer anchor, other hard holes have a replacement parent, and the root has eccentricity at most four), this gives the pinned #180 witnesses. It characterizes the guard, not the full eccentricity-four case.

Lean: [RadiusFourLocalDeficiency.lean](../lean/RadiusFourLocalDeficiency.lean). The headlining results are `exchange_parent_guard_iff_local_deficiency` and `conjecture180_witnesses_of_local_deficiency_guard`.
