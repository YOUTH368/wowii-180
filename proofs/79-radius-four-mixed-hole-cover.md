<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §79. Mixed covers and independent unanchored domination

In a normalized radius-four instance with nonempty hard-hole set $W$, retain a prescribed set $C$ of hard third-layer parents, and choose a set $X$ of pivots in $W$. The closed neighborhoods of $X$, together with the holes adjacent to $C$, must cover $W$. The pivots adjacent to $C$ attach directly. The other pivots must match to distinct neighboring hard parents, which are necessarily outside $C$. If the number of pivots plus the number of retained parents is no more than the size of an independent set in $W$, the pinned inequality follows.

The proof runs the internal-root construction on the unmatched-by-reservation pivots only. No parent of such a pivot is in $C$, so the strict expansion condition on independent unanchored pivot sets is unchanged. The mixed-root forest then attaches these pivots, and the reserved parents attach the others.

As a separate corollary, an independent dominating set of unanchored holes in the normalized instance always matches to parents by strict expansion. Taking a maximal independent set covers every normalized instance in which **all** hard holes are unanchored, with no restriction on their adjacency graph. This statement is about the already normalized instance: an arbitrary exchange can create new anchors.

[Lean source](../lean/RadiusFourMixedCover.lean), including `radius4_witnesses_of_mixed_hole_cover` and `radius4_witnesses_of_normalized_unanchored_holes`. Strict Lean 4.33.1 checking reports only the standard three axioms. The general availability of a mixed cover with the required budget remains open here.
