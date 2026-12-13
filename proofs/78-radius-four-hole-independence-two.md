<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §78. Hard-hole graphs of independence number at most two

Suppose the root has eccentricity at most four and the induced graph on the nonempty hard-hole set $W$ has no independent triple. Then the pinned inequality holds. This assumption is on the hard-hole graph, not the original graph. For example it allows an induced five-cycle as the entire hard-hole graph, which need not have a tight clique cover.

Normalize as in §62, which preserves the absence of an independent triple. In the normalized instance a dominating pivot set with a matching to distinct neighboring third-layer parents suffices whenever its size is within the witness budget. This uses §77's internal-root construction and §76's repair theorem, without requiring the pivots to be independent.

If a hole is universal in $W$, use it as a single pivot. Otherwise there is an independent pair to fund two pivots. Any nonadjacent pair dominates $W$, since an undominated vertex would complete an independent triple. So use such a pair if it has a matching to different parents. If no nonadjacent pair has a matching, all nonadjacent pairs have the same unique parent within the pair. If one parent covers every hole, apply the existing one-parent-cover theorem. Otherwise choose two holes with distinct parents. This pair dominates: a third hole missing both endpoints would have to share the parent of each endpoint, impossible.

[Lean source](../lean/RadiusFourSmallIndependence.lean): `radius4_witnesses_of_matched_dominating_holes` and `conjecture180_witnesses_of_dist_le_four_of_hole_independence_at_most_two`. Strict Lean 4.33.1 compilation reports only `propext`, `Classical.choice`, and `Quot.sound`. Arbitrary hard-hole graphs and the full conjecture remain open.
