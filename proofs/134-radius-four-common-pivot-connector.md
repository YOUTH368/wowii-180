<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §134. One connector replacing several hard-parent assignments

Let X dominate the hard fourth-layer holes, let D be the pivots retaining an assigned parent, and let O be omitted hard parents. Every omitted parent must touch a retained pivot, and at least one hard parent must remain outside O. Suppose all pivots in X minus D can attach to one connector w. The connector must itself touch either a pivot in D or a third-layer vertex already available to the construction (a free or soft parent, or an assigned retained parent).

Retain X together with w. Each of these vertices has a route within the retained set to an available third-layer vertex. The parent image of D costs at most |D|, and the retained pivot set costs at most |X|+1. Thus the existing repair theorem gives the pinned witnesses whenever |D|+|X|+1 ≤ |Y|+|O| for an independent witness Y in the hard holes.

If the original pivot assignments are distinct and D is nonempty, omit precisely the parents assigned to X minus D. For k = |X minus D|, the budget then reads 2|X|+1 ≤ |Y|+2k. This is the saving of up to 2k−1 relative to the twice-pivot bound, even though only one extra connector is used. The connector need not be a hard hole. This is a sufficient construction, not a proof that every instance has a suitable connector.

Lean: [RadiusFourCommonConnector.lean](../lean/RadiusFourCommonConnector.lean), `conjecture180_witnesses_of_common_pivot_connector` and `conjecture180_witnesses_of_common_connector_with_distinct_parents`.
