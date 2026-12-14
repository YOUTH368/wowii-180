<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §83. Attaching a pivot through an adjacent pivot or anchor

Use the same fixed-root setting as [§82](82-radius-four-parent-surplus.md). Let the pivots $X\subseteq W$ dominate the hard holes, and let $Y\subseteq W$ be independent with $|Y|\ge 2|X|-1$. We obtain the fixed-root pinned witnesses if two pivots are adjacent or if any pivot is adjacent to a fourth-layer vertex in $I$.

If two pivots share a hard parent, §82 applies. Otherwise choose an exceptional pivot $x$ with an adjacent pivot or anchor and omit the demand of a hard parent $p$ of $x$. For each other pivot retain one hard parent, which cannot be $p$. Attach $x$ through its neighboring pivot, or retain its anchor as at most one extra vertex. An anchor has a free layer-three predecessor because the anchor is in $I$. All hard holes still see a retained pivot or are themselves retained.

This retains at most $|X|-1$ parents and $|X|+1$ fourth-layer vertices, and omits one demand. If no hard third-layer demand remains, every hard hole has the same parent $p$, so the earlier one-parent cover applies with $Y$ nonempty.

Combining §§82–83, the direct twice-minus-one criterion leaves only the case where the chosen pivots are independent and unanchored and all have distinct sole hard parents. Even this is a restriction within the twice-minus-one regime; it is not a proof for arbitrary radius-four graphs.

[Lean source](../lean/RadiusFourLinkedPivot.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` with `-DwarningAsError=true`. The two theorem axiom audits report only propext, Classical.choice and Quot.sound.
