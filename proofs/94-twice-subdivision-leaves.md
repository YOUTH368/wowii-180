<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §94. Spanning-tree leaves do not decrease under two-vertex subdivision

Replace any actual edge by a length-three path, as in [§91](91-twice-subdivision.md). Every old spanning tree has a new spanning-tree witness with at least as many leaves. The subdivided edge need not belong to the old tree.

For order at least three, the nonleaves of the old tree form a connected dominating set. Deleting leaves leaves the nonleaf set connected: a leaf cannot be internal on a simple path. Every leaf has a nonleaf neighbor, since two adjacent leaves in a connected graph would form the entire two-vertex component. The nonleaf set also dominates in the old ambient graph. The connected-domination lift of [§93](93-twice-subdivision-domination.md) now produces the required leaf bound. For old order two, the two new vertices themselves are a connected dominating set of the new four-vertex path, giving two leaves.

Combining this with [§92](92-twice-subdivision-transfer.md), the Lean fixed-root transfer now needs only the distance-parity hypotheses. It does not establish those hypotheses for bipartite blocks or for general graph subdivisions, and it is not an arbitrary-diameter proof of #180.

[Lean source](../lean/TwiceSubdivisionLeaves.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. The three axiom audits list only `propext`, `Classical.choice` and `Quot.sound`.
