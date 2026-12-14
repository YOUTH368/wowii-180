<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §91. Independence and parity under two-vertex subdivision

We model the replacement of an edge $uv$ by $u-a-b-v$ on the disjoint sum of the old vertex type with two new vertices. This is a step toward transferring known #180 bounds to more graphs of unbounded diameter.

**Independence number.** The new graph has independence number exactly one more than the old graph. Any old independent set extends by a new vertex not adjacent to it. Conversely, an independent set of the new graph uses at most one new vertex. If it contains both old endpoints, it contains neither new vertex, and deleting an endpoint gives an old independent set. Otherwise deleting any new vertex present suffices.

**Even-distance count.** Suppose each root in the new graph has the parity profile of a projected old root on the old vertices, and exactly one new vertex is at even distance from it. Then each even shell is the corresponding old shell plus one. If every old root projects to itself, the maximum even-distance count increases by exactly one. The Lean theorem takes these parity conditions as hypotheses; it does not establish them for an arbitrary subdivision or prove the block-decomposition step.

These are reusable parts of a diameter transfer. This release does not verify the spanning-tree or induced-bipartite transfer, the full bipartite-block reduction, or #180 on arbitrary graphs.

[Lean source](../lean/TwiceSubdivision.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`; the named axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
