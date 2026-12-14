<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §92. Lifting a bipartite witness through a twice-subdivided edge

Replace an edge $uv$ by $u-a-b-v$ as in [§91](91-twice-subdivision.md). Every old induced bipartite witness lifts to one with two more vertices, by keeping its old vertices and adding $a$ and $b$.

If both old endpoints were kept, their colors were opposite, because $uv$ was an edge of the old induced graph. The length-three replacement path extends those colors. If exactly one endpoint was kept, extend from that endpoint along the new path; if neither, add the isolated edge $ab$ with opposite colors. The remaining old edges keep their colors.

The accompanying transfer theorem assembles this witness with §91's independence bound and parity counting. If the new graph has the prescribed old-root parity profiles and every old spanning-tree witness can be transported without losing leaves, the original unpinned fixed-root #180 witnesses transfer to the new graph. Both those conditions are explicit hypotheses of the transfer theorem, not consequences proved here. In particular this is not a full bipartite-block or arbitrary-diameter theorem.

[Lean source](../lean/TwiceSubdivisionTransfer.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. Both theorem audits report only `propext`, `Classical.choice` and `Quot.sound`.
