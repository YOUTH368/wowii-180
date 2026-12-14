<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §93. Connected domination through a twice-subdivided edge

Replace an edge $uv$ by $u-a-b-v$, as in [§91](91-twice-subdivision.md). An old connected dominating set $D$ lifts to a new connected dominating set of size exactly $|D|+2$.

- If either endpoint belongs to $D$, add both new vertices. The new path replaces any removed edge in a walk inside $D$. Any old domination lost along $uv$ is replaced by adjacency to one of the two new vertices.
- If neither endpoint belongs to $D$, add $u$ and $a$. The old set already has a neighbor of $u$ other than $v$, so both additions connect to it. The other new vertex $b$ is dominated by $a$.

There are two more graph vertices, so the leaf lower bound certified by the original connected dominating set is preserved. The Lean result constructs a new spanning tree attaining at least that lower bound. It does not yet connect arbitrary old spanning-tree witnesses to that domination bound, handle the old two-vertex boundary for that transfer, or establish distance parity for bipartite blocks. See [§92](92-twice-subdivision-transfer.md) for the conditional #180 transfer.

[Lean source](../lean/TwiceSubdivisionDomination.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. Both theorem audits report only `propext`, `Classical.choice` and `Quot.sound`.
