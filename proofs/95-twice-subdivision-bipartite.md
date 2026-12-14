<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §95. Two-vertex subdivision in a bipartite graph preserves the #180 witnesses

In a finite connected **bipartite graph**, replace any edge $uv$ by $u-a-b-v$. Extend an old two-coloring by giving $a$ the old color of $v$, and $b$ the old color of $u$. Distances in a connected two-colored graph are even exactly for pairs of the same color.

Therefore each old root keeps its original parity profile on old vertices. The new roots $a$ and $b$ have the profiles of $v$ and $u$ respectively on old vertices. Exactly one of $a,b$ is at even distance from every root because they have opposite colors. The largest even shell increases by exactly one.

With [§94](94-twice-subdivision-leaves.md), these facts give a fully checked transfer of the unpinned fixed-root #180 witnesses: if the old bipartite graph has the witnesses, the twice-subdivided graph does too. No separate metric hypotheses are required in this class.

The theorem assumes the **whole graph is bipartite**. It does not prove the corresponding result for a bipartite block inside an otherwise nonbipartite graph, and it does not prove the full conjecture on arbitrary graphs.

[Lean source](../lean/TwiceSubdivisionBipartite.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. The four axiom audits show only `propext`, `Classical.choice` and `Quot.sound`.
