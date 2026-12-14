<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §88. Repairing unsupported hard-hole edges with one extra pivot

Fix the same radius-four setting as [§87](87-radius-four-shared-parent-edges.md). Call a hard-hole edge unsupported if its endpoints have no common hard third-layer parent. It suffices that all unsupported edges are incident to a single vertex. Supported edges may still be arbitrary. The statement is about the original hard holes and retains the original pins.

In a normalized instance, take a maximum-deficiency independent set $S$, and reserve its parents $C=N_U(S)$. Write $\delta=|S|-|C|$. If $\delta=0$, independent-set Hall holds and [§86](86-radius-four-independent-parent-hall.md) applies. Otherwise, among the holes with no parent in $C$, distinguish those adjacent to $S$ from the remainder. Suppose the former are covered by an extra pivot set $A$ contained in $S$ with $|A|\le\delta$.

The remaining holes are anticomplete to $S$, so comparison with $S$ proves Hall on their independent subsets. Take a maximum independent set $X$ of those holes, which dominates them and can be matched. Each extra pivot in $A$ already has a reserved parent, so only $X$ needs matching. The witness $S\cup X$ pays for $C$, $A$, and $X$.

Any edge from $S$ to a hole without a reserved parent is unsupported. If all such edges are incident to one vertex $v$ and $v$ is in $S$, choose $v$ as the extra pivot. Otherwise, $v$ is the only possible hole missed by the reserve that still has a neighbor in $S$; one such neighbor suffices, if needed. Positive deficiency pays for that one pivot. The hypothesis persists through normalization because surviving holes retain all their parent labels.

This does not require every edge to have a shared parent, but arbitrary unsupported edges and the unrestricted diameter-four case are not covered.

[Lean source](../lean/RadiusFourLeakage.lean). Checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` using `-DwarningAsError=true`. Both theorem axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
