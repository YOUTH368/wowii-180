<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 65. 第四层前驱分块：偶环与单点例外

沿用 [§64](64-radius-four-parent-forest.md) 的记号。固定离心率至多四的根 \(r\)、独立集 \(I\)、覆盖全部硬难点 \(W\) 的非空枢纽集 \(X\)，以及 \(W\) 中独立的见证集 \(Y\)。覆盖指每个难点属于 \(X\) 或邻接 \(X\)。

把一批硬前驱分成互不相交的块。每块分为不交的两侧 \(A,B\)，并允许在 \(A\) 中指定一个例外点（写作 \(E\subseteq A, |E|\le1\)）。每个枢纽须在**同一个**块中既邻接 \(A\) 又邻接 \(B\cup E\)；每个参与的前驱须邻接至少一个枢纽。记每块的费用
\[
g(A,B,E)=
\begin{cases}
|E|,& |A|=|B|+1,\\
0,&\text{其他情形}.
\end{cases}
\]
若 \(|X|+\sum g(A,B,E)\le |Y|\)，则有固定根的生成树与诱导二分图见证，保留 \(I\) 中所有偶距离点。取原题所需的最大偶距离类与最大独立集，即得原不等式在该条件下的结论。

## 为什么成立

每块若 \(|A|\le|B|\)，保留 \(A\)、取消 \(B\) 的前驱需求；否则保留 \(B\cup E\)、取消剩余需求。保留点数减去取消点数至多 \(g(A,B,E)\)。块互不相交，因而不重复计算取消项。保留所有枢纽：它们各能通过所选一侧接入，且支配取消了需求的前驱。由于 \(X\) 非空，至少保留一个硬前驱，足以使用 [修补判据](../lean/RadiusFour.lean)。

例如，两个枢纽都能通过同一对前驱接入时，可只保留其中一个（两侧各一个点，\(E=\varnothing\)）。更长的交替偶环同样无需额外一单位。若一个奇环仅在闭合处出现同侧的候选前驱对，先切开闭合边交替染色，再把闭合边的一个端点设为例外。只要仍满足上面的覆盖与费用条件，奇环也能处理。这个定理**不**证明任意前驱关系都可分成这些块；与需要外部锚点的森林同时使用，也不是本节形式化的内容。

## Lean 核验

[RadiusFourCycle.lean](../lean/RadiusFourCycle.lean) 包含 `parent_blocks_one_exception` 及 `conjecture180_witnesses_of_dist_le_four_of_parent_blocks`（另有单块版本）。Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在 `lean/` 中运行 `lake build RadiusFourCycle`，再用 `lake env lean -DwarningAsError=true RadiusFourCycle.lean` 严格复核。仅使用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。
