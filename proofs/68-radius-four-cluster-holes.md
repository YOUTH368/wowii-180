<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 68. 第四层硬难点互不相连地成团

设 \(G\) 是至少有两个顶点的有限连通简单图，\(r\) 的离心率至多四，\(I\) 是任意独立集。沿用 [§66](66-radius-four-parent-hall.md) 的 \(Q,J,U,W\) 记号。若 \(W\) 非空，且 \(G[W]\) 的每个连通分量都是团，则固定根的生成树和诱导二分图见证存在，并保留 \(I\) 中全部偶距离顶点。对原题，取最大独立集和最大化偶距离类的根即可。**不同团的第三层前驱可以任意共用**，第一层结构也不受限制。

## 约化不会丢失最后一个难点

按 [§62](62-radius-four-bulk-exchange.md) 对无锚的独立难点进行交换。若某次交换将令 \(W\) 变空，其移除的硬前驱已经覆盖原来的全部 \(W\)，且数目不超过该次交换的独立难点数，可直接用 [§59](59-radius-four-parent-cover.md) 得到交换前的见证。因此可以保持 \(W\) 非空，直到得到严格前驱盈余。约化只缩小难点集，由不相连的团组成这一性质不变。

## 一团一个代表，前驱不足则预留

在约化后的 \(W\) 中，每团取一个代表，组成独立见证 \(Y\)。每团的候选前驱取所有邻接该团任一点的 \(U\) 顶点。用 [§67](67-radius-four-reserved-parents.md) 的最大 Hall 缺额分解预留 \(C\)：

- 被分到缺额一侧的团，所有成员都已由 \(C\) 覆盖，因为每个硬难点都有硬前驱。
- 其余每团选一个枢纽。团若邻接 \(C\)，选与 \(C\) 相邻的枢纽；否则用 Hall 匹配选一个前驱，再选与该前驱邻接的枢纽。
- 后一类枢纽中的无锚顶点分属不同团，因而独立，严格盈余保证了它们在排除 \(C\) 后仍满足严格 Hall 条件：这些团本来就不邻接 \(C\)。

预留前驱数加上保留枢纽数不超过团数，也就是 \(|Y|\)。每团均由预留前驱或所选枢纽覆盖。若 \(C\ne\varnothing\)，使用预留前驱判据；若 \(C=\varnothing\)，使用 [§66](66-radius-four-parent-hall.md) 的原判据。

同一证明还核验了一个更一般的局部判据：已满足严格盈余的 \(W\) 可用任一团划分，只要团数不超过独立见证数，且**不同团中的无锚顶点**互不相邻。一般的 \(W\) 尚未证明总满足这个条件。

## Lean 核验

- [RadiusFourNormalize.lean](../lean/RadiusFourNormalize.lean)：`radius4_witnesses_or_nonempty_strict`。
- [RadiusFourCliqueParts.lean](../lean/RadiusFourCliqueParts.lean)：`radius4_witnesses_of_strict_clique_partition` 及端到端的 `conjecture180_witnesses_of_dist_le_four_of_cluster_holes`。
- Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，仅用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。在 `lean/` 中运行 `lake build RadiusFourCliqueParts`，再运行 `lake env lean -DwarningAsError=true RadiusFourCliqueParts.lean`。

不是一般直径四证明，未包括最初 \(W\) 为空或硬难点图任意的情形。
