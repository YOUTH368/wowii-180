<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 66. 用 Hall 条件构造第四层前驱森林

沿用 [§64](64-radius-four-parent-forest.md) 的固定根及 \(I,Q,J,U,W\) 记号，假设 \(W\ne\varnothing\)。取覆盖 \(W\) 的枢纽集 \(X\)（每个硬难点属于 \(X\) 或邻接 \(X\)），以及独立见证 \(Y\subseteq W\)，满足 \(|X|\le |Y|\)。取活跃前驱 \(L\subseteq U\)，其中每个前驱均邻接 \(X\)。设 \(X_0\subseteq X\)，不在 \(X_0\) 的枢纽都给定一个邻接的锚点，而锚点邻接 \(Q\cup J\)。

对 \(H\subseteq X\)，记 \(N_L(H)\) 为 \(L\) 中至少邻接 \(H\) 一点的所有前驱。若同时满足：

1. 每个 \(H\subseteq X\) 均有 \(|N_L(H)|\ge |H|\)；
2. 每个非空 \(H\subseteq X_0\) 均有 \(|N_L(H)|>|H|\)；

则得到保留 \(I\) 中偶距离顶点的固定根见证，无须事先给出匹配或森林。取最大独立集与最大偶距离类的根，就得到原不等式在该条件下的情形。

## 构造

第一条由 Hall 婚配定理产生一个单射 \(m:X\to L\)，使 \(m(x)\) 邻接 \(x\)。未匹配标签及 \(X\setminus X_0\) 的匹配标签都是根。对 \(x\in X_0\)，从 \(m(x)\) 指向 \(x\) 可用的前驱。任取非空的非根标签集合 \(S\)，其匹配原像 \(H\) 满足 \(|H|=|S|\)。第二条保证存在一个 \(N_L(H)\) 中的标签在 \(S\) 外，因此 \(S\) 有出口。

于是每个标签都能走到某个根：否则全部走不到根的标签构成一个非空无出口集合。按到根的最短路长度选择后继，深度每步恰减一。这给出了 §64 所需的完整森林数据。该构造允许不同枢纽共享前驱，且对有锚枢纽只要求普通 Hall 条件。

## Lean 核验

[RadiusFourHall.lean](../lean/RadiusFourHall.lean) 包含 `parent_exit_depth`、给定匹配的 `conjecture180_witnesses_of_dist_le_four_of_strict_parent_hall`，以及无须给定匹配的 `conjecture180_witnesses_of_dist_le_four_of_parent_hall_conditions`。Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，只用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。可在 `lean/` 中运行 `lake build RadiusFourHall`，再运行 `lake env lean -DwarningAsError=true RadiusFourHall.lean`。

这不是一般直径四证明：尚未证明可为任意硬难点配置找到满足两个 Hall 条件的枢纽集。[§65](65-radius-four-parent-blocks.md) 对部分不必构造森林的情形给出另一种判据。
