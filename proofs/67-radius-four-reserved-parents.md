<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 67. 第四层预留前驱与 Hall 缺额

设根的离心率至多四，记号沿用 [§66](66-radius-four-parent-hall.md)。原来的判据对所有保留枢纽使用同一套路；这次把它们拆开。

先直接保留一组非空的硬前驱 \(C\subseteq U\)。对保留的枢纽 \(X\)，只在其中需要森林处理的子集 \(X_f\) 上使用 Hall 条件；其余枢纽必须邻接 \(C\)。森林使用的前驱 \(L\subseteq U\) 与 \(C\) 不交，并且都邻接某个保留枢纽。全部硬难点须属于 \(X\) 或邻接 \(X\cup C\)。独立见证 \(Y\subseteq W\) 须有 \(|C|+|X|\le|Y|\)。

若 \(X_f\) 的前驱集满足普通 Hall 条件，且 \(X_f\) 中无锚枢纽满足严格 Hall 条件，便有固定根的生成树和诱导二分图见证，并保留 \(I\) 中的偶距离顶点。这里锚点仍按 §66 连接到 \(Q\cup J\)。取原题所需的最大值即为原不等式的对应情形。

证明沿用 §64 的森林计数：只为 \(X_f\) 中匹配到取消需求的零深度前驱的枢纽补锚，其余通过森林一侧或 \(C\) 接入。把 \(C\) 的代价加入预算；它与森林前驱不交，所以至少保留一个未取消的硬前驱需求。

## 如何选出可预留的候选前驱

另一个定理适用于任意有限需求集 \(J\) 及邻集映射 \(N\)。选使 \(|S|-|N(S)|\) 最大的 \(S\subseteq J\)，记 \(C=N(S)\)，其中 \(N(S)=\bigcup_{j\in S}N(j)\)。它满足
\[
 |C|+|J\setminus S|\le|J|,\qquad
 |N(T)\setminus C|\ge |T| \quad(T\subseteq J\setminus S).
\]
第一式与空集比较；第二式比较 \(S\cup T\) 与 \(S\) 的缺额。这把**普通 Hall 条件不足**的部分与仍可匹配的剩余部分分开。该结论本身不保证存在合适的枢纽、覆盖或严格 Hall 条件；这些是继续处理一般难点图时仍须证明的部分。

## Lean 核验

[RadiusFourReserved.lean](../lean/RadiusFourReserved.lean) 含 `exists_hall_reservation` 及 `conjecture180_witnesses_of_dist_le_four_of_parent_hall_with_reserved_parents`。使用 Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在 `lean/` 中运行 `lake build RadiusFourReserved`，再运行 `lake env lean -DwarningAsError=true RadiusFourReserved.lean`。只用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。
