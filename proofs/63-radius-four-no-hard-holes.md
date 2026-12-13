<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 63. 第四层没有难点时的三个充分条件

本节适用于有限非平凡连通简单图、离心率至多四的指定根 \(r\)，以及任意指定独立集 \(I\)。定理给出生成树和诱导二分子图，并保留 \(I\) 中所有距根为偶数的顶点。若 \(r\) 使偶距离类最大、\(I\) 是最大独立集，这便给出原题在该情形的不等式。

记 \(Q=L_3\setminus I\)，\(J\) 为 \(I\cap L_3\) 中有 \(Q\) 邻点的顶点，\(U=(I\cap L_3)\setminus J\)。假设每个 \(L_4\) 顶点在 \(Q\cup J\) 中有邻点（即硬难点集 \(W=\varnothing\)）。还需满足下列任一条件：

1. \(r\in I\)；
2. \(U\ne\varnothing\)；
3. 某个 \(d\in L_4\) 没有 \(Q\) 邻点（由 \(W=\varnothing\)，它有 \(J\) 邻点）。

## 证明要点

对 \(G[Q]\) 的每个连通分量选择一个代表；设代表数为 \(c\)。保留 \(Q\cup J\)，每个代表和每个 \(U\) 点各提出一个第二层前驱需求。无需保留第四层顶点，因为 \(Q\cup J\) 已支配这一层。标准连通支配集的付费预算为第一、三层独立集点数之和再加 \(c+1\)。这里“付费”指属于 \(I\) 或距 \(r\) 为偶数。

- 若 \(r\in I\)，第一层连通时可省掉根，并在 \(I\) 对侧加入一个第一层顶点；否则可在对侧加入两个不相邻的第一层顶点。
- 若 \(r\notin I\) 且 \(U\ne\varnothing\)，取一个 \(U\) 点及其第二层前驱 \(a\)。若 \(a\) 邻接 \(Q\)，可选其一个 \(Q\) 邻点作代表，让两个需求共用 \(a\)，节省一项，并将根加入 \(I\) 对侧。否则 \(a\notin I\)，可把根与 \(a\) 同时加入对侧。
- 若有第三条的 \(d\)，它不属于 \(I\)：若属于 \(I\)，任一第三层前驱必在 \(Q\)，矛盾。把 \(d\)、全部代表，以及不在 \(I\) 的根（若根在 \(I\)，取任一第一层邻点）放在 \(I\) 对侧。这些顶点独立：\(d\) 不邻接 \(Q\)，其余跨层非邻接来自距离差至少二。二分见证因此包含 \(I\) 以及 \(c+2\) 个额外顶点。

最后用连通支配集构造有足够叶子的生成树。第一、二条使用放宽的修补判据：允许空的第四层独立见证，仅当根不在 \(I\) 时要求存在未取消的前驱需求。

## Lean 核验

- [RadiusFourSoft.lean](../lean/RadiusFourSoft.lean)：`conjecture180_witnesses_of_dist_le_four_of_no_hard_holes`，以及第三条的单独定理 `conjecture180_witnesses_of_dist_le_four_of_soft_hole`。
- [RadiusFour.lean](../lean/RadiusFour.lean)：`conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem`。
- Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在 `lean/` 下运行 `lake build RadiusFourSoft`，再用 `lake env lean -DwarningAsError=true RadiusFourSoft.lean` 作严格复核。定理仅用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。

不涵盖 \(W\ne\varnothing\) 的一般情形，也不涵盖 \(r\notin I\)、\(U=W=\varnothing\)、且所有第四层顶点均有 \(Q\) 邻点的情形。
