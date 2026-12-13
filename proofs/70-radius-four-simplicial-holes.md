<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 70. 第四层硬难点可逐次消去单纯点

设 \(G\) 为至少有两个顶点的有限连通简单图，指定根 \(r\) 的离心率至多四，\(I\) 是任意指定独立集。沿用 [§68](68-radius-four-cluster-holes.md) 和 [§69](69-radius-four-bipartite-holes.md) 的记号。假设硬难点集 \(W\) 非空，并满足：

1. \(G[W]\) 的每个非空诱导子图都有单纯点，即其邻点彼此相邻的点。这是有限弦图的标准等价条件（见 [Dirac, 1961](https://doi.org/10.1007/BF02992776)），本节的 Lean 定理直接使用这条条件。
2. 在 \(I\cap L_4\) 中没有邻点的每个硬难点，在 \(G[W]\) 中都是单纯点。

则存在固定根的生成树与诱导二分图见证，保留 \(I\) 中所有距根为偶数的顶点。取原题所需的最大独立集、最大化偶距离类的根即可得到原不等式的对应情形。不同难点共享前驱没有限制。与 §69 不同，**这里允许两个无锚难点相邻**，例如带一个悬挂顶点的三角形中，不接悬挂点的两个三角形顶点同时无锚。

## 单纯点消去与紧团划分

按 §68 约化，除非已经得到见证，否则保留一个非空的严格盈余难点集。缩小难点集且保留原第四层的固定点，不破坏两条条件。

在非空剩余集 \(T\) 中选择一个单纯点 \(v\)，取其在 \(T\) 中的闭邻域为一个团块，并删除这块。每次选出的 \(v\) 与后续顶点无边，所有选点因此组成独立见证，大小恰等于团块数。

若无锚点 \(x\) 在这块中，那么它不邻接任何仍留在该团块之外的点 \(y\)：若 \(x=v\)，来自闭邻域定义；否则 \(x\) 邻接 \(v\)，若它也邻接 \(y\)，由 \(x\) 是单纯点可知 \(v\) 邻接 \(y\)，矛盾。因而不同块的无锚点互不相邻，可以使用 §68 的紧团划分判据。不需要优先选无锚点或事后合并团块。

## Lean 核验

[RadiusFourSimplicial.lean](../lean/RadiusFourSimplicial.lean) 含 `simplicial_clique_partition_with_marked` 和端到端的 `conjecture180_witnesses_of_dist_le_four_of_simplicial_holes`。Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在 `lean/` 中运行 `lake build RadiusFourSimplicial` 和 `lake env lean -DwarningAsError=true RadiusFourSimplicial.lean`。仅用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。

一般的弦难点图若有非单纯的无锚难点，不在本节保证内；一般直径四与完整猜想仍未解决。
