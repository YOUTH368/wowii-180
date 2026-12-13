<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# 69. 第四层硬难点成二分图且无锚点之间独立

沿用 [§68](68-radius-four-cluster-holes.md) 的固定根记号。设 \(G\) 是至少有两个顶点的有限连通简单图，\(r\) 的离心率至多四，\(I\) 为指定独立集。假设硬难点集 \(W\) 非空，且：

1. \(G[W]\) 是二分图；
2. 在 \(I\cap L_4\) 中没有邻点的那些硬难点两两不相邻。

则存在固定根的生成树与诱导二分图见证，并保留 \(I\) 中所有距根为偶数的顶点。用最大独立集和最大化偶距离类的根，即得原不等式在这一子类中的结论。不同难点共用前驱没有限制。本证明仍依赖第二个条件；**没有证明一般二分难点图，更没有证明一般直径四图**。

## 二分图的紧团划分

对于二分顶点集 \(A\cup B\)，令 \(N(S)\subseteq B\) 为 \(S\subseteq A\) 的全部邻点。取使 \(|S|-|N(S)|\) 最大的 \(S\)，记 \(C=N(S)\)。

- 用最大缺额与 \(S\cup T\) 比较，得到 \(A\setminus S\) 可以匹配到 \(B\setminus C\)。
- 反向可将 \(C\) 匹配到 \(S\)。若某个 \(T\subseteq C\) 在 \(S\) 内的邻点集 \(F\) 比 \(T\) 小，则 \(N(S\setminus F)\subseteq C\setminus T\)，令 \(S\setminus F\) 的缺额更大，矛盾。

所以独立集 \(Y=S\cup(B\setminus C)\) 外的每个顶点，都可匹配到 \(Y\) 中不同的一个邻点。每个匹配边成一块，\(Y\) 中剩余点各自成块。这是一个以 \(Y\) 为指标、块数恰 \(|Y|\) 的团划分。

## 应用于第四层

[§68](68-radius-four-cluster-holes.md) 的约化会缩小 \(W\)，保留原来 \(I\cap L_4\) 中的所有固定顶点，因此两条假设都传到约化后的非空 \(W\)；若下一次交换使 \(W\) 变空，约化已直接给出见证。对非空余下部分，使用上述紧团划分。无锚硬难点独立，尤其不同团内的无锚顶点之间没有边，满足 §68 的严格盈余团划分判据。

## Lean 核验

[RadiusFourBipartiteHoles.lean](../lean/RadiusFourBipartiteHoles.lean) 含紧团划分和 `conjecture180_witnesses_of_dist_le_four_of_bipartite_holes_of_isBipartite`。Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在 `lean/` 运行 `lake build RadiusFourBipartiteHoles`，再运行 `lake env lean -DwarningAsError=true RadiusFourBipartiteHoles.lean`。仅用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。
