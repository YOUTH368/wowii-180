# WOWII 第 180 题：顶点连通度与旧独立数下界

设 \(\kappa\) 为顶点连通度，\(\delta\) 为最小度（完全图取 \(\kappa=n-1\)）。对任意至少两点的连通图，
\[
L+b\ge 2\alpha+\kappa-1.
\]
若 \(\delta>\kappa\)，可加强为 \(L+b\ge 2\alpha+\kappa\)。此外，所有三连通图都至少有 \(L+b\ge 2\alpha+3\)。这些结论给出第 180 题若干新子情形，不是一般证明，也不是第 177 题中关于第二小度数的完整结论。

## 删除一个独立点的邻居

\(\kappa=1\) 时 [DeLaViña–Waller 的下界](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf/) \(L+b\ge2\alpha+1\) 已足够。以下设 \(\kappa\ge2\)。

取最大独立集 \(I\) 和 \(y\in I\)。选 \(y\) 的 \(\kappa-1\) 个邻居组成 \(X\)；它们都在 \(I\) 外。\(H=G-X\) 至少有两点且连通，并且 \(\alpha(H)=\alpha(G)\)。在 \(H\) 的一棵最大叶数生成树上，把 \(X\) 各点都挂到 \(y\)。由此加入 \(\kappa-1\) 个新叶子，至多失去 \(y\) 这一个旧叶子。又因为 \(H\) 是诱导子图，\(b(G)\ge b(H)\)。因此
\[
 L(G)+b(G)\ge L(H)+b(H)+\kappa-2\ge 2\alpha(G)+\kappa-1.
\]

若 \(\delta>\kappa\)，\(H\) 的每个顶点度至少为 \(\delta-(\kappa-1)\ge2\)，所以 \(H\) 至少有三点，且无一度点。由[旧下界的等号必要条件](18-independence-bound-equality.md)，\(L(H)+b(H)\ge2\alpha(H)+2\)，代入即得加强式。更一般地，只要能为某个 \(y\) 选到这样的 \(X\) 使 \(H\) 至多一个一度点且至少三点，或 \(y\) 是某棵 \(H\) 的最大叶数生成树的内点，同样得到加强式。

## 三连通情形

令 \(C=V(G)\setminus I\)，它有 \(m\) 个诱导分量。若这些分量都是团，[团状覆盖的连通度下界](18-independence-bound-equality.md)给出 \(L+b\ge2\alpha+\kappa\ge2\alpha+3\)。

否则，某个非团分量 \(Q\) 内可选两个不相邻点，其他分量各选一点，再加上 \(I\)；由此得 \(b\ge\alpha+m+1\)。在 \(Q\) 内取任一棵生成树的叶 \(v\)，则删 \(v\) 后 \(Q\) 仍非空连通。\(G-v\) 连通，因此可以用至多 \(m-1\) 个 \(I\) 点连起剩余的 \(C\) 分量。这个连通集支配其他 \(I\) 点（它们在 \(G-v\) 仍有 \(C\) 邻居），也支配 \(v\)（它仍有 \(Q\) 中的邻居），故是大小至多 \(|C|+m-2\) 的连通支配集。于是 \(L\ge\alpha-m+2\)，两项相加得 \(L+b\ge2\alpha+3\)。

## 对第 180 题

记 \(P\) 为最大距离奇偶类大小。普遍下界覆盖 \(P\le\alpha+\kappa-2\)；加强式覆盖 \(P\le\alpha+\kappa-1\)。特别地，所有三连通图在 \(P\le\alpha+2\) 时都满足奇偶对称形式。一般情形仍未解决。
