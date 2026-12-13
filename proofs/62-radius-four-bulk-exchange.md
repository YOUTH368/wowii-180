# §62：批量交换与第四层的严格前驱盈余

沿用 [§59](59-radius-four-parent-cover.md) 的记号。设 $H⊆W$ 为非空独立集，其中没有顶点邻接 $I$ 中的第四层顶点。令 $P$ 是所有邻接 $H$ 的 $U$ 顶点。把 $I$ 换成 $K=(I\setminus P)∪H$：

- $K$ 仍然独立，且保留所有原偶距离指定点；$|K|+|P|=|I|+|H|$。
- 新的 $W$ 恰好是原 $W$ 中没有 $P$ 邻点的那些顶点，不会产生新的难点。原 $H$ 的每一点都有前驱，因此都会离开难点集。

在保持原独立集大小不减、保留原指定点、且不引入新难点的所有选择中，取一个难点数最少的 $K$。若该 $K$ 仍有上述一组非空难点 $H$，其前驱数必须严格大于 $|H|$；否则可再次交换，难点数严格减少。

Lean 4.33.1 核验了 [RadiusFourReduction.lean](../lean/RadiusFourReduction.lean) 中的 `radius4_exchange_hard_holes` 与 `radius4_exists_strict_parent_surplus`，无 `sorryAx`，只依赖标准三条公理。这里形式化的是交换和极小性约化，不包含用森林处理一般多团或二分难点图的后续证明。证明文档为 CC BY 4.0，代码为 MIT。
