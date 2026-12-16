<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §128 只在可能参与交换的局部集合中检查父点

沿用 [§110](110-radius-four-guarded-normalization.md) 的记号，W 为第四层的困难点集，U 为其第三层困难父点，Bad 为初始无锚且要保持无锚的标记点。对从标记点 x 出发的困难边 xy，如果没有共享父点，可用更局部的条件检查 y。定义 Q(x,y) 为 W 中除 y 外、既不与 y 相邻、也不与 x 的任何困难父点相邻的顶点集合。

若一个独立交换 H 含 y 且不会耗掉 x 的任何父点，则 H 除 y 外都在 Q(x,y)。只要 Q 内任一独立集 A 的父点缺额至多 d，且 y 有至少 d+2 个在 Q 上没有邻点的困难父点，H 的父点数便严格大于其顶点数。理由是 H 去掉 y 后的父点至少有 |H|−1−d 个，与 y 保留的父点不重合。这样的 H 不是规范化允许的不扩张交换。

[RadiusFourLocalParentGuard.lean](../lean/RadiusFourLocalParentGuard.lean) 核验每条相关边满足共享父点或上述局部条件时，[§110](110-radius-four-guarded-normalization.md) 的保护机制仍有效；其余未标记困难点仍需可由单一父点覆盖其困难闭邻域。相较 [§111](111-radius-four-private-parent-guard.md)，父点可以和 Q 之外的困难点共享，不再要求全局专属，缺额上界也可因边而异。这仍是固定根离心率至多 4 的充分条件，不是全直径 4 定理。
