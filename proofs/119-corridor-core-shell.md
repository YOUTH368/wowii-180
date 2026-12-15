<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §119 核心根的实际偶距集合

在连通核心 H 的端点 u、v 间加入长 L 的路径，内部无其他邻边。若 L 至少比 H 中的端点距离多 2，则把路径再延长 4 时，每个旧核心根的实际偶距集合恰好多 2 个顶点。

固定旧核心根 x，记 A、B 为它到 u、v 的旧距离。[§115](115-corridor-terminal-walks.md) 证明了到路径内部位置 a 的距离为 `min(A+a, B+L−a)`。在 `t = floor((B+L−A)/2)` 处分割，把平局归入左侧；右侧反射坐标。两段于是分别成为 `A+a`（1≤a≤t）和 `B+a`（1≤a≤L−t−1）。核心三角不等式加上 L 的下界保证分割点在所需范围内。L 增加 4 时，t 增加 2，两段各延长两个位置，各恰增加一项偶距。原核心上的距离由 [§114](114-corridor-core-metric.md) 保持。

[CorridorCoreShell.lean](../lean/CorridorCoreShell.lean) 严格核验上述实际顶点计数。和 [§118](118-corridor-interior-shell.md) 合起来，每个旧根都有一个新根使偶距数恰增 2。仍须处理不由旧根这样得到的四个新内部根，才能推出最大偶距数的上界及完整缩短归约。
