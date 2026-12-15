# §112 双入口长路径：距离奇偶的算术

考虑一条长为 $l$、在两个端点接回核心图的路径。核心图内端点距离记为 $d$。本节核验四步加长归约所需的算术，**尚未形式化这些公式等于实际图距离，也没有在 Lean 中证明完整的长路径归约**。

- **根在核心内。** 若根到两端的距离为 $a,b$，用位置 $t=\lfloor(b+l-a)/2\rfloor$ 分成两段。端点暂计在内。加长四步后，两段各新增两个连续距离值，均恰有一个偶数，故总数加二。Lean 中以两段连续距离序列定义计数。
- **根在路径内。** 用新位置 $i$ 选取旧位置：靠左或靠右一格时分别仍靠该端一格，否则向左平移两格。若 $l\ge d+2$ 且 $|a-b|\le d$，则到核心内任一点的距离公式 $\min(i+a,l-i+b)$ 在新旧位置对应下奇偶不变。
- **环的计数公式。** 偶数长度 $n$ 用 $n/2$，奇数长度用 $1+2\lfloor(n-1)/4\rfloor$；两式对 $n$ 加四都恰加二。本节验证公式的增量，尚未证明公式与环距离计数相等。

[Lean](../lean/CorridorParityArithmetic.lean)：`corridorEndpointCount_grow`、`corridorRootDistanceFormula_grow_parity`、`cycleEvenShellFormula_grow`。Lean 4.33.1 严格警告检查通过，无 `sorryAx`。证明说明 CC BY 4.0；Lean 源码 MIT。
