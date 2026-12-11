# Lean 部分形式化 / Partial formalization

本目录不是 WOWII 第 180 题的一般证明。它形式化了 [§50 第 1 部分](../proofs/50-independence-at-most-two.md)：当图与其补图均连通、且没有独立三元组时，任意指定独立集包含于一个恰有四个顶点的诱导二分子图。

[源文件](PinnedFour.lean)中的五个定理：

- `edge_covered_by_two_matching_edges`：补图中一条边的两端可由一个两边匹配覆盖。
- `four_of_two_nonedges`：由两对不相邻点构造四点诱导二分见证。
- `four_vertex_bipartite_witness`：上述指定独立集的四点见证。
- `induced_bipartite_card_le_four`：任何诱导二分见证至多四点。
- `maximum_pinned_bipartite_order_four`：合并存在性与上界，最大阶恰为 4。

五个定理均通过 Lean 4.33.1 检查；启用警告即错误。文件不含 `sorry`。文件底部的 `#print axioms` 输出仅为 `propext`、`Classical.choice`、`Quot.sound`。预算与连通支配集论证、§49–53 的其他结论及完整猜想不在这次核验范围内。

## 复现

需安装 [Elan](https://github.com/leanprover/elan)。在仓库根目录：

```sh
cd lean
lake update
lake exe cache get
lake env lean -DwarningAsError=true PinnedFour.lean
```

`lean-toolchain` 和 `lakefile.toml` 分别固定 Lean 版本与 Mathlib 提交。项目的原创 Lean 代码采用 [MIT](../LICENSE-MIT)，证明文档沿用 [CC BY 4.0](../LICENSE-CC-BY-4.0.md)。
