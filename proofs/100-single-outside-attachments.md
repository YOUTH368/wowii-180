# §100 只检查核心外的连通分量

设连通图有一个诱导、连通的二分核心。**把核心顶点暂时删掉，只看外部的各个连通分量。如果每个分量的邻居在核心里至多有一个，那么核心任意边的二次细分都保留原有的 #180 见证。** 一个外部分量可以有许多顶点、奇环和多条通往同一核心顶点的边。

证明先将新判据与 §99 的分离判据比较。若各外部分量只接一个核心顶点，删去核心内部边后，从核心顶点出发的游走可进入相连的外部分量，但重新进入核心时只能回到出发点。反之，若某外部分量接到两个不同核心顶点，分量内的游走和两条附件边可把两点连起来，违反 §99 的分离判据。应用 §99 即得细分传递。

[Lean](../lean/OutsideCore.lean)：`core_separation_of_outside_components`、`outside_components_of_core_separation`、`twiceSplit_transfer_of_single_outside_attachments`。Lean 4.33.1 严格警告核验；无 `sorryAx`，公理不超出 `propext`、`Classical.choice`、`Quot.sound`。

这里只给出子类的传递规则，仍以原图的见证为前提。尚未形式化由标准极大二连通块的定义直接推出此判据；一般 #180 也仍未解决。

证明说明 CC BY 4.0；Lean 源码 MIT。
