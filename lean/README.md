# Lean 部分形式化 / Partial formalization

一般猜想已有 Jasper Luo 的外部反例，且我们已独立复跑其 Lean 验证。见[复核记录](../proofs/135-external-counterexample-verification.md)。本目录的适用范围不变。

本目录不是 WOWII 第 180 题的一般证明。它形式化了 [§50 第 1 部分](../proofs/50-independence-at-most-two.md)：当图与其补图均连通、且没有独立三元组时，任意指定独立集包含于一个恰有四个顶点的诱导二分子图。

[源文件](PinnedFour.lean)中的五个定理：

- `edge_covered_by_two_matching_edges`：补图中一条边的两端可由一个两边匹配覆盖。
- `four_of_two_nonedges`：由两对不相邻点构造四点诱导二分见证。
- `four_vertex_bipartite_witness`：上述指定独立集的四点见证。
- `induced_bipartite_card_le_four`：任何诱导二分见证至多四点。
- `maximum_pinned_bipartite_order_four`：合并存在性与上界，最大阶恰为 4。

五个定理均通过 Lean 4.33.1 检查；启用警告即错误。文件不含 `sorry`。文件底部的 `#print axioms` 输出仅为 `propext`、`Classical.choice`、`Quot.sound`。[DominatingPath.lean](DominatingPath.lean) 另外严格核验了 §50 的二步路径与连通支配论证：无独立三元组的连通图对任意根都有至多三点的连通支配集；若根免费，则收费点至多两个。该文件还形式化了 [§49](../proofs/49-anchored-block-reduction.md) 的预算换算：扩充连通支配集可无偿纳入所有免费顶点；带指定点的收费上界，等价于强制纳入所有免费点后的总点数上界。另已核验 §50 的一个奇侧收费分支：若指定的独立集完全位于奇距离侧，只需一个收费顶点。§50 中任意两点距离至多三，以及两项收费至多二的情形也已核验：偶距离侧有非根指定点；或奇距离侧有指定点而根在独立集中。另已核验偶距离侧有两个指定点的分支：根自动属于指定独立集，不强制保留根时只需一个收费顶点，强制保留根时至多两个。该文件中的十七个定理均无 `sorry`，只依赖上述基础公理，其中 `parity_dominating_budgets_of_no_independent_triple` 汇总了两种奇偶侧和所有指定点数的收费上界。[Section50.lean](Section50.lean) 将四点见证和收费上界合并为一个 Lean 定理，覆盖 §50 中图与补图均连通的情形。[JoinCertificates.lean](JoinCertificates.lean) 完成了补图不连通时的两种预算，且这一分支不限制独立数。[Section50.lean](Section50.lean) 的 `alpha_two_parity_budgets` 合并两种补图情形：对所有独立数至多二的非平凡连通图，同一个诱导二分见证支持普通与指定根两种连通支配预算。[LeafBridge.lean](LeafBridge.lean) 把支配预算转换为实际的生成树和诱导二分子图，证明第 180 题原不等式在两类图上成立：独立数至多二的连通图，以及补图不连通的连通图。两条定理以见证形式给出，叶数与二分子图阶数之和已达下界，取各自最大值只会增大左侧。割点归约及一般猜想仍未形式化。

[BoundedRadius.lean](BoundedRadius.lean) 已严格核验 **直径至多二** 的非平凡连通图满足原不等式。更一般地，只需有一个取得最大偶距离类的根的离心率至多二。此结果不限制顶点数，并直接构造生成树和诱导二分子图。可读[数学证明](../proofs/55-bounded-eccentricity-two.md)。下段说明直径三已完成的分支。

[RadiusThree.lean](RadiusThree.lean) 核验了离心率至多三时的固定根不等式：根在指定独立集中，或根的邻域诱导连通子图，均足以成立；两个不在指定独立集且不相邻的根邻点也是充分条件。当根取到最大偶距离类、指定独立集为最大独立集时即得原不等式。见[证明说明](../proofs/56-radius-three-local-conditions.md)。

第二批 [Lean 核验](RadiusThreeTight.lean) 覆盖四个条件：保留指定独立集的二分子图不能多出两点（不需要半径假设）；三层构造有足够大的二分见证；第三层的独立集顶点已由同层集外点覆盖；或两个不同第三层需求共用一个第二层前驱。最后两种情况下定理假定根不属于指定独立集；根在集内的情况由上一批处理。详见[证明说明](../proofs/57-radius-three-budget-savings.md)。

[RadiusThreeFinal.lean](RadiusThreeFinal.lean) 证明所有直径至多三的连通图，也覆盖某个实现最大偶距离类的根离心率至多三的情况。固定根定理另外保留独立集的偶距离顶点作为二分见证的指定点。见 [§58](../proofs/58-diameter-at-most-three.md)。

[RadiusFour.lean](RadiusFour.lean) 核验第四层前驱覆盖判据，包括非空难点集独立的情形。见 [§59](../proofs/59-radius-four-parent-cover.md)。

[§60](../proofs/60-radius-four-clique-holes.md) 的 Lean 定理覆盖非空的第四层难点集成单团的情形，不限制第一层或团大小。

[§61](../proofs/61-radius-four-two-parent-covers.md) 给出双前驱覆盖判据和单点交换约化，源码见 [RadiusFourReduction.lean](RadiusFourReduction.lean)。

[§62](../proofs/62-radius-four-bulk-exchange.md) 的批量交换与严格前驱盈余约化也在 [RadiusFourReduction.lean](RadiusFourReduction.lean)。

[§63](../proofs/63-radius-four-no-hard-holes.md) 及 [RadiusFourSoft.lean](RadiusFourSoft.lean) 覆盖第四层没有硬难点时的三个充分条件。

[§64](../proofs/64-radius-four-parent-forest.md) 与 [RadiusFourForest.lean](RadiusFourForest.lean) 给出混合前驱森林与严格修补判据。

[§65](../proofs/65-radius-four-parent-blocks.md) 与 [RadiusFourCycle.lean](RadiusFourCycle.lean) 核验前驱分块与每块单点例外的判据。

[§66](../proofs/66-radius-four-parent-hall.md) 与 [RadiusFourHall.lean](RadiusFourHall.lean) 从 Hall 条件构造匹配与前驱森林。

[§67](../proofs/67-radius-four-reserved-parents.md) 与 [RadiusFourReserved.lean](RadiusFourReserved.lean) 核验预留前驱与 Hall 缺额分解。

[§68](../proofs/68-radius-four-cluster-holes.md) 用 [RadiusFourNormalize.lean](RadiusFourNormalize.lean) 及 [RadiusFourCliqueParts.lean](RadiusFourCliqueParts.lean) 核验硬难点成多个不相连团的完整特例。

[§69](../proofs/69-radius-four-bipartite-holes.md) 与 [RadiusFourBipartiteHoles.lean](RadiusFourBipartiteHoles.lean) 核验二分难点图且无锚难点独立的特例。

[§95](../proofs/95-twice-subdivision-bipartite.md) 与 [TwiceSubdivisionBipartite.lean](TwiceSubdivisionBipartite.lean) 核验整个原图为二分图时的距离奇偶和完整见证传递。

[§96](../proofs/96-twice-subdivision-gates.md) 与 [TwiceSubdivisionGates.lean](TwiceSubdivisionGates.lean) 核验给定门点距离等式时的环境图奇偶传递。

[§97](../proofs/97-separated-gate-distances.md) 与 [GateMetric.lean](GateMetric.lean) 核验跨区距离分解及弱图映射的距离不增性。

[§98](../proofs/98-gated-bipartite-subdivision.md) 与 [GateSplitFiber.lean](GateSplitFiber.lean) 核验带单入口附件的二分核心在细分后完整传递 #180 见证。

[§99](../proofs/99-core-separation-test.md) 与 [CoreSeparation.lean](CoreSeparation.lean) 核验删核心内部边后不同核心顶点分离，等价于入口条件，并给出直接的细分传递。

[§100](../proofs/100-single-outside-attachments.md) 与 [OutsideCore.lean](OutsideCore.lean) 核验核心外分量单入口判据与细分传递。

[§101](../proofs/101-radius-four-reserve-exchange.md) 与 [RadiusFourReserveExchange.lean](RadiusFourReserveExchange.lean) 核验独立储备交换和外部修复的充分条件。

[§102](../proofs/102-radius-four-single-boundary.md) 与 [RadiusFourLexExchange.lean](RadiusFourLexExchange.lean) 核验最大缺额并列时的严格交换和单顶点边界的充分条件。

[§103](../proofs/103-radius-four-bounded-boundary.md) 与 [RadiusFourBoundedExchange.lean](RadiusFourBoundedExchange.lean) 核验有界边界的小子集判据及双顶点特例。

[§104](../proofs/104-radius-four-promoted-pair-parents.md) 与 [RadiusFourPromotedParents.lean](RadiusFourPromotedParents.lean) 核验将失败配对的唯一父点纳入储备的充分条件。

[§105](../proofs/105-radius-four-relative-replacement.md) 与 [RadiusFourRelativeReplacement.lean](../lean/RadiusFourRelativeReplacement.lean) 核验只补剩余覆盖的父点替换判据。

[§106](../proofs/106-radius-four-minimal-matching-obstructions.md) 与 [RadiusFourHitDeficiencies.lean](RadiusFourHitDeficiencies.lean) 核验极小匹配缺口恰为一，以及命中各极小障碍的判据。

[§107](../proofs/107-radius-four-matched-owner-exchange.md) 与 [RadiusFourMatchedOwnerExchange.lean](RadiusFourMatchedOwnerExchange.lean) 核验部分匹配中的父点与已匹配修复点互换。

[§108](../proofs/108-radius-four-shared-parent-sponsors.md) 与 [RadiusFourParentSponsors.lean](RadiusFourParentSponsors.lean) 核验按共用父点分组的修复判据。

[§109](../proofs/109-radius-four-anchored-sponsor-pool.md) 与 [RadiusFourSponsorPool.lean](RadiusFourSponsorPool.lean) 核验有锚难点可替换的半径四判据。

[§110](../proofs/110-radius-four-guarded-normalization.md) 与 [RadiusFourGuardedNormalization.lean](RadiusFourGuardedNormalization.lean) 核验标记难点在归一化交换中不会获得新锚。

[§111](../proofs/111-radius-four-private-parent-guard.md) 与 [RadiusFourPrivateParentGuard.lean](RadiusFourPrivateParentGuard.lean) 核验独占父点的局部保护判据。

[§112](../proofs/112-corridor-parity-arithmetic.md) 与 [CorridorParityArithmetic.lean](CorridorParityArithmetic.lean) 核验双入口长路径的奇偶算术。

[§113](../proofs/113-corridor-shell-gluing.md) 与 [CorridorShellGluing.lean](CorridorShellGluing.lean) 核验双入口路径归约的条件计数步骤。
[§114](../proofs/114-corridor-core-metric.md) 与 [CorridorMetric.lean](CorridorMetric.lean) 核验具体路径扩展及旧顶点距离保持。
[§115](../proofs/115-corridor-terminal-walks.md) 与 [CorridorTerminalWalks.lean](CorridorTerminalWalks.lean) 核验两个端点的行走构造及核心到路径内部的精确距离。
[§116](../proofs/116-corridor-interior-metric.md) 与 [CorridorInteriorMetric.lean](CorridorInteriorMetric.lean) 核验路径内部两点间的精确距离。
[§117](../proofs/117-corridor-offset-counting.md) 与 [CorridorOffsetCounting.lean](CorridorOffsetCounting.lean) 核验路径内部偏移区间的偶距增长。
[§118](../proofs/118-corridor-interior-shell.md) 与 [CorridorInteriorShell.lean](CorridorInteriorShell.lean) 核验旧内部根平移后的完整偶距集合增长。
[§119](../proofs/119-corridor-core-shell.md) 与 [CorridorCoreShell.lean](CorridorCoreShell.lean) 核验旧核心根的偶距增长。
[§120](../proofs/120-corridor-left-ends.md) 与 [CorridorLeftEnds.lean](CorridorLeftEnds.lean) 核验左端两个额外新根的实际偶距计数。
[§121](../proofs/121-corridor-maximum-even-shell.md) 与 [CorridorMaxShell.lean](CorridorMaxShell.lean) 核验反射、逐根匹配及最大偶距数增长等式。
[§122](../proofs/122-corridor-subdivision-isomorphism.md) 与 [CorridorSplitIso.lean](CorridorSplitIso.lean) 核验路径延长和首边二次细分的具体图同构。
[§123](../proofs/123-corridor-set-transport.md) 与 [CorridorSetTransport.lean](CorridorSetTransport.lean) 核验独立集和诱导二分顶点集在两次路径延长中的传递。
[§124](../proofs/124-long-corridor-shortening.md) 与 [CorridorShortening.lean](CorridorShortening.lean) 核验生成树叶数及完整长路径缩短传递。
[§125](../proofs/125-corridor-four-seeds.md) 与 [CorridorFourSeeds.lean](CorridorFourSeeds.lean) 核验模 4 起始长度和反例缩小。
[§126](../proofs/126-two-corridor-exchange.md) 与 [TwoCorridors.lean](TwoCorridors.lean) 核验两路径交换同构及核心距离保持。
[§127](../proofs/127-two-corridor-sixteen-seeds.md) 与 [TwoCorridorSeeds.lean](TwoCorridorSeeds.lean) 核验全证据的同构搬运及双路径有限起始组合。
[§128](../proofs/128-radius-four-local-parent-guard.md) 与 [RadiusFourLocalParentGuard.lean](RadiusFourLocalParentGuard.lean) 核验只需在可能参与交换的局部集合内检查缺额和父点。

[§129](../proofs/129-radius-four-exact-local-deficiency.md) 与 [RadiusFourLocalDeficiency.lean](RadiusFourLocalDeficiency.lean) 把保护条件等价地化为逐边的局部缺额预算。

[§130](../proofs/130-radius-four-unanchored-guard.md) 与 [RadiusFourUnanchoredGuard.lean](RadiusFourUnanchoredGuard.lean) 核验无锚交换限制，以及最大独立集的父点数下界。

[§131](../proofs/131-radius-four-smallest-tight-support.md) 与 [RadiusFourTightSupport.lean](RadiusFourTightSupport.lean) 核验固定交换内的最小持平支撑。

[§132](../proofs/132-radius-four-tight-reachability.md) 与 [RadiusFourTightReachability.lean](RadiusFourTightReachability.lean) 核验持平支撑的匹配可达性刻画。

[§133](../proofs/133-radius-four-movable-parent-vacancy.md) 与 [RadiusFourTightVacancy.lean](RadiusFourTightVacancy.lean) 核验父点空位的充要条件。

[§134](../proofs/134-radius-four-common-pivot-connector.md) 与 [RadiusFourCommonConnector.lean](RadiusFourCommonConnector.lean) 核验多个支点共用连接点的预算。

[§94](../proofs/94-twice-subdivision-leaves.md) 与 [TwiceSubdivisionLeaves.lean](TwiceSubdivisionLeaves.lean) 核验生成树叶子的传递和只依赖偶距条件的组合定理。

[§93](../proofs/93-twice-subdivision-domination.md) 与 [TwiceSubdivisionDomination.lean](TwiceSubdivisionDomination.lean) 核验连通支配见证和叶子下界的传递。

[§92](../proofs/92-twice-subdivision-transfer.md) 与 [TwiceSubdivisionTransfer.lean](TwiceSubdivisionTransfer.lean) 核验二分子图见证的扩张及条件传递定理。

[§91](../proofs/91-twice-subdivision.md) 与 [TwiceSubdivision.lean](TwiceSubdivision.lean) 核验边的二次细分的独立数和条件性偶距计数。

[§90](../proofs/90-radius-four-one-reserve.md) 与 [RadiusFourOneReserve.lean](RadiusFourOneReserve.lean) 核验单保留集的修补预算及私有见证匹配引理。

[§89](../proofs/89-radius-four-parent-cross-edges.md) 与 [RadiusFourCrossEdges.lean](RadiusFourCrossEdges.lean) 核验四点交叉边判据。

[§88](../proofs/88-radius-four-unsupported-star.md) 与 [RadiusFourLeakage.lean](RadiusFourLeakage.lean) 核验以 Hall 亏量支付额外枢纽的判据及单中心推论。

[§87](../proofs/87-radius-four-shared-parent-edges.md) 与 [RadiusFourSharedEdges.lean](RadiusFourSharedEdges.lean) 核验所有难点边共享父点时的最大亏量判据。

[§86](../proofs/86-radius-four-independent-parent-hall.md) 与 [RadiusFourIndependentHall.lean](RadiusFourIndependentHall.lean) 核验独立难点集的 Hall 判据及父点邻域为团的推论。

[§85](../proofs/85-radius-four-parent-pivot-cover.md) 与 [RadiusFourParentPivotCover.lean](RadiusFourParentPivotCover.lean) 核验父点与枢纽共同覆盖。

[§84](../proofs/84-radius-four-pivot-bridge.md) 与 [RadiusFourPivotBridge.lean](RadiusFourPivotBridge.lean) 核验单中间点桥接判据。

[§83](../proofs/83-radius-four-linked-pivot.md) 与 [RadiusFourLinkedPivot.lean](RadiusFourLinkedPivot.lean) 核验枢纽经相邻枢纽或锚点接入的判据。

[§82](../proofs/82-radius-four-parent-surplus.md) 与 [RadiusFourParentSurplus.lean](RadiusFourParentSurplus.lean) 核验未保留父点抵扣及两个直接推论。

[§81](../proofs/81-radius-four-short-domination.md) 与 [RadiusFourShortDomination.lean](RadiusFourShortDomination.lean) 核验短支配集判据与正 Hall 亏量。

[§80](../proofs/80-radius-four-empty-hard-holes.md) 与 [RadiusFourNoHardHoles.lean](RadiusFourNoHardHoles.lean) 核验所有第四层硬难点为空的情形；[RadiusFourClosedCluster.lean](RadiusFourClosedCluster.lean) 是换色和支配预算的辅助证明。

[§79](../proofs/79-radius-four-mixed-hole-cover.md) 与 [RadiusFourMixedCover.lean](RadiusFourMixedCover.lean) 核验混合覆盖判据及规范化后全无锚点的推论。

[§78](../proofs/78-radius-four-hole-independence-two.md) 与 [RadiusFourSmallIndependence.lean](RadiusFourSmallIndependence.lean) 核验难点图独立数至多二的固定根情形。

[§77](../proofs/77-radius-four-hereditary-tight-clique-cover.md) 使用 [RadiusFourTerminalSelection.lean](RadiusFourTerminalSelection.lean) 构造森林，正式移除无锚点邻接限制，并包含任意二分与弦图难点子例。

[§76](../proofs/76-radius-four-mixed-root-forests.md) 与 [RadiusFourMixedRoots.lean](RadiusFourMixedRoots.lean) 核验内部／外部锚点及预留前驱可混用的森林判据。

[§75](../proofs/75-radius-four-connected-parent-blocks.md) 放宽 §65 前驱分块：允许在第四层枢轴集内沿路径附着，并核验奇环闭合点无需额外前驱的条件。

[§74](../proofs/74-radius-four-low-profit.md) 核验低层独立集替换代表的净收益判据与同分量推论。

[§73](../proofs/73-radius-four-low-switch.md) 在同一模块核验第二层换色判据及第一层全在独立集中的推论。

[§72](../proofs/72-radius-four-shared-free-predecessor.md) 在同一模块核验了两个自由第三层分量共享前驱的情形。

[§71](../proofs/71-radius-four-free-cover.md) 与 [RadiusFourFreeCover.lean](RadiusFourFreeCover.lean) 核验第三层自由点覆盖上层时的三个充分条件。

[§70](../proofs/70-radius-four-simplicial-holes.md) 与 [RadiusFourSimplicial.lean](RadiusFourSimplicial.lean) 核验可逐次消去单纯点且无锚点均为单纯点的难点图。

## 复现

需安装 [Elan](https://github.com/leanprover/elan)。在仓库根目录：

```sh
cd lean
lake update
lake exe cache get
lake env lean -DwarningAsError=true PinnedFour.lean
lake env lean -DwarningAsError=true DominatingPath.lean
lake build PinnedFour DominatingPath
lake env lean -DwarningAsError=true JoinCertificates.lean
lake build JoinCertificates
lake env lean -DwarningAsError=true Section50.lean
lake build Section50
lake env lean -DwarningAsError=true LeafBridge.lean
lake build LeafBridge
lake env lean -DwarningAsError=true BoundedRadius.lean
lake env lean -DwarningAsError=true RadiusThree.lean
lake build RadiusThree
lake env lean -DwarningAsError=true RadiusThreeTight.lean
lake build RadiusThreeTight
lake env lean -DwarningAsError=true RadiusThreeFinal.lean
lake build RadiusThreeFinal
lake env lean -DwarningAsError=true RadiusFour.lean
lake build RadiusFour
lake env lean -DwarningAsError=true RadiusFourReduction.lean
lake build RadiusFourReduction
lake build RadiusFourSoft
lake env lean -DwarningAsError=true RadiusFourSoft.lean
lake build RadiusFourForest
lake env lean -DwarningAsError=true RadiusFourForest.lean
lake build RadiusFourCycle
lake env lean -DwarningAsError=true RadiusFourCycle.lean
lake build RadiusFourHall
lake env lean -DwarningAsError=true RadiusFourHall.lean
lake build RadiusFourReserved
lake env lean -DwarningAsError=true RadiusFourReserved.lean
lake build RadiusFourCliqueParts
lake env lean -DwarningAsError=true RadiusFourCliqueParts.lean
lake build RadiusFourBipartiteHoles
lake env lean -DwarningAsError=true RadiusFourBipartiteHoles.lean
lake build RadiusFourSimplicial RadiusFourFreeCover
lake env lean -DwarningAsError=true RadiusFourSimplicial.lean
lake env lean -DwarningAsError=true RadiusFourFreeCover.lean
```

`lean-toolchain` 和 `lakefile.toml` 分别固定 Lean 版本与 Mathlib 提交。项目的原创 Lean 代码采用 [MIT](../LICENSE-MIT)，证明文档沿用 [CC BY 4.0](../LICENSE-CC-BY-4.0.md)。
