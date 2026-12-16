# WOWII 第 180 题

> **一般猜想已被反驳（2026-12-16 更新）。** Jasper Luo 的 81 点、115 边反例满足 $L_s+b\le 112<113\le 1+\alpha+M$。见[原始提交](https://github.com/google-deepmind/formal-conjectures/issues/10504)和[独立复核记录](proofs/135-external-counterexample-verification.md)。下列子类证明仍有效。
>
> **Lean 已完整验证：** 所有直径至多 3 的有限简单连通图（至少两个顶点，不限制顶点数）。[§58 证明](proofs/58-diameter-at-most-three.md) · [Lean 源码](lean/RadiusThreeFinal.lean)。
>
> **直径 4 尚未全证。** 已验证特定子类，例如[无硬难点 §80](proofs/80-radius-four-empty-hard-holes.md)和[可在归一化前检查的条件 §110](proofs/110-radius-four-guarded-normalization.md)；这个问题不由已知直径 8 的反例决定。
>
> **较早的子类证明：** 所有连通仙人掌图（两个不同的环至多共享一个顶点），以及删去至多三个顶点即可变成二分图的连通图（[完整子类证明](proofs/48-three-vertices-to-bipartite.md)）。连通块图、度数至少 3 的顶点两两不相邻的图亦已证明。所有连通无爪图也已证明，更一般地覆盖 $P\le\tau+1$（$P$ 为最大距离奇偶类大小，$\tau=n-\alpha$）。
>
> **审查状态（2026-12-07）：** 另一名 AI 审查者逐步复核了仙人掌图证明与删一点可二分的证明，未发现数学漏洞。[阅览审查记录](proofs/REVIEW-2026-12-07.md)。这不是 Lean 形式化验证或外部同行评审。 
>
> **多邻域删点证明（2026-12-08，北京时间）：** [第 23 节](proofs/23-multi-neighborhood-deletion.md)中的删点不等式和十点例子另经独立 AI 复核；没有外部同行评审或 Lean 核验。

设 G 为至少有两个顶点的有限简单连通图。记 L 为生成树的最大叶数，b 为最大诱导二分子图的阶，α 为独立数，M 为离某个顶点偶数距离的顶点数的最大值（计入该顶点）。[原题目录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 180 题猜想 **L + b ≥ 1 + α + M**。

## 2026-12-15：连通二分图的二次细分传递已完整核验

[证明与适用范围](proofs/95-twice-subdivision-bipartite.md) · [Lean](lean/TwiceSubdivisionBipartite.lean)。若原连通二分图满足 #180，任意边二次细分后的图也满足；此结论不要求单独假设距离奇偶。

[§96 条件距离接口](proofs/96-twice-subdivision-gates.md) · [Lean](lean/TwiceSubdivisionGates.lean)：在门点距离等式下，二分核心的细分奇偶传递到非二分环境；尚未形式化任意二分块自动给出这些等式。

[§97 唯一入口与距离分解](proofs/97-separated-gate-distances.md) · [Lean](lean/GateMetric.lean)：由跨区边只能连接两区入口推出跨区距离等式，不再预设该等式。

[§98 二分核心的细分传递](proofs/98-gated-bipartite-subdivision.md) · [Lean](lean/GateSplitFiber.lean)：非二分附件可经单一入口附接，且不再额外预设任何距离公式。

[§99 删除核心内部边的分离判据](proofs/99-core-separation-test.md) · [Lean](lean/CoreSeparation.lean)：直接从剩余图的连通分量确定入口，无需手工提供入口。

[§100 核心外分量单入口](proofs/100-single-outside-attachments.md) · [Lean](lean/OutsideCore.lean)：只需检查核心顶点以外各分量的核心邻居，即可应用细分传递。

[§101 四层难点的储备交换](proofs/101-radius-four-reserve-exchange.md) · [Lean](lean/RadiusFourReserveExchange.lean)：按损失父点计数，可改用储备之外的修复点。

[§102 四层难点的单顶点修复边界](proofs/102-radius-four-single-boundary.md) · [Lean](lean/RadiusFourLexExchange.lean)：优先选较大的最大缺额储备，可由单顶点边界直接推出匹配。

[§103 有界修复边界](proofs/103-radius-four-bounded-boundary.md) · [Lean](lean/RadiusFourBoundedExchange.lean)：在父点损失条件下，只需要对小子集做直接匹配检验。

[§104 共用父点转入储备](proofs/104-radius-four-promoted-pair-parents.md) · [Lean](lean/RadiusFourPromotedParents.lean)：处理双顶点边界中匹配失败但能用储备恢复覆盖的情形。

[§105 按剩余覆盖替换修复点](proofs/105-radius-four-relative-replacement.md) · [Lean](lean/RadiusFourRelativeReplacement.lean)：替代父点只需接手旧储备和保留修复点尚未覆盖的部分。

[§106 有界边界的极小匹配障碍](proofs/106-radius-four-minimal-matching-obstructions.md) · [Lean](lean/RadiusFourHitDeficiencies.lean)：扩大储备时，只需命中每个小型极小失败集的一个父点。

[§107 保留未匹配修复点](proofs/107-radius-four-matched-owner-exchange.md) · [Lean](lean/RadiusFourMatchedOwnerExchange.lean)：可以省掉能由父点接手覆盖的已匹配点，从而留下原本未匹配的修复点。

[§108 按共用父点分组修复](proofs/108-radius-four-shared-parent-sponsors.md) · [Lean](lean/RadiusFourParentSponsors.lean)：每个冲突组只需省掉一个可替换点，不必提前构造全局匹配。

[§109 储备覆盖有锚难点](proofs/109-radius-four-anchored-sponsor-pool.md) · [Lean](lean/RadiusFourSponsorPool.lean)：有锚部分可由父点承担时，无锚部分由归一化自动匹配。

[§110 归一化保护不可替换点](proofs/110-radius-four-guarded-normalization.md) · [Lean](lean/RadiusFourGuardedNormalization.lean)：可在归一化前检查交换判据，而不必事先知道哪些锚会出现。

[§111 独占父点排除危险交换](proofs/111-radius-four-private-parent-guard.md) · [Lean](lean/RadiusFourPrivateParentGuard.lean)：有足量独占父点的难点不会进入不扩张的交换集。

[§112 双入口长路径的奇偶算术](proofs/112-corridor-parity-arithmetic.md) · [Lean](lean/CorridorParityArithmetic.lean)：已核验四步加长中的算术；实际图距离与完整归约尚未形式化。

[§113 合并偶距计数](proofs/113-corridor-shell-gluing.md) · [Lean](lean/CorridorShellGluing.lean)：已核验重复顶点扣除和最大偶距数的条件传递。
[§114 原核心距离保持](proofs/114-corridor-core-metric.md) · [Lean](lean/CorridorMetric.lean)：双入口路径不短于原端点距离时，旧顶点之间的距离不变。
[§115 核心到路径内部的距离](proofs/115-corridor-terminal-walks.md) · [Lean](lean/CorridorTerminalWalks.lean)：距离等于经两端进入的两条路线长度的最小值。
[§116 路径内部两点的距离](proofs/116-corridor-interior-metric.md) · [Lean](lean/CorridorInteriorMetric.lean)：精确计算直接走与经核心绕行两种路线的最小值。
[§117 内部偏移的偶距计数](proofs/117-corridor-offset-counting.md) · [Lean](lean/CorridorOffsetCounting.lean)：两侧各延长两个位置时，数值区间恰好多两项偶距。
[§118 内部根的实际偶距集合](proofs/118-corridor-interior-shell.md) · [Lean](lean/CorridorInteriorShell.lean)：长路径增加四步、旧内部根平移两格，整个偶距集合恰好多两个顶点。
[§119 核心根的实际偶距集合](proofs/119-corridor-core-shell.md) · [Lean](lean/CorridorCoreShell.lean)：足够长的路径增加四步时，每个旧核心根的偶距集合恰好多两个顶点。
[§120 左端两个新根的偶距集合](proofs/120-corridor-left-ends.md) · [Lean](lean/CorridorLeftEnds.lean)：最左两个未匹配新根分别与旧首内部根和旧左端点比较，偶距数恰多二。
[§121 最大偶距数恰增二](proofs/121-corridor-maximum-even-shell.md) · [Lean](lean/CorridorMaxShell.lean)：足够长的双入口路径延长四步时，已核验取遍所有根的最大值。
[§122 细分与路径延长同构](proofs/122-corridor-subdivision-isomorphism.md) · [Lean](lean/CorridorSplitIso.lean)：核验首边插入两点就是把路径延长两步。
[§123 路径延长的顶点集传递](proofs/123-corridor-set-transport.md) · [Lean](lean/CorridorSetTransport.lean)：加四步后，独立集回拉至多损失二，诱导二分顶点集可增四。
[§124 长路径缩短定理](proofs/124-long-corridor-shortening.md) · [Lean](lean/CorridorShortening.lean)：核验从短图到长图的完整逐根证据传递。
[§125 四个起始长度](proofs/125-corridor-four-seeds.md) · [Lean](lean/CorridorFourSeeds.lean)：固定核心和端点后，四个起始情形覆盖任意长的路径。
[§126 两条路径的交换](proofs/126-two-corridor-exchange.md) · [Lean](lean/TwoCorridors.lean)：核验同时添加两条长路径时的核心距离保持和顺序无关性。
[§127 两条长路径的十六组起始长度](proofs/127-two-corridor-sixteen-seeds.md) · [Lean](lean/TwoCorridorSeeds.lean)：两条路径长度均可无界，仅需相同核心上的十六组起始长度。
[§128 直径四的局部父点条件](proofs/128-radius-four-local-parent-guard.md) · [Lean](lean/RadiusFourLocalParentGuard.lean)：允许父点在不可能参与交换的困难点之间共享。

[§129 局部缺额的精确条件](proofs/129-radius-four-exact-local-deficiency.md) · [Lean](lean/RadiusFourLocalDeficiency.lean)：按共享父点去重后，刻画恰好哪些交换使保护条件失效。

[§130 仅检查初始无锚的困难点](proofs/130-radius-four-unanchored-guard.md) · [Lean](lean/RadiusFourUnanchoredGuard.lean)：取最大独立集时，交换障碍只能发生在父点数恰好持平的集合上。

[§131 把交换障碍缩到最小支撑](proofs/131-radius-four-smallest-tight-support.md) · [Lean](lean/RadiusFourTightSupport.lean)：给定一次持平交换，可缩到仍能触发同一问题的唯一最小子集。

[§132 用搜索找最小交换障碍](proofs/132-radius-four-tight-reachability.md) · [Lean](lean/RadiusFourTightReachability.lean)：已知持平交换，匹配其父点后，沿依赖边即可找到最小支撑。

[§133 最小交换障碍中的匹配空位](proofs/133-radius-four-movable-parent-vacancy.md) · [Lean](lean/RadiusFourTightVacancy.lean)：保留一个固定父点不用，可把未配对的困难点移到最小支撑的任意位置。

[§134 一个连接点替代多个父点](proofs/134-radius-four-common-pivot-connector.md) · [Lean](lean/RadiusFourCommonConnector.lean)：允许多个第四层支点共用同一个连接点，降低构造预算。

## 2026-12-15：二次细分后，任意生成树的叶子数下界不降低

[证明与适用范围](proofs/94-twice-subdivision-leaves.md) · [Lean](lean/TwiceSubdivisionLeaves.lean)。生成树见证传递已通过核验；组合后的 #180 传递定理现在只待验证距离奇偶条件。

## 2026-12-15：二次细分后，连通支配集给出的叶子下界不变

[证明与适用范围](proofs/93-twice-subdivision-domination.md) · [Lean](lean/TwiceSubdivisionDomination.lean)。任意旧连通支配集可以增加两个顶点得到新见证，因此对应的新生成树叶子下界不降低。

## 2026-12-14：二次细分时，二分子图见证可增加两个顶点

[证明与适用范围](proofs/92-twice-subdivision-transfer.md) · [Lean](lean/TwiceSubdivisionTransfer.lean)。独立数与二分子图两项已完成核验；总体传递定理仍以距离奇偶和生成树叶子不减少为条件。

## 2026-12-14：任意直径方向，边的二次细分基础引理

[证明与适用范围](proofs/91-twice-subdivision.md) · [Lean](lean/TwiceSubdivision.lean)。二次细分一条边后独立数恰增一；若指定的距离奇偶关系保持，最大偶距顶点数也恰增一。二分块归约的所有前提尚未在 Lean 中完成。

## 2026-12-14：只需修补一个选定的最大亏量保留集

[证明与适用范围](proofs/90-radius-four-one-reserve.md) · [Lean](lean/RadiusFourOneReserve.lean)。可用任意足够大的独立见证覆盖修补成本；最小修补集的大小由跨边界诱导匹配数给出上界。

## 2026-12-14：无共同父点的难点边不必有共同端点

[证明与适用范围](proofs/89-radius-four-parent-cross-edges.md) · [Lean](lean/RadiusFourCrossEdges.lean)。满足四点交叉边条件时，一个额外枢纽就足以补上保留父点未覆盖的边界；允许没有共同端点的难点边。

## 2026-12-14：无共同父点的难点边允许集中在一个顶点

[证明与适用范围](proofs/88-radius-four-unsupported-star.md) · [Lean](lean/RadiusFourLeakage.lean)。保留最大亏量独立集的父点之后，只要再选一个枢纽即可处理集中在单个顶点的未覆盖边。

## 2026-12-14：相邻难点共用父点时，允许独立集的 Hall 条件失败

[证明与适用范围](proofs/87-radius-four-shared-parent-edges.md) · [Lean](lean/RadiusFourSharedEdges.lean)。若每条难点边的两端都有共同的第三层父点，可先保留最大亏量独立集的父点，再匹配剩余枢纽。

## 2026-12-14：第四层独立难点集的 Hall 判据

[证明与适用范围](proofs/86-radius-four-independent-parent-hall.md) · [Lean](lean/RadiusFourIndependentHall.lean)。如果每个独立难点集拥有不少于自身大小的第三层父点，则半径四的有钉结论成立；难点的父点关系在规范化后保持不变。

## 2026-12-14：父点与枢纽可以共同覆盖第四层难点

[证明与适用范围](proofs/85-radius-four-parent-pivot-cover.md) · [Lean](lean/RadiusFourParentPivotCover.lean)。保留父点能直接覆盖部分难点时，可以减少必需的支配枢纽，并继续抵扣未保留的父点。

## 2026-12-14：第四层支配枢纽可以经一个中间顶点接入

[证明与适用范围](proofs/84-radius-four-pivot-bridge.md) · [Lean](lean/RadiusFourPivotBridge.lean)。新增一顶点即可把两个枢纽接起来，或接入另一枢纽的父点时，可抵扣一单位支配预算。

## 2026-12-14：第四层枢纽可以借相邻枢纽或锚点接入

[证明与适用范围](proofs/83-radius-four-linked-pivot.md) · [Lean](lean/RadiusFourLinkedPivot.lean)。若两个支配枢纽相邻，或某个枢纽有第四层锚点，独立见证比两倍枢纽数少一即可，不必预先规范化。

## 2026-12-14：第四层枢纽的未保留父点可抵扣支配预算

[证明与适用范围](proofs/82-radius-four-parent-surplus.md) · [Lean](lean/RadiusFourParentSurplus.lean)。不必预先规范化独立集；当两个支配枢纽共用父点，或某个枢纽有第二个父点时，所需独立见证比两倍枢纽数少一即可。

## 2026-12-14：第四层难点图的支配数与独立数判据通过 Lean 核验

[证明与适用范围](proofs/81-radius-four-short-domination.md) · [Lean](lean/RadiusFourShortDomination.lean)。在难点图上，独立数至少为支配数两倍即可应用；规范化后可再少一单位。条件不是针对整张图的支配数。

## 2026-12-14：第四层没有硬难点的整个分支已通过 Lean 核验

[证明与适用范围](proofs/80-radius-four-empty-hard-holes.md) · [Lean 主定理](lean/RadiusFourNoHardHoles.lean)。固定根离心率不超过四，且第四层硬难点集合为空，即可得保持原独立集偶距顶点的结论，无需再附加第一层结构等条件。

## 2026-12-14：混合覆盖判据及规范化后全无锚点情形通过 Lean 核验

[证明与适用范围](proofs/79-radius-four-mixed-hole-cover.md) · [Lean](lean/RadiusFourMixedCover.lean)。覆盖可同时使用预留前驱与第四层枢轴；对已经规范化且全无锚点的难点图，不再要求其有特定形状。

## 2026-12-14：第四层难点独立数至多 2，通过 Lean 核验

[证明与适用范围](proofs/78-radius-four-hole-independence-two.md) · [Lean](lean/RadiusFourSmallIndependence.lean)。条件只针对难点图，覆盖五环等并非弦图或二分图的情形。

## 2026-12-14：第四层难点为任意二分图或弦图，均通过 Lean 核验

[证明与适用范围](proofs/77-radius-four-hereditary-tight-clique-cover.md) · [Lean 主定理](lean/RadiusFourCliqueParts.lean)。不再限制无锚点之间的边，也允许任意共用前驱。更一般地，难点图每个诱导子图只要有团数等于独立数的团划分，即可应用。条件仅针对第四层难点，不是完整直径四定理。

## 2026-12-14：混合锚点前驱森林判据通过 Lean 核验

[Lean 源码](lean/RadiusFourMixedRoots.lean) · [证明范围](proofs/76-radius-four-mixed-root-forests.md)。允许根枢轴经正深度枢轴接入，不额外增加顶点；也允许预留前驱。定理以给定的森林证书为前提。

## 2026-12-14：用第四层内部边连接奇环闭合点，通过 Lean 核验

[Lean 源码](lean/RadiusFourCycle.lean) · [证明范围](proofs/75-radius-four-connected-parent-blocks.md)。枢轴可沿第四层路径接到保留的前驱；奇环闭合点若邻接另一已覆盖枢轴，无需额外保留前驱。

## 2026-12-14：用低层独立集替换第三层代表，判据与推论通过 Lean 核验

[Lean 源码](lean/RadiusFourFreeCover.lean) · [证明范围](proofs/74-radius-four-low-profit.md)。只在二分见证中移除与低层独立集冲突的代表，支配集不变；特别覆盖只接触同一个自由第三层分量的两个不相邻第二层顶点。

## 2026-12-14：给根和第二层顶点换色，两个充分条件通过 Lean 核验

[Lean 源码](lean/RadiusFourFreeCover.lean) · [证明范围](proofs/73-radius-four-low-switch.md)。当第三层没有独立集顶点时，可在指定邻接条件下同时加入根与第二层顶点；特别包括第一层全在独立集内且第二层非空的情况。

## 2026-12-14：一个第二层顶点连接两个自由第三层分量，新增特例通过 Lean 核验

[Lean 源码](lean/RadiusFourFreeCover.lean) · [证明范围](proofs/72-radius-four-shared-free-predecessor.md)。在 §71 的覆盖条件下，共用一个前驱可节省一单位支配预算。

## 2026-12-14：只用第三层非独立集顶点覆盖上层时，三个新充分条件通过 Lean 核验

[Lean 源码](lean/RadiusFourFreeCover.lean) · [证明范围](proofs/71-radius-four-free-cover.md)。第四层及第三层的独立集顶点均邻接第三层非独立集顶点；在第三层有独立集顶点、根的邻域连通或存在指定低层扩展之一时，得到固定根的完整结论。

## 2026-12-14：第四层硬难点成弦图、无锚点均为单纯点，完整特例通过 Lean 核验

[Lean 源码](lean/RadiusFourSimplicial.lean) · [证明范围](proofs/70-radius-four-simplicial-holes.md)。允许相邻的无锚点，任意共用第三层前驱。

## 2026-12-13：第四层硬难点成二分图、无锚点两两不相邻，完整特例通过 Lean 核验

[Lean 源码](lean/RadiusFourBipartiteHoles.lean) · [证明范围](proofs/69-radius-four-bipartite-holes.md)。用匹配构造紧团划分，不要求二分难点图的各分量是团；仍须满足无锚点之间独立。

## 2026-12-13：第四层硬难点分成互不相连的团，完整特例通过 Lean 核验

[Lean 源码](lean/RadiusFourCliqueParts.lean) · [证明范围](proofs/68-radius-four-cluster-holes.md)。团数、团大小、不同团共享第三层前驱均不受限制；不等同于一般直径四证明。

## 2026-12-13：预留第四层硬难点的前驱，通过 Lean 核验

[Lean 源码](lean/RadiusFourReserved.lean) · [判据与证明](proofs/67-radius-four-reserved-parents.md)。可以先保留一批前驱，再对剩余枢纽匹配；另给出最大 Hall 缺额的分解。一般直径四仍未解决。

## 2026-12-13：用 Hall 条件构造第四层前驱森林，通过 Lean 核验

[Lean 源码](lean/RadiusFourHall.lean) · [判据与证明](proofs/66-radius-four-parent-hall.md)。普通 Hall 条件与无锚枢纽的严格 Hall 条件保证所需匹配和森林；无需把二者另作假设。

## 2026-12-13：第四层前驱分块与单点例外通过 Lean 核验

[Lean 源码](lean/RadiusFourCycle.lean) · [判据与证明](proofs/65-radius-four-parent-blocks.md)。分块判据处理交替偶环及满足条件的奇环闭合；尚未覆盖任意前驱关系。

## 2026-12-13：第四层混合前驱森林判据通过 Lean 核验

[Lean 源码](lean/RadiusFourForest.lean) · [判据与证明](proofs/64-radius-four-parent-forest.md)。允许不同难点共用前驱；具体适用范围由所给匹配与森林数据决定。一般直径四仍未解决。

## 2026-12-13：第四层没有硬难点时，三个充分条件通过 Lean 核验

[Lean 源码](lean/RadiusFourSoft.lean) · [证明范围](proofs/63-radius-four-no-hard-holes.md)。当所有第四层顶点在第三层均有非硬前驱时，额外满足三个条件中的任意一个即可得到固定根结论。一般直径四仍未解决。

## 2026-12-13：第四层批量交换与严格前驱盈余通过 Lean 核验

[Lean 源码](lean/RadiusFourReduction.lean) · [约化范围](proofs/62-radius-four-bulk-exchange.md)。可一次交换多个独立难点，不引入新的第四层难点；它是约化，不是一般直径四证明。

## 2026-12-13：第四层双前驱覆盖与单点交换约化通过 Lean 核验

[Lean 源码](lean/RadiusFourReduction.lean) · [证明范围](proofs/61-radius-four-two-parent-covers.md)。适用于满足双前驱覆盖条件的任意形状难点集，不要求其成团。

## 2026-12-13：第四层难点成单团的情形通过 Lean 核验

[Lean 源码](lean/RadiusFour.lean) · [证明说明](proofs/60-radius-four-clique-holes.md)。根离心率至多四，且非空的第四层难点集两两相邻时，原不等式成立（根取最大偶距离类，独立集取最大）。不限团大小，也不要求已有第四层外部连接。

## 2026-12-13：第四层前驱覆盖判据通过 Lean 核验

[Lean 源码](lean/RadiusFour.lean) · [证明范围与复现](proofs/59-radius-four-parent-cover.md)。涵盖非空的第四层难点集独立的情形，并允许更一般的前驱覆盖；不等同于证明全部直径四图。

## 2026-12-13：所有直径至多三的连通图已通过 Lean 核验

[Lean 证明](lean/RadiusThreeFinal.lean) · [证明说明](proofs/58-diameter-at-most-three.md)。不限顶点数，也不要求根的邻域连通。更一般地，只要某个实现最大偶距离类的根离心率至多三，原不等式即成立。这个子类不受外部反例影响。

## 2026-12-13：直径三的支配预算与边界分支

[Lean 源码](lean/RadiusThreeTight.lean) · [证明说明](proofs/57-radius-three-budget-savings.md)。核验了二分扩张边界、二分见证足够大、同层覆盖和共用前驱四种条件。完整的直径三形式化见上。

## 2026-12-12：离心率三的部分情形已通过 Lean 核验

[Lean 证明](lean/RadiusThree.lean) · [证明说明](proofs/56-radius-three-local-conditions.md)。当取得最大偶距离类的根离心率至多三，并且根属于某个最大独立集或其邻域诱导连通子图时，原不等式成立。完整的直径三形式化见上。

## 2026-12-12：直径至多二已通过 Lean 核验

[Lean 证明](lean/BoundedRadius.lean) · [数学证明](proofs/55-bounded-eccentricity-two.md)。覆盖所有直径至多二的非平凡连通图，不限制顶点数；更一般地，只需有一个取得最大偶距离类的根的离心率至多二。一般情形尚未形式化。

## 2026-12-11：公开证明与 Lean 核验

- [§49 指定点、连通支配与割点拼接](proofs/49-anchored-block-reduction.md)
- [§50 独立数至多二](proofs/50-independence-at-most-two.md)；[§51 分裂图块](proofs/51-split-blocks.md)
- [§52 距离奇偶与两分量判据](proofs/52-parity-cut-certificates.md)；[§53 任意顶点替换](proofs/53-modular-substitution.md)；[§54 紧界下的指定根情形](proofs/54-tight-witness-root-cases.md)
- [Lean 源码与复现说明](lean/README.md)：**已验证 §50 中指定独立集的最大诱导二分见证恰有四点**。另有关于根的三点连通支配集与免费根的两收费点上界。其余收费分支及一般猜想尚未形式化。

## 已核查的进展

- [基本情形](proofs/01-basic-cases.md)：当某个实现 M 的顶点离心率至多 3，或 b = α + 1 时，猜想成立。
- [奇数距离层方法](proofs/02-odd-layers.md)：证明了一类不限直径的情形。
- [奇数层孤立点的删减](proofs/04-odd-layer-pruning.md)：覆盖所有碍事孤立点位于最外奇数层的情形，并给出更一般的充分条件。
- [所有连通块图](proofs/03-block-graphs.md)：沿块分解归纳，得到不限制大小或直径的完整子类证明。
- [单环图](proofs/05-unicyclic-graphs.md)：包括唯一奇环长度任意的情形；结合生成树叶子和顶点覆盖计数。
- [删除一个顶点可二分](proofs/06-one-vertex-to-bipartite.md)：推广单环图结果，适用于所有 $b\ge n-1$ 的图。
- [所有连通仙人掌图](proofs/07-cactus-graphs.md)：利用同层边对应的树路径两两不共边，覆盖有任意多个奇环的仙人掌图。
- [同层边集中在一个偶数距离层](proofs/08-single-even-layer.md)：允许该层有任意多个重叠的环，不要求对应树路径不共边。
- [两项缩图规则](proofs/09-twin-reductions.md)：加入相邻孪生点或复制已有叶子都保留结论，可排除一批最小反例候选。
- [不相邻孪生点的缩图规则](proofs/10-false-twin-reduction.md)：最小反例不能有度数至多 3 的一对不相邻孪生点，并给出一般阈值。
- [悬挂路径缩图](proofs/11-pendant-path-reduction.md)：最小反例的叶子向内不能接连遇到两个二度点；给出奇偶对称形式。
- [用森林处理重叠同层边](proofs/12-overlapping-horizontal-edges.md)：允许同层边跨多个距离层、对应的树路径共边；给出一个新的充分条件。
- [二分图替换桥](proofs/13-bipartite-bridge-replacement.md)：匹配条件下保持猜想；桥路径中两个相邻二度点可压缩，猜想余量不变。
- [二分块内的边替换](proofs/14-bipartite-block-replacement.md)：把桥的规则推广到二分块的非桥边；给出六点例子解释为何不能直接推广到任意边。
- [删除两个顶点可二分](proofs/15-two-vertices-to-bipartite.md)：证明全部 $b\ge n-2$ 的连通图；允许奇环任意重叠。
- [由二度路径连接的森林分量](proofs/16-degree-two-corridors.md)：给出不限制最少删点数的充分条件，允许同层边跨越指定森林分量。
- [原题与奇偶对称形式的等价](proofs/17-parity-equivalence.md)：若奇距离类出现违反，两份图加一个点可构造原题的偶距离反例。
- [改进独立数下界](proofs/18-independence-bound-equality.md)：刻画旧下界的等号必要条件，并由一度点个数和顶点连通度给出新的充分条件。
- [距离类大小至多为独立数加一](proofs/19-independence-plus-one.md)：利用旧独立数下界的等号结构，证明所有 $P\le\alpha+1$ 的图，不再对一度点加限制。
- [团状顶点覆盖与叶数下界取等](proofs/20-clique-cover-tight-leaf-bound.md)：不限制奇偶距离类大小，给出根据团分量与非割点数量判断的充分条件。
- [跨多个邻域的删点判据](proofs/23-multi-neighborhood-deletion.md)：删点不必共享邻居，给出了旧规则无法覆盖的十点例子。
- [只取空 $X_0$ 的局限](proofs/24-deletion-certificate-limits.md)：七点反例及任意大的例子表明，删点不能一律要求由保留的覆盖点支配；原猜想仍取等。
- [完整的顶点连通度下界](proofs/22-connectivity-full-unit.md)：证明 $L+b\ge2\alpha+\kappa$，覆盖所有 $P\le\alpha+\kappa-1$ 的图。
- [奇偶对称形式核验至 11 点](verification/geng-parity-through-11.md)：在先前偶距离核验的基础上，检查每个根的奇、偶距离类，仍未见反例。
- [一度点与无爪图](proofs/25-pendant-and-claw-free.md)：证明有一度点时 $L+b\ge n+2$，从而覆盖所有有一度点的连通无爪图。
- [两种颜色类不平衡的极大连通二分子图](proofs/26-unbalanced-bipartite-component.md)：改进 $L+b$ 下界，覆盖 $P\le\tau+1$ 的部分删三点情形。
- [全部连通无爪图及 $P\le\tau+1$](proofs/27-claw-free.md)：距离类达到边界时，其根在所有最大独立集中的归属固定；由此证明整个边界，不限最少删点数。
- [有界最大叶数的有限判定](proofs/28-bounded-leaf-decision.md)：将固定叶数上限下的无限图类化为有限个骨架上的整数线性判定；尚未完成实际求解。
- [分支点互不相邻的图](proofs/29-separated-branch-vertices.md)：证明这一整类，以及更一般的短二度链判据；适用于任意大的最少二分删点数。
- [允许直接边形成偶环的短链判据](proofs/30-direct-edge-cycles.md)：用圈秩改进距离类上界，覆盖部分含直接边环的图，不限最少二分删点数。
- [非桥长链的四步缩图](proofs/31-long-chain-period-four.md)：链足够长时可跨奇环每次缩短四条边，原猜想及奇偶对称式的余量完全不变。
- [同时缩短长链的显式反例上界](proofs/32-simultaneous-shortening.md)：若最大叶数至多 5 时有反例，则有至多 20,093 点的反例；尚未进行该规模的穷举。
- [按非二分块计数](proofs/33-nonbipartite-blocks.md)：当最少二分删点数不超过非二分块数时，猜想成立；各块内部的奇环可任意重叠。
- [双连通块的通用入口与加权计数](proofs/34-clique-block-credits.md)：可给团块等块计入多个单位，覆盖一类只有两个非二分块的删三点图。
- [全部连通奇偶图](proofs/35-parity-graphs.md)：证明可把同层边安排在同一父点下的图，包含所有距离遗传图及单块内删点数任意大的例子。
- [不同双连通块混用三种判据](proofs/36-mixed-block-certificates.md)：覆盖既含需删多点的奇偶块，又含非奇偶块的一类图。
- [二度走廊与外部尾路径](proofs/37-exterior-tails.md)：最优广度优先树的外部尾可翻转，排除一批潜在的删三点反例结构。
- [彻底消除二度尾路径的染色冲突](proofs/38-tail-conflict-eliminated.md)：最优广度优先树在指定森林外没有分支时，逐根不等式成立，不限制外部叶数量。
- [无外部叶的三臂结构](proofs/39-tripod-no-exterior-leaves.md)：排除最优广度优先树含一个外部分支时的一类删三点反例候选。
- [排除无外部叶的其余三臂结构](proofs/40-tripod-opposite-branch.md)：用两次换边处理分支点在另一奇偶类的情形，不再限制分支点奇偶。
- [延长悬挂路径消去外部真叶](proofs/41-extend-exterior-leaves.md)：把一批有外部叶的三臂候选规约到已排除的无外部叶情形。
- [用森林内换边补足最大叶数](proofs/42-local-leaf-improvement.md)：排除一批广度优先树比最优树少一片叶的删三点候选。
- [排除广度优先树少一片叶的删三点候选](proofs/43-one-leaf-deficit-no-exterior-leaves.md)：走廊和尾路径两种形状都已解决，剩余候选的广度优先树必须最优。
- [同侧分支与一片外部叶](proofs/44-one-exterior-tail-even-branch.md)：根在森林内时，用翻转与换边排除相应的全部单外尾删三点候选。
- [根在森林外的单外叶三臂](proofs/45-one-exterior-leaf-root-outside.md)：覆盖分支点的两种奇偶，排除这类全部删三点候选。
- [单外叶的长臂与换边限制](proofs/46-single-leaf-opposite-root-inside.md)：完全排除根侧长臂，并缩小剩余短根侧臂候选。
- [两条长外尾的删点与翻转](proofs/47-two-long-tails-opposite-branch.md)：覆盖不限制根位置的一大类双外叶候选，两种分支点奇偶均有结论。
- [删除至多三个顶点可二分](proofs/48-three-vertices-to-bipartite.md)：补齐单外叶与双外叶的最后分支，证明全部这一子类。
- [所有至多 11 点的图](verification/geng-through-11.md)：使用 nauty/geng 和精确检查器，共覆盖 1,006,700,565 个 11 点非同构连通图，未见反例。
- [早期九点核验](verification/README.md)：覆盖所有至多 9 点的连通图，未发现原题反例；另给出一个 8 点图，排除“任取最大独立集”的加强形式。代码和数据可复现。

新增结果应标明是一般证明、子类证明、反例，还是有限核验。

## 许可

- 原创证明和说明文档： [CC BY 4.0](LICENSE-CC-BY-4.0.md)。
- 原创核验代码（`verification/explore.py`、`verification/exhaustive-extensions.cpp`、`verification/graph6-exact.cpp`、`verification/graph6-parity.cpp`）及原创 Lean 源码：[MIT](LICENSE-MIT)。
- Graph Atlas 数据（`verification/atlas.dat.gz`）：保留 [NetworkX 原许可](verification/NetworkX-LICENSE.txt)，不重新授权。
