# 通过 nauty/geng 核验到 11 个顶点

**所有 2 至 11 个顶点的非同构连通简单图均已覆盖，未发现 WOWII 第 180 题的反例。** 这不是一般证明，也不声称是现有文献中最早或最大的核验。

| 顶点数 | 非同构连通图 | 最大偶球根离心率至多 3 | 已知不等式直接覆盖 | 直接精确计算 |
| --- | ---: | ---: | ---: | ---: |
| 10 | 11,716,571 | 11,589,853 | 30,134 | 96,584 |
| 11 | 1,006,700,565 | 1,000,917,706 | 1,552,341 | 4,230,518 |

生成数与 [OEIS A001349](https://oeis.org/A001349) 的连通非同构图数相符。完整输出（含 32 个分片）见 [geng-results-through-11.txt](geng-results-through-11.txt)。低阶结果也从同一个新程序运行；7 点禁用全部理论筛选时得到 853 图及 95 个等号，和此前 Atlas 复算一致。

程序逐图按最短距离计算 M。先用已证的[小离心率情形](../proofs/01-basic-cases.md)排除相应图，再用 [DeLaViña–Waller 定理 3、4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf/)覆盖 M ≤ α 或 M + α ≤ n 的其余图。对所有尚未覆盖的图，精确计算独立数 α、最大诱导二分子图阶 b 及最小连通支配集大小 γ；在至少三点时，L = n − γ。可传入 `--all-exact` 禁用两种理论筛选；完整 11 点结果使用了筛选。输出中的 exact-equalities 只统计直接计算的图，不是全部等号数。

## 复现

使用 [nauty/Traces 2.9.3](https://pallini.di.uniroma1.it/) 的 `geng`（或将命令替换为系统安装的 `nauty-geng`），在本目录运行。分片为同一个生成集合的划分；需要合并全部 32 个分片，不能把任一分片结果当成全体。

```bash
set -euo pipefail
g++ -O3 -std=c++17 graph6-exact.cpp -o graph6-exact
for n in $(seq 2 10); do geng -cq "$n" | ./graph6-exact "$n"; done
mkdir -p order11
seq 0 31 | xargs -n1 -P4 bash -o pipefail -c \
  'geng -cq 11 "$1/32" | ./graph6-exact 11 > "order11/$1.txt"' _
cat order11/*.txt
```

计算使用了 `-mpopcnt` 提速；是否启用这个编译选项不影响结果。生成器参考：B. D. McKay、A. Piperno，[Practical Graph Isomorphism, II](https://doi.org/10.1016/j.jsc.2013.09.003)，Journal of Symbolic Computation 60 (2014), 94–112。

## 对后续证明的一条提醒

固定取到最大偶距离球的根 r，设 J 为同层边组成的图。删除 J 的一个顶点覆盖足以让原图二分，因此 n−b ≤ τ(J)。但更强的目标 L+(n−α) ≥ M+τ(J)+1 不总成立，即使允许挑选实现 M 的根。

例如取顶点 0 至 8、边 `01 04 05 14 18 26 27 28 37 45 56 58 67 68`。唯一实现 M=6 的根为 3，这时 J 的边为 `01 04 14 26 58`（三角形加两条不交的边），故 τ(J)=4。用 [explore.py](explore.py) 逐子集验证得到 L=5、α=4、b=7。加强式便要求 10 ≥ 11，失败；而原猜想是 12 ≥ 11，仍成立。事实上删去 0、6 即可令原图二分，说明允许重新二着色远比强制保持根的距离奇偶划分灵活。
