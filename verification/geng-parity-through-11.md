# WOWII 第 180 题：奇偶对称形式的 11 点核验

**结果：所有 2 至 11 点的非同构连通简单图都已核验，未发现奇偶对称形式的反例。** 与[先前只检查偶距离类的 11 点核验](geng-through-11.md)不同，本次由每个根同时计算两种距离奇偶类。令 \(P=\max_r\max(|E_G(r)|,|O_G(r)|)\)，检查 \(L+b\ge1+\alpha+P\)。这个版本可以在固定图上提高右端；[两种版本对所有图成立是等价的](../proofs/17-parity-equivalence.md)。有限检查不是一般证明。

## 分组与结果

使用 nauty/Traces 2.9.3 的 **geng** 生成非同构连通图。程序计算 \(P\)、最大偶球 \(M\)、最大度数 \(\Delta\) 和最短的实现 \(M\) 的根离心率。随后按顺序处理：

1. 若 \(P=M\) 且某个实现 \(M\) 的根离心率至多 3，用[已证结论](../proofs/01-basic-cases.md)。
2. 若 \(\Delta\ge P\)，因为把最大度点的星扩充成生成树可得 \(L\ge\Delta\)，又有 \(b\ge\alpha+1\)，结论成立。
3. 精确计算 \(\alpha\)。若 \(P\le\alpha+1\)，用[已证结论](../proofs/19-independence-plus-one.md)；若 \(P+\alpha\le n\)，用 [DeLaViña–Waller 定理 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf/) 的 \(L+b\ge n+1\)。
4. 对剩余图精确计算 \(b\) 及最小连通支配数，再得到 \(L\)，直接比较两个整数。

| 顶点数 | 非同构连通图 | 规则 1 | 规则 2 | 规则 3 | 规则 4（精确） |
|---:|---:|---:|---:|---:|---:|
| 9 | 261,080 | 171,863 | 74,018 | 3,600 | 11,599 |
| 10 | 11,716,571 | 8,072,272 | 3,202,857 | 69,183 | 372,259 |
| 11 | 1,006,700,565 | 718,906,584 | 265,044,603 | 3,836,275 | 18,913,103 |

11 点的精确分组中有 277,953 个取等；这不是全体 11 点图的取等数。作为交叉检查，8 点图还关闭了所有筛选，直接计算全部 11,117 个图，未发现反例，其中 696 个取等。完整输出见[运行记录](geng-parity-results-through-11.txt)。

## 复现

使用[官方 nauty/Traces 2.9.3 源码](https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz)中的 geng，编译同目录的 [graph6-parity.cpp](graph6-parity.cpp)：

~~~bash
set -euo pipefail
g++ -O3 -mpopcnt -std=c++17 graph6-parity.cpp -o graph6-parity
for n in $(seq 2 10); do geng -cq "$n" | ./graph6-parity "$n"; done
for j in $(seq 0 31); do geng -cq 11 "$j/32" | ./graph6-parity 11; done
geng -cq 8 | ./graph6-parity 8 --all-exact
~~~

32 个 11 点分片彼此不交，可以并行。程序在发现反例时输出 graph6 及 \(L,b,\alpha,M,P\)，并返回非零状态。筛选的作用只是减少精确枚举，不把有条件的证明当作计算结果。
