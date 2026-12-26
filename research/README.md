# 最小奇公差与尖峰

[研究札记合订本（169 页）](tm-research.pdf) · [下载复核包](tm-followup.zip) · [浏览源码及复核说明](kit/) · [最小值表](kit/minima.csv)

设 $A(d)$ 是公差为 $d$ 时在任意非负起点能达到的最长同色等差数列的项数。$D(n)$ 是满足 $A(d)=n$ 的最小正奇数 $d$。例如，有限穷举给出以下三个相邻的最小值。

| 最长项数 $n$ | 最小奇公差 $D(n)$ |
| ---: | ---: |
| 914 | 73,737 |
| 915 | 4,829,738,753 |
| 916 | 73,719 |

## 用 Lean 核验

在仓库根目录运行 `lake build TmSpikes`。使用 Lean 4.24.0 自带的 Std 即可。

- [TmFollowup.lean](kit/TmFollowup.lean#L298) 包含奇数目标构造和[二幂附近的全部最长段起点](kit/TmFollowup.lean#L1262)。
- [TmSpikes.lean](kit/TmSpikes.lean#L446) 证明当 $Q=2^{6j+1}$ 且 $j\ge 2$ 时，$A(9(Q+1))=\lfloor Q/9\rfloor+4$，$A(9(Q-1))=\lfloor Q/9\rfloor+6$。取 $j=2$ 就得到 $A(73737)=914$ 和 $A(73719)=916$。

后续证明自带基础定义，与原分类证明分开编译。两组文件使用相同的 `TM` 命名空间，在新文件中引用后续定理时只需 `import TmSpikes`。

## 复核数据

在仓库根目录使用 Python 3.10 及以上版本运行以下命令。

```sh
python research/kit/tm_predict.py 914 915 916 2026
python research/kit/check_minima.py
python research/kit/audit_followup.py
```

第一条命令分别显示表中记录与预测值。后两条检查已保存的清单、起点和文稿中的例子。要从头重算所有更小的公差，请按[完整复算说明](kit/README.md)编译并运行 C++ 程序。表格包含 $n=2$ 和 $4$ 到 $1264$ 的全部目标，更大的目标只收录部分值。

最小性依赖有限搜索。一般的增长、密度和计数结论仍是待审阅的证明稿。这些结论尚未整体形式化。

## English guide

The [collected notes](tm-research.pdf) are in Chinese. The [archive](tm-followup.zip) contains the same files as [kit](kit/), including the Lean sources, C++ searches, Python checks, raw data and [checksums](kit/SHA256SUMS). The two Lean files prove exact lengths for specified differences and characterize certain starting positions. The minimum differences rely on finite computations. The asymptotic arguments remain unreviewed.
