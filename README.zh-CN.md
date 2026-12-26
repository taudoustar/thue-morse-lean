# Thue–Morse 数列中最长同色等差数列的长度

[English](README.md) · [主定理](modules/ThueMorse.lean#L104) · [单文件证明](ThueMorseFull.lean) · [后续研究](research/)

本仓库用 Lean 4 证明了 [Joshi 和 Rust 第 3.7 问](https://arxiv.org/pdf/2501.05830v2#page=7)的三个结论。

按自然数二进制展开中 1 的个数的奇偶性给它染色。固定正公差 $d$，起点 $x$ 可以是任意非负整数。用 $A(d)$ 表示同色等差数列 $x,x+d,\ldots$ 最多能有多少项。两种颜色都计入。

| 长度 $n$ | 满足 $A(d)=n$ 的奇公差 $d$ | 最大奇公差 |
| --- | --- | --- |
| 1 或 3 | 无 | 不存在 |
| 2 | 1 | 1 |
| 4 | 11、13、35 | 35 |
| 5 | 19、29 | 29 |
| 每个 $n \ge 6$ | 各有无穷多个 | 无上界 |

例如，$A(11)=4$ 同时要求存在一个起点使前四项同色，且没有任何起点能使前五项同色。可以直接查看 [`TM.fiber_definition`](modules/ThueMorse.lean#L20) 的量词。

## 如何验证

安装 Lean 4.24.0 后，在仓库根目录运行以下命令。单文件只导入 `Std`，不需要 Mathlib 或 Python。

```sh
lean -j1 -DwarningAsError=true ThueMorseFull.lean
```

结束时，`TM.JoshiRust`、`TM.small_iff` 和 `TM.full_range` 的公理列表均应只有 `propext`、`Classical.choice`、`Quot.sound`。运行 `lake build ThueMorse` 可以编译原有的 29 个分类证明模块。`lake build` 会同时核验分类证明和后续证明。[lean-toolchain](lean-toolchain) 指定了版本。

## 最小奇公差和起点

[后续研究](research/)考察使 $A(d)=n$ 的最小正奇公差 $D(n)$。在仓库根目录运行 `lake build TmSpikes` 可核验新增的[精确长度和起点定理](research/kit/TmFollowup.lean)以及[尖峰两侧的长度公式](research/kit/TmSpikes.lean#L446)。

[九篇研究札记合订本](research/tm-research.pdf)给出证明思路和计算方法。[3069 个最小值](research/kit/minima.csv)来自有限搜索，渐近结论是尚未经过同行评审的数学证明稿。Lean 证明覆盖了指定公差的全局最长长度，尚未形式化对所有公差取最小值的论证。

## 证明路线

1. [TmBasic](modules/TmBasic.lean) 定义数位奇偶性、同色等差数列和全局最大长度，证明 Thue–Morse 递推式。
2. [TmFill](modules/TmFill.lean) 和 [TmLower](modules/TmLower.lean) 通过构造二进制数位块控制各项的颜色。[TmAllLarge](modules/TmAllLarge.lean#L51) 汇总一般构造、二的幂附近的特殊情形和四个小长度，证明对每个 $n \ge 6$ 和任意给定的界，都能找到超过这个界的奇公差，使最大长度恰为 $n$。
3. [TmSix](modules/TmSix.lean) 用有限状态表证明每个至少为 64 的奇公差都能得到六项同色数列。[TmSmall](modules/TmSmall.lean#L35) 检查其余奇公差，列出最大长度小于六的全部情形。
4. [ThueMorse](modules/ThueMorse.lean#L104) 将这些结果合并为主定理。`TM.full_range` 还证明，允许任意正公差时，只有 1 和 3 这两个正整数无法成为最大长度。

## 可选的重建检查

以下两条命令使用 Python 3.10 及以上版本的标准库。每次都会在新的临时目录中重建有限状态表，核对模块合并结果，并调用 Lean 验证。

```sh
python scripts/recheck.py          # 逐个验证模块
python scripts/recheck.py --single # 验证合并文件
```

修改模块后，可运行 `python scripts/combine.py` 更新单文件。Python 只负责生成候选数据，证明所需的[表格](modules/TmData.lean)性质全部由 Lean 核验。

## 出处

题目见 Gandhar Joshi 和 Dan Rust 的[论文第 3.2.1 节](https://arxiv.org/abs/2501.05830v2)。另有 [trureturing 的形式化记录](https://www.trureturing.org/research/joshi-rust-2025-thue-morse-infinite-odd-fibers/)处理第二小问。本仓库独立定义了相关数学对象，只依赖 Lean 标准库。
