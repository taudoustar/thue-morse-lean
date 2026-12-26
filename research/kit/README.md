# Thue–Morse 同色等差数列的九份研究札记与复核程序

起点从 0 编号，长度按项数计算。t(x) 是二进制中 1 的总数模 2。A(d) 对所有非负起点取最长同色等差数列的长度。D(n) 是令 A(d) 恰好为 n 的最小正奇数公差。所有证明稿均未经过同行评审，不主张文献优先权。

## 从哪里读起

- **tm-minima.pdf** 先从 D(2026) = 544210425 和 n = 914、915、916 的反差读起。第 8–10 页说明表格如何合并、预测如何与精确值比较。
- **tm-spikes.pdf** 第 1–13 页给出无穷多个尖峰和 5/2 的下界指数，第 14–22 页将指数提高到 13/5。还给出 1 < γ < 3 时 D(n)/n^γ 的聚点。证明用到 tm-cubic、tm-uniform、tm-critical 中的引理。
- **tm-critical.pdf** 给出通常能算出 D(n) 的整数公式、例外集估计和极限分布。证明在第 3–24 页用到了最关键的两步长计数引理。这份证明依赖 tm-cubic 及 tm-uniform。
- **tm-neighbors.pdf** 从典型公式出发，推导相邻最小公差的上升、下降、局部峰谷和比值的密度。
- **tm-heights.pdf** 令 H(n) 为 D(n) 除以两侧较大值。超过 64 倍的自然密度为 1/32，超过 16 倍则没有自然密度。还给出分段概率、半次矩的分界和小值成对出现的规律。第 13 页展示精确表中的八对数，第 14 页画出频率随尺度的变化。证明用到以上几份文稿。

## 其余四份文稿

- **tm-cubic.pdf** 给出几乎所有长度的三次指数、次临界范围的计数和奇数目标的显式构造。第 22–24 页可直接阅读具体例子。
- **tm-uniform.pdf** 证明对每个充分大的 n 都有 D(n) ≤ 256 n³ + O(n²)。这份证明引用主稿的差分、抽样与端部引理。没有给出可用于小 n 的统一起算点。
- **tm-peaks.pdf** 分类二幂两侧的全部最长段，研究最早起点、起点密度、间距及去掉特殊公差后的两个尖锐上界。第 9–12 页含计算机辅助证明。
- **tm-counts.pdf** 固定 n，研究合格奇公差的个数。表格涵盖 n=6 到 18。第 8–12 页的一般增长结论不依赖表格。

前作的公开 Lean 代码见 [分类定理 f972bdc](https://github.com/taudoustar/thue-morse-lean/tree/f972bdcfc7b490e9dc68bd9b7fabf917edfdbc7d)。最初问题见 [Joshi 和 Rust 第 3.7 问](https://arxiv.org/pdf/2501.05830v2#page=7)。这里的极值和计数问题是后续问题。

## 形式化范围

使用 Lean 4.24.0 和自带的 Std，无需 mathlib。请先编译基础文件，再在当前目录运行第二个文件。预期输出分别保存在 lean-followup.txt 和 lean-spikes.txt，公理依赖均为 propext、Classical.choice 和 Quot.sound。

```sh
lean -o TmFollowup.olean TmFollowup.lean
LEAN_PATH=. lean TmSpikes.lean
```

```powershell
lean -o TmFollowup.olean TmFollowup.lean
$env:LEAN_PATH=(Get-Location).Path
lean TmSpikes.lean
```

- TM.Twin.twin_spec 证明奇数目标的二重数字构造，包括对全体起点的最长长度上界。
- TM.Twin.short_odd 证明对奇数 q ≥ 5，存在 d < 256 q 4^q 使 A(d)=q+4。
- TM.Twin.power_plus_five 处理二幂 Y ≥ 16 的 A((Y−1)(Y²+1))=Y+5。还核对了 69 和 261 两例。
- TM.Starts.plus_all、minus_even_all、minus_odd_all 对 k ≥ 2 给出 2^k±1 的精确长度、全部起点和最早起点。
- TM.Spikes.spike_sides 证明当 Q=2^(6j+1)，j ≥ 2，两个步长 9(Q+1) 和 9(Q−1) 的最大长度分别为 ⌊Q/9⌋+4 和 ⌊Q/9⌋+6。TM.Spikes.at_915 取 j=2。

上述 Lean 文件只验证列出的命题及所需引理。未形式化 D(n) 的全局最小性、渐近估计、密度、计数或有限搜索的完备性。

## 精确值与典型公式

在解压目录运行以下命令。下列命令只需要 Python 3.10 及以上的标准库。表内起点不要求最早。各组较大 n 有缺口，不能把零散命中的目标当作连续样本。

```sh
python3 tm_predict.py 914 915 916 1265 2026
python3 tm_predict.py --summarize
python3 check_minima.py
python3 audit_followup.py
python3 check_orders.py
python3 check_neighbors.py
python3 check_spikes.py
python3 check_height_cells.py
```

- minima.csv 中 n、minimum_odd_d、one_start、exact_ratio_d_over_n_cubed 分别为目标、最小奇公差、一个起点和精确比值。含 2 和 4 至 1264 的全部目标，合计 3069 个已核验值。没有第 1265 行。现有界是 4829743359 < D(1265) ≤ 13954452735。
- tm_predict.py 分开标出表中最小值和由公式得到的预测。例外既可能偏高也可能偏低，预测本身不能用来排除公差。
- check_minima.py 逐项核对起点，比较 28 对重叠范围，同时用直接法重算 d ≤ 8191 的小情形。--quick-2026 只检查两个 2026 清单。--write 会重新生成 minima.csv。
- audit_followup.py 从 TeX 读出数字，核对有限表格、升降计数和两个符号的九个余数。加 --programs 会重算 secondary.csv 中三个步长的上界检验，并比较两个枚举程序在小范围内的每一行。--scalar 还检查独立编译的标量版本。
- check_spikes.py 从表中重算尖峰并在四组大下标上比较整数公式与门槛判据。check_height_cells.py 独立枚举有理端点切开的区间，比较六个区间长度和求和结果。
- check_orders.py、check_neighbors.py 用精确分数核对有限网格上的分布与分段积分，并从头计算若干样本。所有这些测试都不代替连续参数的证明。

### 重新生成完整的最小值搜索

常规检查直接使用随附的清单。清单中的见证和交叉核对无法单独证明没有遗漏。要从头排除所有更小步长，可在一份新的解压副本里运行以下命令。用另一份副本保留参考值。最大的两轮各需数十分钟或更久，耗时与编译器、内存、线程数有关。

```sh
c++ -std=c++17 -O3 -pthread tm_min.cpp -o tm_min
c++ -std=c++17 -O3 -pthread tm_min_wide.cpp -o tm_min_wide
c++ -std=c++17 -O3 -pthread audit_2026.cpp -o audit_2026
c++ -std=c++17 -O3 -pthread -DSCALAR tm_min.cpp -o tm_scalar
c++ -std=c++17 -O3 tm_cubic.cpp -o tm_cubic
python3 audit_followup.py --programs --scalar

./tm_min 544210425 1024 4096 4096 4 > min-2026.csv
./audit_2026 3 > at-least-2026.csv
python3 check_minima.py --quick-2026
python3 verify_2026.py
./tm_min 520319 1 16384 4096 4 > sweep-1.csv
./tm_min 1433425 16 4096 4096 4 > sweep-16.csv
./tm_min 3129153 32 4096 4096 4 > sweep-32.csv
./tm_min 33489407 64 4096 4096 4 > sweep-64.csv
./tm_min 75366975 128 4096 4096 4 > sweep-128.csv
./tm_min 670563073 256 8192 4096 4 > sweep-256.csv
./tm_min_wide 4294967295 512 16384 4096 4 > sweep-512.csv
./tm_min_wide 4829743359 512 16384 4096 4 4294967297 > sweep-extra.csv
./tm_cubic 915 1265 1485 > secondary.csv
python3 check_minima.py
```

参数依次为最大公差、K、B、截断长度、线程数。宽整数版的可选末参数为起始奇公差。只有 n < 4096 的行才能给出精确长度。相同长度允许输出不同起点。独立清单中的 1559 个公差全都能达到 2026 项，其中 1558 个还达到 2027 项。两个程序都基于二进制分块。

在 Windows 的 x64 Native Tools 开发者 PowerShell 中，编译和回归测试可用以下命令。生成 CSV 时在 PowerShell 7 中把 ./程序名 改成 .\程序名.exe 即可。旧版 PowerShell 需显式保存为 UTF-8。

```powershell
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 tm_min.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 tm_min_wide.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 audit_2026.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 /DSCALAR /Fe:tm_scalar.exe tm_min.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 tm_cubic.cpp
python audit_followup.py --programs --scalar
```

## 构造、二幂附近的极值、计数

所有命令都在解压目录下运行。Python 脚本使用 3.10 或更新版。只有 verify_2026.py 需要 NumPy。重画配图才需要 ReportLab。

在 Linux 或 macOS 下编译并核验有限证书。

```sh
c++ -std=c++17 -O3 tm_cubic.cpp -o tm_cubic
c++ -std=c++17 -O3 audit_peaks.cpp -o audit_peaks
c++ -std=c++17 -O3 count_layers.cpp -o count_layers
python3 check_cubic.py --rerun ./tm_cubic
python3 verify_2026.py
python3 check_peaks.py
./audit_peaks
python3 sparse_gaps.py
python3 counts.py
python3 check_counts.py
python3 check_shape.py
python3 audit_tables.py
python3 check_pruning.py ./count_layers
python3 counts.py 18 1000000
```

在 Windows 的 x64 Native Tools 开发者 PowerShell 中可用以下命令。

```powershell
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 tm_cubic.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 audit_peaks.cpp
cl.exe /nologo /O2 /EHsc /utf-8 /std:c++17 count_layers.cpp
python check_cubic.py --rerun .\tm_cubic.exe
python verify_2026.py
python check_peaks.py
.\audit_peaks.exe
python sparse_gaps.py
python counts.py
python check_counts.py
python check_shape.py
python audit_tables.py
python check_pruning.py .\count_layers.exe
python counts.py 18 1000000
```

- check_cubic.py 比较 tm-verified.csv、tm-bigger.csv 的全部记录，另行处理八个未通过充分条件的目标。直接运行 tm_cubic --range 16 600 会因这八个目标返回 2。省去 --rerun 时只核对已有表格中的下界见证与参数，不会重新计算全部上界证书。
- verify_2026.py 用整数秩对而非散列判等，独立核对两个 2026 项例子。较小的是 d=544210425，起点 x=3296904349203，另由两份穷举清单核验其最小性。参照输出为 tm-2026.txt。
- check_peaks.py 和 audit_peaks.cpp 分别计算有限状态检验，使用不同的集合表示。peak-check.txt 保存 Python 输出。sparse_gaps.py 处理远距离数位的全部间距族，参照输出在 sparse-check.txt。
- counts.py 从 layer_*.txt 重新约分并生成 counts.json。多项式系数按升幂排列，生成函数中 z 的指数为二进制位数减 2。命令行查询的第二个数字是公差的二进制位数。check_counts.py 直接计算 2–13 位的全部奇公差，并与有理函数比对。audit_tables.py 还会逐行检查两张 TeX 表，独立用递推及有限差分插值复算一百万位的值，并做一些有限代数测试。这些测试不替代渐近证明。

## 从头重算状态图

预先保存了 C++ 输出，常规核验不必重做最大的一次计算。参数 L 表示 n+1。要完整重算，可在新的副本中运行下面的命令。最后几个 L 的运行时间和内存用量增长很快。机器明确支持 AVX2 时可选择编译选项 -mavx2 或 /arch:AVX2。无此选项也能用标量版本。

```sh
for L in $(seq 7 19); do ./count_layers "$L" > "layer_$L.txt" || exit 1; done
python3 counts.py
python3 audit_tables.py
```

```powershell
foreach ($L in 7..19) {
  .\count_layers.exe $L | Set-Content -Encoding utf8 "layer_$L.txt"
  if ($LASTEXITCODE) { throw "count_layers failed at L=$L" }
}
python counts.py
python audit_tables.py
```

计时、缓存命中和扫描次数不参与数学结论。--full 可在小规模禁用剪枝。check_pruning.py 对 L=7 到 14 分别在两种模式下重建完整状态图并比较约分后的生成函数。另有 count_fast.cpp 的 rank_7.txt 至 rank_17.txt 及未剪枝版本 count_tm.cpp 的 cnt_11.txt 至 cnt_16.txt。若在本目录中，counts.py 会自动做相应交叉核对。独立检查完整状态图时应重跑 C++，单靠初始若干个系数不足以确定无穷序列。

## 文稿源码

九份 XeLaTeX 文稿的源文件以 -note.tex 结尾，均使用 base.tex。配图 PDF 随附。安装含 ctex、Fandol、newtx 的 TeX 发行版后，对每个源文件运行两次 xelatex 即可。图可用 cubic_figures.py、every_figure.py、peak_figures.py、count_figures.py、critical_figure.py、minima_figures.py、neighbors_figures.py、height_figure.py 重建。文件包不含可执行程序或第三方工具链。

要由九份论文 PDF 重建带有内部链接和书签的 169 页合订本，先确保安装 pypdf 6 和 XeLaTeX。在解压目录运行下列命令。合订本使用各篇自身的页脚编号，第二页的索引标出了文件页码。

```sh
xelatex reading-guide.tex
xelatex reading-guide.tex
python3 assemble_notes.py
```

SHA256SUMS 列出除自身外的全部文件的 SHA-256 校验值。
