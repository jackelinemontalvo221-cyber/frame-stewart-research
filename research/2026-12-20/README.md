# Frame–Stewart 一般证明核验记录

2026 年 12 月 20 日，核验 [agolkjaoi 的 Lean 证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)。原作者在[来源记录](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/formalization.yaml)说明了人工智能参与证明和写作的情况。本目录提供复核、中文数学重述和可复算的测试。

**结论。** 固定版本的整塔定理已通过本机编译、证明项重放和题面检查。在普通汉诺塔中，任意两根柱之间都允许直接移动，盘大小互异，单步移动一枚顶盘且不得大压小，每步费用为一。对每个 $p\ge3$、$n\ge1$ 和每一对不同起终柱，都存在长度恰为 $\Phi_p(n)$ 的整塔转移，任意合法转移都至少这么长。$\Phi_p$ 是 Frame–Stewart 递推值。五柱任意盘数包含在内。内部定理和本目录的检查还覆盖零盘。

这里的证明来自外部项目。核验不说明此前本仓库的每个引理都正确，也不判断成果的优先权、发表状态或同行评审结论。

## 1. 核对了哪份源码

| 记录 | 版本和含义 |
|---|---|
| [Zenodo 早期存档](https://doi.org/10.5281/zenodo.25256920) | 元数据给出的发布日期为 2026-12-16，版本 1.0.0。早期开发用 Lean 4.19.0。 |
| [Palomar 登记](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000099&version=1)和[原始元数据](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000099-v1.json) | 2026-12-19 08:40:12 UTC 登记 v1。状态为 registered。固定 [941154e](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d)。记录列出 con-ron 和 nanoda 两个核验程序。本地没有运行这两个程序。 |
| [本机重编版本](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642) | b9e78a11649fbbb41541add27ec144b9d1f06642。[两提交差异](https://github.com/agolkjaoi/frame-stewart-lean/compare/941154e5b43051f800da2db9b5345c36c0b02c5d...b9e78a11649fbbb41541add27ec144b9d1f06642)只有 README.md。 |
| [官方题面](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Arxiv/2505.12941/FrameStewart.lean#L38-L58) | 三个定义和[定理签名](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Arxiv/2505.12941/FrameStewart.lean#L112-L113)逐行对应 Solution.lean 第 31–51 行及第 243–244 行。 |

[Formal Conjectures 议题](https://github.com/google-deepmind/formal-conjectures/issues/10826)与 [Left to Solve 的移植请求](https://github.com/lefttosolve2/open-math-agents/pull/324545)在检索时仍然开放。此次核验对象是上表所列作者的正式题面版本。没有使用移植请求或旧的 H1 证明作为前提。

本机使用 Lean 4.36.0，工具链提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9。官方 Windows 压缩包 SHA-256 与发布元数据相符。Mathlib 为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842，另八个依赖的 Git 提交与清单一致。下列两个文件按原始字节计算的 SHA-256 与 Palomar 的 verification 字段一致。

~~~text
Challenge.lean  8c2304ef266c142b4657a5f798908a06754b53eafd5c7363e1d0b060d1314b5e
Solution.lean   41049b3d186ed6c1ab9d6ee87479a530ef35aa59d1ca05742ab4dd0f87409458
~~~

## 2. 机器核验结果

1. **标准库核心。** 从源码重编 53 个 Hanoi 模块。顶层 [HanoiAllExact](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean) 给出整塔最优性、递推规格及自由端点的全动路径精确公式。[CheckCore.lean](CheckCore.lean)只导入这个模块，明确检验五柱时存在性和任意路径下界两个量词。对 HanoiAllExact 运行 leanchecker-paranoid --fresh，连同导入常量在新环境中重放，退出码为 0。
2. **题面接口。** [Solution.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L19-L25)只直接导入三个 Mathlib 模块与 HanoiAllExact。Challenge.lean 的待证题面确有一个 sorry。它没有被证明导入。单独编译 Solution 成功，警告包括弃用名称、未使用的化简参数及正盘数条件。最后一个条件未使用，是因为内部定理对零盘也成立。
3. **公理和导出。** [CheckCore.lean](CheckCore.lean) 与 [CheckStatement.lean](CheckStatement.lean) 的所有公理报告都只含 propext、Classical.choice 和 Quot.sound。分别导出下表两组目标的依赖闭包，在空环境重放，两个均获内核接受。[清单核查程序](check_exports.py)逐条解析名字组件，确认所需定理存在且只有这三个公理，无 sorryAx。公理清单检查与内核类型检查是两个不同的步骤。
4. **反向测试。** [control.py](control.py)先要求原导出获内核接受，再在临时副本里保持 FrameStewart.optimal 的类型不变，把它的证明项改成 Nat。内核在该定理处报告类型不匹配并拒绝，符合预期。原始文件没有修改。

| 导出的目标组 | 导出中的 thm 条目数 | 公理条目数 | 内核重放 |
|---|---:|---:|---|
| 整塔定理、递推及 Grosu 定理 | 2267 | 3 | 通过 |
| 正式题面、ASCII 别名及 Grosu 定理 | 2778 | 3 | 通过 |

条目包括相应依赖，计数不表示互相独立的成果数。

## 3. 题面有没有被弱化

[CheckStatement.lean](CheckStatement.lean)在原工程外新建了一套定义。这里给出我用来检查题面等价性的推导。这是我的推断，不是文献里的原话。

- 盘从小到大编号。若某盘在起始柱上最小且在落地后仍为目标柱上最小，同时只改变它的柱号，任何更小盘在移动前就一定避开两柱。反过来，若更小盘都避开这两柱，该盘在移动前后分别处于两柱顶部。step_iff 证明两个方向，transfer_iff 保留整条路径的长度和端点。路径中允许多次移动最大盘，也允许非相邻时刻重复局面。
- Standard 规定空塔、单盘、三柱公式。对 $p\ge4,n\ge2$，递推既须不大于**每个正分割**的费用，也须**存在正分割取等**。比较任意两组符合条件的数列，对盘数强归纳，两组各取一次取等分割即可证明唯一性。nonvacuous 还证明至少有这样一个函数。
- all_pegs 对任意满足该规格的函数证明可达性与普遍下界，five 专门检查五柱。两者调用原有最优性证明。另将这两个声明与 nonvacuous 导出重放，内核接受。这里独立核对了题面，困难的下界仍取自作者的证明。

## 4. 数学核对的关键

按依赖顺序阅读[整塔稿第 1–5 节](towers.md)、[窗口](window.md)、[区间链](chain.md)、[全动下界的归纳](upgrade.md)，最后回到[整塔稿第 6–10 节](towers.md)。中文稿对若干分支作了合并，给出完整的数学推导。Lean 核验只针对源码及两个附加检查文件。

Palomar 的 review 字段为 neutral，并提醒初版 README 把同盘数不等式写成证明主线。检查 [Propagation 的分组构造](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L328-L367)和 [tower](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L220-L245) 可见，主线先把任意节省带到更大的盘数。供给引理只用递归构造上界。证明全动下界时没有预设整塔最优性。作者后续 README 已补上这层关系。

例如五柱 122 盘的递推值为 7935。若整塔少走 $d>0$ 步，增盘构造给出一条 167 盘全动路径，长度 $m$ 满足 $4m\le19976-2d$。全动下界却要求 $m\ge4994$，即 $4m\ge19976$。具体的 8、36、122 盘三组和常数推导见[五柱算例](towers.md)。

独立的 Python 检查还覆盖了 21 组小图的两类最短距离、2,592,273 个三柱窗口（含 139,872 个共用删除步的窗口）、每一权重下的 18,001 个区间组合。这些有限复算用于检查中文推导和程序，无法单独证明任意盘数的结论。

## 5. 复现

以下命令按 Bash 语法给出。在本仓库根目录执行，假定已安装 Git、Python 3.10 或更新版本、Lean 4.36.0 和 Lake。新建干净核验目录，或复用已核对的同一版本。先按作者工程下载固定依赖。网络不通时可以由 Lake 从源码构建缺少的模块。输出重定向需保留 UTF-8 字节。

~~~bash
set -eu
audit="$PWD/research/2026-12-20"
mkdir -p local-verify
cd local-verify
git -c core.autocrlf=false clone https://github.com/agolkjaoi/frame-stewart-lean.git frame-stewart-lean
cd frame-stewart-lean
git checkout --detach b9e78a11649fbbb41541add27ec144b9d1f06642
lean --version
lake build HanoiAllExact
lake env lean -t0 "$audit/CheckCore.lean"
lake env leanchecker-paranoid --fresh -v HanoiAllExact
lake exe cache get Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.Basic Mathlib.Order.Bounds.Defs
lake build Solution
lake env lean -t0 -R "$audit" -o .lake/build/lib/lean/CheckStatement.olean "$audit/CheckStatement.lean"
lake env leanexport HanoiAllExact -- Hanoi.frame_stewart_exact Hanoi.frameStewart_recurrence Hanoi.grosu_exact > ../core.ndjson
lake env leanexport Solution -- FrameStewart.optimal 'Arxiv.«2505.12941».frame_stewart' Hanoi.grosu_exact > ../solution.ndjson
lake env leanexport CheckStatement -- IndependentAudit.all_pegs IndependentAudit.nonvacuous IndependentAudit.five > ../audit.ndjson
python -B "$audit/check_exports.py" . ../core.ndjson ../solution.ndjson
for file in ../core.ndjson ../solution.ndjson ../audit.ndjson
do
  lake env leanchecker-paranoid --from-export "$file"
done
lake env python -B "$audit/control.py" ../solution.ndjson
python -B "$audit/check_towers.py"
python -B "$audit/check_window.py"
python -B "$audit/check_chain.py"
~~~

本次 Windows 环境下，默认缓存传输遇到证书吊销服务离线。用另一系统客户端在默认 TLS 校验下获取了同一份清单中的 706 个缓存文件，随后使用官方缓存工具解压。缺少的 Mathlib.Tactic.Substs 由 Lake 从锁定的源码直接编译。最终的证明导出和内核重放均在本机完成。

## 6. 第二套检查器

发行包随附的 lean4lean 在 Windows 上读取第一个 .olean 文件就报文件头不兼容。改用与本机相同的 Lean 4.36.0 从 [Lean4Lean 固定源码](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436)构建，依赖 Batteries 的提交与主工程相同。逐个通过 53 个核心模块（共 2983 条声明）、Solution（59 条声明）和 CheckStatement（31 条声明）。见[选取的本机运行输出](verification.txt)。以下命令接续上一节，使用编译出的程序逐模块复查。

~~~bash
git clone https://github.com/digama0/lean4lean.git ../lean4lean
git -C ../lean4lean checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
(cd ../lean4lean && lake build lean4lean)
checker="$PWD/../lean4lean/.lake/build/bin/lean4lean"
for mod in Hanoi/*.lean
do
  lake env "$checker" "$(basename "$mod" .lean)"
done
lake env "$checker" Solution
lake env "$checker" CheckStatement
~~~

此处逐模块复查各自新增的声明，使用已导入的环境。并未用 Lean4Lean 从头重查整个 Mathlib。第 2 节中从空环境重放导出的闭包另由 Lean 官方工具执行。
