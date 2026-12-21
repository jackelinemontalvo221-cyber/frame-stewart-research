# 多柱汉诺塔与 Frame–Stewart 猜想

**[中文论文初稿《多柱汉诺塔整塔最短路径的中点结构与停稳时刻》](output/pdf/shortest-paths-zh.pdf)**　[LaTeX 源稿](research/paths/paper/shortest-paths-zh.tex) · [阅读与复核说明](research/paths/paper/README.md)。研究稿尚未经同行评审，未核实优先权。

**最优路径结构研究 · 2026 年 12 月 21 日**　[任意柱数统一证明](research/paths/next/all.md)给出所有 $p\ge3$ 的中点结构。当 $N\ge\binom p2$，每条最短路的中点都按连续盘号成塔。当 $N\ge\binom{p+1}3$，每组在下一组底盘首动前已经归齐。五柱 98 盘和 120 盘分别有 96 个和 6 个带标号中点。参见[研究总览](research/paths/README.md)、[较小盘数分类](research/paths/short.md)和[早期证明复审](research/paths/next/review.md)。[中点与时序定理已通过 Lean 核验](research/paths/formal/README.md)。研究稿尚未经同行评审。

[五柱 10 至 120 盘的最短路径数](research/paths/next/count120.md)和[完整整数表](research/paths/next/counts120.txt)。固定起终柱，辅助柱带标号。98 盘共 96 个中点，整条最短路径数有 617 位。120 盘共 6 个中点，路径数有 531 位。另见[最多能提前多少步](research/paths/next/prefix.md)。

本仓库记录多柱汉诺塔最短路径的研究。用 $p$ 表示柱数，$N$ 表示整塔盘数，$n=N-1$ 表示疏散盘数。把 $n$ 枚盘从同一根柱上移开，最终让起柱和另一根指定柱都为空，所需最少步数记为 $V_p(n)$。整塔最短距离满足 $d_p(N)=2V_p(N-1)+1$。

**2026 年 12 月 20 日核验**　[agolkjaoi 的外部 Lean 证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)已在本机重编译，并通过导出证明重放与独立题面检查。对于普通全连通汉诺塔，任意 $p\ge3$、任意盘数 $N$ 均有 $d_p(N)=\Phi_p(N)$，其中 $\Phi$ 是 Frame–Stewart 构造费用。参见[核验报告和复现步骤](research/2026-12-20/README.md)、[中文数学证明](research/2026-12-20/towers.md)和[独立 Lean 题面](research/2026-12-20/CheckStatement.lean)。本仓库贡献的是复核、数学重述和交叉检查。

## 截至 12 月 16 日的独立研究记录

以下是本项目原有路线的进度。外部定理已经覆盖这些盘数，原稿中各个引理仍有单独的审查问题。

**五柱的历史进展**　[35 至 56 盘](research/五柱汉诺塔-至56盘的最优性证明.md)、[56 至 84 盘](research/next32/五柱至84盘-合并证明.md)及[至 120 盘合并稿](research/next64/五柱至120盘.md)给出整塔至 120 盘的计算机辅助候选证明。在 $84\le N\le120$ 时得到 $d_5(N)=128N-7937$，代入 120 盘为 7423 步。[第 121 盘](research/next128/五柱121盘.md)另用下一段的下界，候选最少步数为 7679。新增证明未经形式化验证或同行评审，本项目原有路线止于 121 盘。

### 一般盘数的研究稿

**五柱的有限归约**　[一般归纳步](research/general/五柱猜想的显式有限归约.md)给出一个充分条件。若整塔至 3,101,560 盘均精确，则所有盘数均精确。这里的上限来自指数 $a\ge256$ 的估计。[常数核验](research/general/check_cutoff.py)只核对归约中的算术。该路线当时尚未完成 122 盘至该上限的证明。

[全动路径的下界](research/general/固定柱数全动路径的常数比下界.md)以递归切分证明同阶估计。由此可得[五柱渐近最优性](research/general/五柱构造的渐近最优性.md)及其[固定盘数误差](research/general/五柱的固定盘数误差.md)。后者给出 $\Phi_5((N-c)_+)\le d_5(N)\le\Phi_5(N)$，其中 $c$ 为绝对常数，尚未证得 $c=0$。对[任意固定 $p\ge5$](research/general/固定柱数的渐近最优性.md)，稿件给出的相对误差上界为 $O_p(N^{-2/(p-2)})$。这些渐近推导不依赖上面的有限核验，均有待独立审查。

[充分大盘数的五柱递推](research/general/五柱最终满足递推.md)使用小盘数的真实最短步数作为右端。它允许有限处的误差一直传播。[稳定误差稿](research/general/五柱的稳定误差形状.md)证明，若这些推导成立，五柱猜想等价于一个尚未确定的非负二进有理数为零。

### 84 盘证明的复审

复审分为[基础引理与 35、56 盘](research/audit84/base.md)、[新盘投影与分块](research/audit84/new.md)、[旧盘计数与两至四次覆盖](research/audit84/paths.md)、[共同切分与五次以上覆盖](research/audit84/high.md)。复审补写了截断及换柱条件，未发现推翻所审主结论的错误。程序核对的是各引理化出的有限问题，路径论证仍需同行审查。

~~~sh
python -B research/check/verify_84.py
python -B research/audit84/check_new.py
python -B research/audit84/check_paths.py
node research/audit84/check_high.mjs
~~~

## 阅读顺序

1. [完整中文证明](Frame-Stewart-Lean-2026-12-08/Frame-Stewart-H1-完整中文证明.md)从原始 Lean 代码还原数学论证，附[上游来源、版本与许可](Frame-Stewart-Lean-2026-12-08/README.md)。R1 和 H1 给出 $p\ge5$、$N\le\binom{p+1}3$ 时的最优性。
2. [五柱研究稿](research/五柱汉诺塔-至35盘的最优性证明.md)提出计算机辅助论证，在 $20\le N\le35$ 范围内得到 $d_5(N)=16N-209$。其中的有限引理附有两种实现。另有[三柱分段的纸笔推导](research/covers/三柱分段容量的纸笔推导.md)，一次覆盖时所得界稍弱，仍足以完成原论证。
3. [一般柱数的分组方法](research/general/所有组用柱齐全的斜率八.md)研究每一组都用过全部可用非源柱时的下界。未用柱和空组须另行讨论。
4. [研究记录](progress.md)按已证结果、未解决问题、失败路线及后续计划分类，保留先前版本的推导过程。

令 $N_p=\binom{p+1}3$。下列三份研究稿均不依赖五柱的有限枚举。

| 纸笔证明稿 | 适用柱数 | 六柱整塔盘数 | 候选最短步数 |
|---|---|---:|---:|
| [第四个相邻盘数](research/general/第四个相邻盘数.md) | $p\ge4$ | 39 | 273 |
| [第五个相邻盘数](research/general/第五个相邻盘数-候选.md) | $p\ge4$ | 40 | 289 |
| [第六个相邻盘数](research/general/第六个相邻盘数-候选.md) | $p\ge5$ | 41 | 305 |

最新稿给出 $d_p(N_p+6)=8N_p-2p^2+97$ 的候选证明。可用 `python -B research/check/verify_adjacent.py` 独立核对构造费用与 Frame–Stewart 递推。脚本验证上界，最优性的下界依赖各稿的数学论证。

**核查状态**　除明确引用的外部结果外，新增内容均为本项目的研究稿。尚未在 Lean 中形式化，也未经同行评审。推导与计算仍需独立审查。此仓库不主张已解决完整猜想。

## 复算五柱有限引理

在仓库根目录分别运行以下两条命令。两份程序只使用各自运行环境的标准库。

~~~sh
python -B research/covers/phase_bound.py
node research/check/verify-phases.mjs
~~~

- [Python 计算记录](research/covers/phase_bound.txt)由区段端点间的三柱距离给出上界。
- [逐盘递推说明](research/check/覆盖段有限引理的独立验证.md)与[JavaScript 计算记录](research/check/verify-phases.txt)按从大到小的次序处理各盘。
- 核验时比较 $8r-L$ 的上界。至多一次覆盖为 34，至多两次覆盖为 44，后者若尾段最多用两柱则为 40。探索文件 `segments.py` 已被替代，不能用于验证证明。

## 文献与归属

上游形式化来自 [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)，相应文件附有原许可证与版权声明。四柱结果使用 Thierry Bousch 的 [La quatrième tour de Hanoï](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)。未随仓库分发的本地参考资料见研究记录中的出处说明。
