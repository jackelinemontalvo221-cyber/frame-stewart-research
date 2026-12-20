# 最短路径结构的文献补记

2026 年 12 月 20 日。范围为普通全连通、每步移动一枚盘、盘大小互异的汉诺塔。按有序起终柱 $A,B$ 固定、其余柱均带标号、移动序列不同即算不同路径。下文区分期刊论文、预印本、公开代码和数表。检索覆盖 arXiv、作者网页、期刊、OEIS 与相关 GitHub 工程，使用了 geodesics between perfect states、midpoint configurations、critical configurations、demolishing sequences、number of optimal solutions、Frame–Stewart splits 等关键词。检索中未找到某个结论只表示本次未见，不能据此确认首创。

**最相关的四项。** [Bousch 的四柱势函数](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/revespzl.pdf)可以追踪到达中点的路径何时取等。[Behrstock 的四柱数表](https://oeis.org/A143807/internal)提供了完整路径计数的独立基准。[Jörgensen 的预印本](https://arxiv.org/pdf/1204.4411v2#page=7)已明确提出计数问题。[agolkjaoi 的一般柱数证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)给出了可用于分析取等的整塔和全动路径精确值。本仓库的[四柱研究稿](four.md)与[一般柱底研究稿](stability.md)另列推导。

## 1. 先分清五个对象

令整塔有 $N$ 枚盘，在最大盘从 $A$ 移向 $B$ 时，其余 $N-1$ 枚盘的盘面记为 $\mu$。整塔最短转移中，这一步恰好位于正中。

| 量 | 区分标准 | 相关资料 |
|---|---|---|
| 最短长度 $\Phi_p(N)$ | 每条最短路的步数 | [Klavžar、Milutinović、Petr，定理 6.5](https://users.fmf.uni-lj.si/klavzar/preprints/Frame-Stewart.pdf)比较递推值。[一般最优性核验](../2026-12-20/README.md)比较全部合法路径 |
| 递归分割 | 暂存的顶层小盘数，或某种程序选择参数的序列 | [Hinz，Dudeney and Frame-Stewart Numbers](https://www.mathematik.uni-muenchen.de/~hinz/dudeney_frame_stewart.pdf)梳理历史分割。[Parisse，推论 5.4](https://crocodays.grad.hr/proc_ccd3/parisse_final.pdf#page=26)计数三角表中的路径 |
| 中点的栈高表 | 合并相同的一组柱高，可忽略柱名及盘号 | [Jörgensen，第 7–8 页](https://arxiv.org/pdf/1204.4411v2#page=7)的 main distributions |
| 带标号的中点 $\mu$ | 每枚小盘所在的柱都须指定 | [Grosu，预印本第 2 节](https://arxiv.org/pdf/1508.04272#page=4)用到四柱 midpoint configuration |
| 完整最短路 $G_p(N)$ | 每一步的盘号、起柱、终柱相同才视为同一路 | [OEIS A143807](https://oeis.org/A143807/internal)的四柱计数 |

记 $m(\mu)$ 为从 $A$ 出发且恰在最短疏散步数到达 $\mu$ 的路径数。每个这样的前半段都能交换 $A,B$ 后倒放，接到同一中点的任一前半段之后，中间移动最大盘。因此有

$$
\#\text{中点}=\sum_{\mu}1,\qquad
\#\text{镜像对称整路}=\sum_{\mu}m(\mu),\qquad
G_p(N)=\sum_{\mu}m(\mu)^2 .
$$

这里只对可达的最优中点求和。“镜像”仅指时间反转并交换 $A,B$，其余柱逐一固定。这三个式子是按该约定的直接推导。

## 2. 已知的对称性、下界及反例

- **中间一步。** [Korf 与 Felner，IJCAI 2007，第 2 节](https://ijcai.org/proceedings/2007/0374.pdf)给出四柱中间状态与镜像构造，归功于 Bode 与 Hinz（1999）。[Hinz 与 Parisse，2026 年 8 月 6 日在线发表，引理 2](https://doi.org/10.1080/00150517.2026.2671204)写明 $p\ge3$ 的整塔最短路中最大盘只移动一次。两半长度相同，具体动作可以不同。
- **单端与任意端点。** [Park，预印本引理 4 与主定理](https://arxiv.org/pdf/0809.1179#page=5)证明一个端点是整塔时，最大盘依终点至多走一次，并确定整张汉诺塔图的自同构来自柱名置换。[Aumann、Götz、Hinz 与 Petr，2014](https://doi.org/10.37236/4252)讨论任意起终盘面，证明盘数 $N>p(p-2)$ 时存在必须移动最大盘 $p-1$ 次的端点对。这两种端点条件不应混用。
- **四柱真正可用的下界。** [Bousch，2014，定理 2.9、第 3 节及引理 5.1](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/revespzl.pdf)在终点腾空指定两柱时，以下界 $\Psi(E)$ 控制距离，$E$ 是起点其中一柱的盘集。第 5 节的 critical configuration 只要求至少两柱为空。引理 5.1 说明如何由保序删盘的某个下界恰好恢复 $\Psi(E)$，没有给出使真实距离取等的全部终点。[Grosu](https://arxiv.org/pdf/1508.04272#page=4)在证明全动路径公式时按距离阈值定义中点，说明其存在。
- **最短路未必贯穿指定的暂存塔。** [Žerovnik，第 4 节](https://arxiv.org/pdf/1601.04298#page=5)讨论一组最小盘全部停在某一根辅助柱、其余盘仍在起柱的特殊顶点，已提醒不能认定每条最短路都有这样的顶点。给定一条具有某种结构的最短路，或把路径改造成另一条最短路，均不足以枚举原路径。[Bae，定义 4.1 和定理 4.1](https://arxiv.org/pdf/2007.08131#page=6)另以中点上和次大盘同柱的连续大盘数建立条件命题。这里仅记录其选取的参数。
- **中点不决定每盘移动次数。** [Bousch、Hinz、Klavžar、Parisse、Petr、Stockmeyer，2019，命题 1 证明](https://users.fmf.uni-lj.si/klavzar/preprints/letter2DMAA.pdf)中的两条四柱 11 盘疏散达到同一中点。其最小盘分别动 4 次及 6 次，后者镜像拼接成整路时动 12 次。这排除了要求每盘移动次数都是二次幂的分类。
- **对四柱分段措辞的限制。** [Qi，2025，预印本第 15 节](https://arxiv.org/pdf/2511.07501#page=8)用一张图示意四柱递归中的一个三柱阶段。若将图解读为所有最短路都由时间上连续的三个标准递归区段组成，第 4 节的四盘例子已足以否定这个强解释。四柱研究稿的交织定理允许两种投影在时间上相互穿插。

## 3. 近期公开证明可用到哪一步

[固定的 Lean 4.36 工程](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean)同时给出整塔最小值和自由端点全动路径最小值。[HanoiTowerClip，visitor_cut](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L37-L69)直接用到了每根被占柱曾经接待过的最大盘。[same_size](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L263-L271)给出同盘数比较。由这些不等式追踪取等，是本仓库[柱底分类](stability.md)的来源。不能把柱底表或全部中点的分类直接归入外部定理。

原作者另一个仓库在 2026 年 12 月 17 日的 [dd21430](https://github.com/agolkjaoi/five-peg-frame-stewart/commit/dd214300d6fe510b553613f8934b426047422509) 给出静态势证明。[作者说明](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/dd214300d6fe510b553613f8934b426047422509/docs/en/potential-lean.md)按路径的柱对序列分段，最小化修正费用。[phi_drop 与 phi_lower](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/dd214300d6fe510b553613f8934b426047422509/lean/HanoiPotential.lean#L77-L112)表明删去参与移动的最小盘会让势至少下降 $2v$，其中 $v=2^t$。[最终定理文件](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/dd214300d6fe510b553613f8934b426047422509/lean/HanoiPotentialExact.lean)给出两个精确最小值。这里只核对这条分支的源码和说明，前面的[本机编译报告](../2026-12-20/README.md)针对另一个固定版本。

**可追踪的等号。** 设全动路径 $W$ 的盘数为 $j$，在选定的权重处刚好满足 $2vj=|W|+\mathrm{cap}(t+1,p)$。由上述上下界，$2vj=\phi_t(W)$。删去最小盘的序列 $W'$ 仍全动，故

$$
2v(j-1)\le\phi_t(W')\le\phi_t(W)-2v=2v(j-1).
$$

可逐盘重复。这是我的推断，不是文献里的原话。它固定了势降，未固定每枚盘动了多少次，也未保证每次投影都按自身长度取最短。

## 4. 两类更窄的计数

[Parisse，2021 年 6 月稿，第 5 节推论 5.4](https://crocodays.grad.hr/proc_ccd3/parisse_final.pdf#page=26)中的二项式数的是三角表中从 $N$ 沿北或西北方向走到 $1$ 的路径，对应子塔高度选择。它不区分完整盘面序列。

[Jörgensen，2012，预印本第 5、7–8 页](https://arxiv.org/pdf/1204.4411v2#page=5)已讨论非连续栈和计数困难。他给出五柱 8 盘三组无序高度 $(4,2,1),(3,3,1),(3,2,2)$。第 4 页的 tower distribution lemma 没有论证如何在不增加代价的前提下消去任意交织，此处不采用它来证明完备性。较小盘数范围内的逐盘面判据见[本仓库的独立推导](short.md)。

[Bruno Scherrer，2020，项目说明](https://github.com/brunoscherrer/multipegtowerofhanoi/blob/ab6b325c628f6c65131625e399eaa263c2e0230f/README.md)讨论 Stewart 递归算法产生的路径。固定版本 [stewart.py 第 27–53 行](https://github.com/brunoscherrer/multipegtowerofhanoi/blob/ab6b325c628f6c65131625e399eaa263c2e0230f/stewart.py#L27-L53)的 nb_chemins 在 $N<p$ 或 $p=3$ 取 $1$，其他情形计算

$$
 C_p(N)=\sum_{t\in I_p(N)} C_p(t)\, C_{p-1}(N-t)^2,
$$

其中 $I_p(N)$ 是使 $2\Phi_p(t)+\Phi_{p-1}(N-t)$ 最小的全部正分割 $1\le t<N$。[移动程序第 79–82 行](https://github.com/brunoscherrer/multipegtowerofhanoi/blob/ab6b325c628f6c65131625e399eaa263c2e0230f/stewart.py#L79-L82)按一次选出的 $t$ 运行三个子调用。比较其他计数时，需显式说明哪些子调用可独立选择及柱名是否固定。

**本文对严格递归路径的约定。** 固定起终柱，每层可选任一合法辅助柱和任一最优正分割，三个子调用独立选择，各占连续的时间区段。记带柱名路径数为 $R_p(N)$。单盘或三柱时为 $1$，其余情形有

$$
 R_p(N)=(p-2)\sum_{t\in I_p(N)} R_p(t)^2 R_{p-1}(N-t).
$$

证明。最大盘移动时，含最小盘的那根辅助柱恰好载有 $1,\ldots,t$。因此从路径可恢复这根柱和 $t$，再按已知段长恢复三个子调用，无重复计数。三段中分别有两次独立的 $t$ 盘转移和一次 $N-t$ 盘转移。按盘数归纳得到上式。若每层都事先固定唯一暂存柱，就删去外因子 $p-2$。例如四柱 7 盘有 $t=3,4$ 两选，后一个子问题有两个最优分割，此时固定暂存柱但允许两次独立选择的值为 $1+2^2=5$，前述 nb_chemins 的值为 $1+2=3$。这只说明两种递推并不相合。

**四柱四盘手算。** 令 $D$ 含盘 $3$，另一辅助柱为 $C$。疏散长度为 $4$，两个盘各动一次，剩下一枚动两次。因一次盘必须分别成为柱底，盘 $3$ 必为一次盘。记 $iX$ 为盘 $i$ 移至柱 $X$。以盘号递增列出各小盘的柱名。

| 中点 | 全部最短疏散 |
|---|---|
| $CCD$ | $1B,2C,1C,3D$ 或 $1D,2C,1C,3D$ 或 $1B,2C,3D,1C$ |
| $CDD$ | $1C,2B,3D,2D$ |
| $DCD$ | $1B,2C,3D,1D$ |

若盘 $2$ 动两次，盘 $1$ 须独占 $C$，故盘 $2$ 只能先去 $B$，得到第二行。若盘 $1$ 动两次，盘 $2,3$ 分别去 $C,D$。盘 $1$ 最后去 $C$ 时可先暂存 $B$ 或 $D$，后者须在盘 $3$ 动前腾空。盘 $1$ 最后去 $D$ 时只能暂存 $B$。故表已穷尽。再交换 $C,D$，共有 6 个中点、10 条疏散与 $2(3^2+1+1)=22$ 条整路。严格递归路径数为 $2(1^2+2^2)=10$。这里两个 $10$ 对应的集合不同，如 $DCD$ 能镜像延长，却不符合严格分割。

## 5. 已有数据和后续问题

[Jason Behrstock 于 2008 年提交的 OEIS A143807](https://oeis.org/A143807/internal)列出四柱从 1 至 11 盘的完整最短路数。它给计数基准，未给通项或递推。本文检索的资料中，未见与[四柱研究稿第 8–10 节](four.md)等价的完整计数递推。研究稿的数值复核和程序见 [four_count.py](four_count.py)。

按目前检索和推导，后续问题可以具体写成以下三项。

1. **五柱及以上的指定中点。** [柱底表](stability.md)给出某些盘必须在哪些柱上，[小盘数判据](short.md)覆盖首段。越过该范围后，能否对每枚非底盘给出合在一起仍充要的约束？应明确同柱盘号是否允许交错。
2. **完整最短路数。** 对固定 $p\ge5$，如何在不遍历 $p^N$ 个盘面的前提下计算每个中点的 $m(\mu)$ 或直接求平方和？四柱中三柱子问题的唯一性和周期性是关键，多一柱后这两件事均需重新处理。
3. **最短全动路径能否还原。** 整塔截取给出了某些最短全动路径。给定一条自由端点的最短全动路径，何时能补回被删的前缀并成为某条最短整塔路径的一侧？势降相等只是必要的数值信号，还要检查原盘位、先后次序和每一步的可行性。

以上问题是本次研究的候选方向，没有把它们一概归给所引作者。
