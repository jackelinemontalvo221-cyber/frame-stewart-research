# 连续分组与停稳的 Lean 复核

2026 年 12 月 21 日。**这是我的推断，不是文献里的原话。** 本目录核验[统一证明](../next/all.md)中的整塔最短路中点分类。使用 [agolkjaoi 的固定版本](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)中真实的盘面、合法移动和全动定义。参见[基础定理的复核](../../2026-12-20/README.md)与[统一稿逐项复审](../next/all-review.md)。

**适用范围。** [Main.ofLeastLength](Main.lean) 从任意合法、同端点整塔转移中长度最小的路径，证明每根辅助柱在最大盘唯一移动时恰持有一段连续盘号，并给出长度范围。这里不预设截取等号、柱底首动顺序、全动最短性或分段编号。原作者的长度定理是上游依赖，本目录给出新的结构证明。[构造](Converse.lean)和[编码唯一性](Unique.lean)同时给出充分性。[中点数](CountAll.lean)涵盖所有柱数。另见[每组的原路径时序](Timing.lean)和[两侧交织的充要判据](Projection.lean)。小盘数也已覆盖，分界以下使用不同判据。

## 如何检查定理的含义

令 $i=p-3$，$n=N$，$t=\ell$。上游的 $\operatorname{start}(i,t)$ 以 $\operatorname{start}(0,t)=t$ 起步，按帕斯卡恒等式递推，即 $\binom{t+i}{i+1}$。最小盘的秩为 0。以下为人工对照，Lean 中直接使用递推。

1. 在 [Main.lean](Main.lean) 查看 `ofLeastLength`。起终柱相异，两端都是常值盘面。最短性对**所有**合法整塔转移量化。盘数假设为 $N\ge\operatorname{start}(i,3)=\binom p2$。`midpoint` 也允许自行指定任一含 $N$ 的闭分段。
2. 返回的分解是原动作表 `left ++ (m,T) :: right`。秩 $m=N-1$ 的盘在左右均未动，左右等长，中点用实际执行左段的盘面定义。
3. [Arranged.Ordered](Arranged.lean) 要求柱索引从 $i$ 到 0，底盘属于该组且为组内最大，每个索引 $j$ 的组长介于 $\operatorname{start}(j,t-1)$ 和 $\operatorname{start}(j,t)$。这里 $j+3$ 才是中文稿公式 (1) 的柱数。
4. [Endpoints.Exact](Endpoints.lean) 要求各组标签两两不同，恰好取遍起、终柱以外的柱子。每组的盘恰为该柱所有盘。令 $h$ 为此前各组总长，$u$ 为本组长度，该组恰为所有秩满足 $h\le d<h+u$ 的盘。

## 文件与前提

盘的 Lean 编号从零起。外盘为秩小于 $u$ 的盘。相应的中文稿盘号为秩加一。$Y$ 是第一组的中点柱。$H$ 是第二组底盘第一次移动，归到后段。$W$ 是保留各组柱底首动起的动作后得到的最短全动路径。

| 文件 | 可直接核对的内容 |
|---|---|
| [Visitor.lean](Visitor.lean) | 在全动路径中移动一枚盘的初始位置，保证所有保留动作合法。最大访客限制与柱底只能动一次 |
| [Shortcut.lean](Shortcut.lean) | 固定已经归齐的大盘，利用两柱同时空出的时刻缩短区间。最大在外盘号严格下降。改变秩以后仍全动，推出切口最大在外盘终将进入 $Y$ |
| [Parity.lean](Parity.lean) | 在每个完整段被迫移动，单步必换侧。若有奇数个完整段且最后仍在外，至少多用一步 |
| [Coverage.lean](Coverage.lean) | 两半的柱对区间按相反次序接合。将原始合法路径中内盘动作用到的柱对，按外盘已经移动的步数，转换成 $W$ 中真正的空柱切口和完整区间 |
| [Insert.lean](Insert.lean) | 给内盘仅插入一步的构造及费用矛盾 |
| [Third.lean](Third.lean) | 第三段从星形覆盖与截取最短性推出全组最终归位。用全动下界取等时每盘至多两步的另一种计费 |
| [Budget.lean](Budget.lean) | 每座初塔的真实盘投影、前后半程下界和费用相加。排除非零最大在外盘，得第四段起切口前停稳 |
| [FirstSplit.lean](FirstSplit.lean)、[Metric.lean](Metric.lean) | 从整塔到两个最短半程，从截取等号获得第一组的实际首动、支撑线取等和删柱后保留真实盘号的投影 |
| [Bridge.lean](Bridge.lean)、[Joining.lean](Joining.lean)、[Lift.lean](Lift.lean) | 重放内盘全动子序列，按原顺序保留外盘动作。把观察区间与重放区间对齐到同一次内盘动作 |
| [Arranged.lean](Arranged.lean)、[Columns.lean](Columns.lean)、[Gather.lean](Gather.lean) | 从初塔的有序分组产生计费所需的柱和盘集合，将停稳结论传回原路径 |
| [Halves.lean](Halves.lean)、[Splice.lean](Splice.lean)、[Terms.lean](Terms.lean)、[Father.lean](Father.lean) | 归齐后才证明内盘半程最短，拼接两端覆盖，恢复父问题的分组与柱对顺序 |
| [Base.lean](Base.lean)、[Induction.lean](Induction.lean) | 三柱与第二段起步，分段和柱数的两层归纳 |
| [Endpoints.lean](Endpoints.lean)、[Main.lean](Main.lean) | 证明每根辅助柱都非空且组与柱一一对应，得到整塔定理 |
| [Converse.lean](Converse.lean)、[Unique.lean](Unique.lean) | 给定柱标签和长度清单，构造真实的整塔最短路径。证明代码与盘面一一对应 |
| [Five.lean](Five.lean)、[CountFive.lean](CountFive.lean)、[Positions.lean](Positions.lean) | 五柱区间、清单总数、将清单计数转为实际盘面计数 |
| [CountAll.lean](CountAll.lean) | 用自然数卷积定义多项式系数，给出任意柱数的计数公式 |
| [Schedule.lean](Schedule.lean)、[Timing.lean](Timing.lean) | 每个组的底盘只动一次，所有更大的盘不用它的柱。原表中过了后组底盘动作不能再动前组的盘（第四段起） |
| [Shuffle.lean](Shuffle.lean) | 倒放真实动作表，两侧在同一中点拼接。得到按组投影长度刻画全部最短路径的充要条件 |
| [Projection.lean](Projection.lean) | 每组投影在精确柱集上重编号后，逐步等于一条真正的最短整塔转移 |
| [Locks.lean](Locks.lean) | 从原整路中后组底盘第一次到最后一次动作，前组始终在其归位柱。五柱 98、120 盘有专门的推论 |
| [ShortCore.lean](ShortCore.lean)、[ShortLower.lean](ShortLower.lean)、[ShortBuild.lean](ShortBuild.lean)、[Short.lean](Short.lean) | 低于分界时的任意中点判据，用反向拆塔证明可达性 |

### 哪些盘面计入总数

[Positions.Midpoint](Positions.lean) 直接取合法整塔最短路径走完前半步数向下取整时的盘面。最大盘仍在起柱。[CountFive.Exactly](CountFive.lean) 的含义是存在来自 $\mathrm{Fin}(k)$ 的单射，其像恰为这些盘面。计数模块与构造模块的参数 $t$ 是正文分段号 $\ell$ 减二。这里的 `count98to120` 固定任意两根不同的起终柱，逐盘给出精确盘面数。一般定理 `CountAll.countBoards` 以 $i+1=p-2$ 个因子的整数卷积系数乘 $(i+1)!$，给出到同一类物理盘面的双射。

### 时序与合法交织

`Timing.half` 对实际最短半程给出分组、盘面和逐步时序。`Schedule.Before` 比较原路径按时间选取的任意两步。较早一步移动后组底盘或更大的盘时，较晚一步不能移动前组盘。`Timed.locks` 在 $\ell\ge4$ 对所有顺序不同的前后组施加这一要求。结合终态，前组在该动作前已全部归位。较低的 $\ell=3$ 不主张这一点。

`Shuffle.characterize` 只给分段、起终柱不同和最大盘秩，左侧为合法最短整路，右侧为存在一个允许的共同中点、两条各组均到位且投影长度取等的合法疏散，以及二者与最大盘一步的精确拼接。两侧方向都是从各自的整塔出发。

重点可从下列两个声明反查前提，命名空间为 `Hanoi.Replay`。

- `Third.ofObserved` 要求外盘初态相符、原路径合法、下一组的起柱星形覆盖、第三段盘数范围，以及 `Parity.Stage`。后者包括 $W$ 合法、全动、在所有起终配置自由的全动路径中最短，外盘初避 $Y$，规定段只有外盘移动，后段内盘避开 $Y$ 且用遍其余柱。结论是每个外盘在末态均位于 $Y$。
- `Budget.settled` 在 `CostWindow` 和 `Arrangement` 下证明所有外盘在 $H$ 已位于 $Y$ 且此后不动。附加输入包括 $p\ge4$，内盘至少 $p-2$ 枚，$t=\ell-3\ge1$，初段依次清空其余各柱，此后 $2^t-1$ 个完整区间，及初始各塔的盘号分割、柱数、长度范围和可以重标柱名的条件。它不假定任何未归位盘的数量界。完整区间可以由 `Coverage.project_pattern` 从内盘的柱对顺序提取。

[Induction.lean](Induction.lean) 的 `Global.rows` 先对仅满足截取等号的半程提供可重放子序列和观察前缀。只有在额外满足最短半程长度时才断言真实盘面的形状。这样使用内层归纳时，无须预先知道内盘投影已最短。`Global.levels` 再从最短半程导出所需的等号。

更强的 `Projection.characterize` 用实际逐组的最短移动列表取代长度条件，要求重标后升回与原表过滤所得动作逐步一致。核对整条路径中持续不动的区间可读 `Locks.allPairs`、`Locks.five98` 和 `Locks.five120`。

### 分界和分界以下

在 $1\le N\le\binom p2$，`Short.criterion` 给出一个盘面恰为某条最短路的中点所需的充要条件。最大盘在起柱，其余盘避开起终柱。令 $f(x)$ 为与盘 $x$ 同柱的最大盘，含最大盘在内的柱底数须为 $\min(N,p-1)$。每个非最大盘的柱底 $d$ 还须满足
$$
 \#\{x<d:f(x)=x\text{ 或 }f(x)\ge d\}+2\le p .
$$
`Short.triangular` 与 `Short.sparse` 分别给出[短段原判据](../short.md)及小盘数时的简化形式。零盘没有最大盘动作。[Classification.classify](Classification.lean) 把第零步的唯一空盘面也列作平凡情形。该总入口按盘面给出任意柱数 $p\ge3$、任意盘数的中点充要判据，无需提供分段号。

### 中点计数在哪些盘数最大

这里用正文的分段号 $\ell\ge3$。记 $s_j(h)=\binom{h+j-3}{j-2}$，$w_j(h)=s_j(h+1)-s_j(h)$。写 $N=s_p(\ell)+x$，$W=w_p(\ell)$，$D=w_p(\ell-1)$，$0\le x\le W$。

[Profile.lean](Profile.lean) 证明带标号中点数关于 $x\mapsto W-x$ 对称，在峰值区间之前严格递增，之后严格递减。峰值区间恰为
$$
 [L,W-L],\qquad L=\min(\lfloor W/2\rfloor,W-D).
$$
[Plateau.lean](Plateau.lean) 证明峰值达到独立选择后面各组所得的上界
$$
 (p-2)!\prod_{j=3}^{p-1}(w_j(\ell-1)+1)
$$
当且仅当 $\ell\ge p-3$。例如五柱第七段 $W=36,D=28$，故恰在 92 至 112 盘时有 96 个带标号中点。这里的取值范围只比较同一段内的盘数。

### 第一组停稳前的其他动作

设 $p\ge4$，$\ell\ge3$，第一组有 $u$ 枚盘。令 $e$ 为从一端开始，直到第一组最后一个动作完成时，较大盘已走的步数。[Early.necessary](Early.lean) 证明在删除第一组归位柱后的柱集上，这些动作按时间至多分成 $r=\ell-2+\mathbf 1_{\{u>s_p(\ell-1)\}}$ 块，每块都至少有一根柱未用。[Advance.upper](Advance.lean) 利用必须覆盖各柱的初段和随后各完整区间，得到只要 $2\le h\le\ell$ 且 $r\le2^{h-2}$，就有
$$
 2e+1\le\Phi_{p-1}(s_{p-1}(h+1)).
$$
这里 $\Phi$ 表示整塔最短长度。[Advance.five](Advance.lean) 在五柱 84 至 120 盘证明统一上界 $e\le160$。更精确的[提前步数](../next/prefix.md)使用数学论证和有限图核对。[整路整数表](../next/count120.md)及[整路数的渐近估计](../next/growth.md)也在本目录形式化范围之外。

## 如何重跑

按[基础核验第 5 节](../../2026-12-20/README.md)取固定提交并用 Lean 4.36.0 编译 `HanoiAllExact`。在本仓库根目录运行下列命令。默认依赖目录为 `local-verify/frame-stewart-lean`。脚本也接受 `--repo` 与 `--bin` 指定上游仓库和 Lean 工具目录。

~~~sh
python -B research/paths/formal/verify.py
# 另用固定版本的 Lean4Lean 逐一复查本地模块
python -B research/paths/formal/verify.py --lean4lean local-verify/lean4lean/.lake/build/bin/lean4lean
~~~

[复核程序](verify.py)在临时目录逐个编译，开启警告作错误。检查各选定声明的公理依赖不超过 `propext`、`Classical.choice`、`Quot.sound`，再用 `leanexport` 导出依赖闭包并用 `leanchecker-paranoid --from-export` 从导出文件重放。[实测输出](verification.txt)列出各个声明，包含不依赖任何公理的情形。默认信任预先生成的上游模块进行编译，重放时另行检查导出内容。

本机另按[上游核验步骤](../../2026-12-20/README.md)从固定源码编译 Lean4Lean，在 Windows 上用 `lean4lean.exe` 检查每个本地模块的新增声明。日志中各行 `checked` 是这一项结果。它使用已导入环境。与此独立，最后一项重放检查选定声明的导出依赖闭包。两项均不替代对题意与定义的人工核对。
