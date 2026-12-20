# 多柱汉诺塔的 Frame–Stewart 最优性证明

**Frame–Stewart optimality for the multi-peg Tower of Hanoi**

[中文证明](#zh) · [English proof](#en) · [Lean 源码对照 / Source guide](#source-guide)

**原证明与版本**　本文依据 agolkjaoi 的 [Lean 4 源码（b9e78a1164）](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)，把多柱汉诺塔的最优性论证整理为两份可分别阅读的数学证明。中英文共用章节号、引理号和公式号。第 1–11 节给出完整主证明，第 12 节核对题面，第 13 节给出独立的截取论证。

**改写说明**　将单侧界写成最大值、用同一组指标同时截取窗口两端、把前几段和一般段合并证明，这是我的推断，不是文献里的原话。文稿补出了这些步骤的推导。形式化验证针对 Lean 源码，本文的自然语言论证未经形式化验证。

**Source and scope**　This is a mathematical exposition of [agolkjaoi’s Lean 4 proof at b9e78a1164](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642). The Chinese and English versions are self-contained and share section, lemma and equation numbers. Sections 1–11 prove the main theorem, Section 12 checks the problem statement and Section 13 gives a separate clipping argument.

**Expository changes**　The maximum formulation of the one-sided bound, the simultaneous choice of window endpoints and the unified treatment of the early and general levels are my own derivations. Their proofs are included below. Formal verification applies to the Lean source. The prose reconstruction has not itself been formalized.

## 目录 / Contents

| § | 中文 | English |
|---:|---|---|
| 1 | [命题、规则与证明路线](#zh-1) | [Statement, rules and strategy](#en-1) |
| 2 | [递推值的分段公式](#zh-2) | [The linear pieces of the recurrence](#en-2) |
| 3 | [从整塔构造全动路径](#zh-3) | [Building essential paths from towers](#en-3) |
| 4 | [二进权重与供给引理](#zh-4) | [Dyadic weights and the supply lemma](#en-4) |
| 5 | [动作词与单侧界](#zh-5) | [Move words and one-sided bounds](#en-5) |
| 6 | [窗口及删盘引理](#zh-6) | [Windows and the deletion lemma](#en-6) |
| 7 | [区间与链](#zh-7) | [Intervals and chains](#en-7) |
| 8 | [可拆区间与降秩](#zh-8) | [Splitting an interval and lowering the rank](#en-8) |
| 9 | [不可拆区间与投影](#zh-9) | [Projecting an unsplittable interval](#en-9) |
| 10 | [双重归纳与全动下界](#zh-10) | [Double induction and the essential-path bound](#en-10) |
| 11 | [增盘反证与两个精确值](#zh-11) | [Lifting a saving and proving both minima](#en-11) |
| 12 | [五柱实例与 Lean 命题对照](#zh-12) | [A five-peg example and the Lean statement](#en-12) |
| 13 | [附录　同盘数的截取不等式](#zh-13) | [Appendix. Clipping at the original disk count](#en-13) |

<a name="zh"></a>

## 中文证明

<a name="zh-1"></a>

### 1. 命题、规则与证明路线

**定理（Frame–Stewart 最优性）。** 给定 $p\ge3$ 根柱、$n\ge0$ 枚大小互异的盘，以及两根不同的柱 $s,t$。把整塔从 $s$ 移到 $t$ 的最少步数 $H_p(n)$ 等于下面的递推值 $\Phi_p(n)$。

$$
\begin{aligned}
&\Phi_p(0)=0,\qquad \Phi_p(1)=1,\qquad \Phi_3(n)=2^n-1,\\
&\Phi_p(n)=\min_{1\le u<n}\{2\Phi_p(u)+\Phi_{p-1}(n-u)\}
\quad(p\ge4,\ n\ge2).
\end{aligned}\tag{1}
$$

**规则。** 从小到大给盘编号 $0,\ldots,n-1$。局面是给每枚盘指定一根柱的函数，因为同柱叠放的顺序由大小确定。每步将盘 $d$ 从当前柱 $x$ 移到任一不同柱 $y$，费用为一。合法的充要条件为每个 $i<d$ 都不在 $x,y$。这既保证 $d$ 已露出，也保证目标柱上没有更小的盘。任何路径都可倒放。删去任意一组盘和它们的动作，剩下的动作依然合法。换柱名不影响步数，故 $H_p(n)$ 与具体的 $s,t$ 无关。

**上界。** 零盘用空路径，单盘直接移一步。其余情况先考虑三柱，先把上面 $n-1$ 枚移到中间柱，移动最大盘，再放回小盘。由 $T(0)=0$ 和 $T(n)=2T(n-1)+1$ 得到长度 $2^n-1$ 的路径。四柱以上，选取式 (1) 的一个最小分割。用全部柱把最小的 $u$ 枚暂存到第三柱，在其余 $p-1$ 根柱间移动剩余整塔，再把暂存盘放到目标柱。小盘转移时大盘不会妨碍它们。按盘数归纳得到恰好 $\Phi_p(n)$ 步的路径，故

$$
 H_p(n)\le\Phi_p(n). \tag{2}
$$

**第二个极小量。** 允许任意起终局面，只要求每枚盘至少移动一次，这样的路径叫作**全动路径**。盘可以回到原柱。记其最短长度为 $\Gamma_p(n)$。整塔转移提供了例子，两种极小值均由非负整数的良序性取得。我们将一并证明

$$
 \Gamma_p(n)=
 \begin{cases}
 n,&0\le n<p-1,\\
 (\Phi_p(n)+2p-1)/4,&n\ge p-1.
 \end{cases}\tag{3}
$$

**难点与路线。** 最短路径可能把不同盘组的动作交错，甚至多次移动最大盘。只比较递归分割不能排除这样的路径。第 2–4 节用构造上界准备一族常数和实现它们的例子。第 5–10 节对任意全动路径证明一族斜率为 $2^j$ 的下界。第 11 节证明，若原整塔能节省一步，就会在更大的盘数上违反这族下界。附录另证一条同盘数的比较式，主证明不需要它。

<a name="zh-2"></a>

### 2. 递推值的分段公式

对 $\ell\ge0$，定义分段的起点、宽度和起点费用。上标小于下标的二项式系数取零，空和为零。

$$
 s_p(\ell)=\binom{\ell+p-3}{p-2},\quad
 w_p(\ell)=\binom{\ell+p-3}{p-3},\quad
 c_p(\ell)=\sum_{j=0}^{\ell-1}2^j w_p(j).
$$

由帕斯卡恒等式，$s_p(0)=0$，$s_p(\ell+1)=s_p(\ell)+w_p(\ell)$，且 $w_p(\ell)\ge1$ 随 $\ell$ 不减。故各段从零起覆盖全部非负整数。三柱时三者分别为 $\ell,1,2^\ell-1$。对 $p\ge4,\ell\ge1$，有

$$
\begin{aligned}
s_p(\ell)&=s_p(\ell-1)+s_{p-1}(\ell),\\
w_p(\ell)&=w_p(\ell-1)+w_{p-1}(\ell),\\
c_p(\ell)&=2c_p(\ell-1)+c_{p-1}(\ell).
\end{aligned}\tag{4}
$$

前两式再用帕斯卡恒等式。第三式把第二式乘 $2^j$ 后对 $1\le j<\ell$ 求和，并补上 $w_p(0)=w_{p-1}(0)=1$ 的一项。

**允许空暂存段。** 先证 $\Phi_{p+1}(n)\le\Phi_p(n)$。对 $n$ 强归纳，同时处理所有 $p\ge3$。$n\le1$ 时两值相同。若 $n\ge2,p=3$，在四柱取 $u=1$，费用 $2+2^{n-1}-1\le2^n-1$。若 $p\ge4$，在 $p+1$ 柱沿用 $p$ 柱的最优正分割。两项的盘数都小于 $n$，所以增加一柱后两项费用都不增。这就完成归纳。于是当 $n\ge2$，额外的 $u=0$ 项为 $\Phi_{p-1}(n)\ge\Phi_p(n)$。当 $n=1$，取 $u=0$ 也给出一。允许 $u=0$ 的递推按柱数优先、盘数其次的顺序唯一确定，两种递推给出同一个值。

**引理 1。** 每一段的公式为

$$
 \Phi_p(s_p(\ell)+e)=c_p(\ell)+2^\ell e,\qquad 0\le e\le w_p(\ell). \tag{5}
$$

**证明。** 先构造右端的费用。三柱时 $e=0,1$，直接代入。零级也只有零盘、单盘两种。对 $p\ge4,\ell\ge1$，令 $e_1=\min(e,w_p(\ell-1))$、$e_2=e-e_1$，由 (4) 得 $0\le e_2\le w_{p-1}(\ell)$。取分割

$$
 u=s_p(\ell-1)+e_1,\qquad k=s_{p-1}(\ell)+e_2.
$$

这里 $k\ge1$。先对 $p$ 归纳，同一 $p$ 内再对 $\ell$ 归纳，费用为 $2(c_p(\ell-1)+2^{\ell-1}e_1)+c_{p-1}(\ell)+2^\ell e_2$，正好是所需值。

反过来，对任意盘数 $n$，每个递归方案的费用 $f$ 都满足

$$
 f\ge c_p(\ell)+2^\ell(n-s_p(\ell)). \tag{6}
$$

三柱时从 $\ell$ 盘向右的每个增量至少为 $2^\ell$，向左减去的每个增量至多为 $2^\ell$。任意柱数的零级只需 $f\ge n$，因为构造中每枚盘都要换柱。其余情形仍按 $(p,\ell)$ 归纳。在任意分割 $n=u+k$ 中，对上段用 $(p,\ell-1)$ 的 (6) 乘二，加上下段 $(p-1,\ell)$ 的 (6)，由 (4) 得到 (6)。空方案也可把这两个界分别用于 $u=k=0$。故下界与构造相合，得到 (5)。此处的最小性只涉及递归方案。$\square$

<a name="zh-3"></a>

### 3. 从整塔构造全动路径

**引理 2（疏散与扩展）。** 固定 $q\ge3,u\ge1$。存在一条从 $u-1$ 盘整塔出发的路径，终点同时空出起柱和另一根指定柱，长度 $a$ 满足

$$
 2a+1\le H_q(u). \tag{7}
$$

取一条最短的 $u$ 盘整塔路径。最大盘首动前的严格前缀使其余盘避开该步的两端。最大盘末动后的严格后缀倒放也有这一性质。两段不交，且至少漏掉一步。选较短者，删去最大盘并置换柱名即得 (7)。最大盘不必只动一次，$u=1$ 时两段均可为空。

现有一条 $q-1$ 柱、$h$ 盘、$b$ 步的路径，每枚盘的起终柱不同，且起点有一根空柱 $Q$。加入新柱 $P$ 和 $u$ 枚盘，其中 $u-1$ 枚小于所有旧盘，一枚大于所有旧盘。令 (7) 中疏散的起柱为 $P$，另一根空柱为 $Q$。按以下顺序构造新路径。

1. 旧盘保持原初态。新增小盘按疏散的末态叠放在旧盘上方，避开 $P,Q$。新增最大盘单独放在 $Q$。
2. 将最大盘从 $Q$ 移到空柱 $P$。倒放疏散，在 $P$ 上收拢所有新增小盘。此时其他盘都比它们大。
3. 新增盘留在 $P$，在其余柱上执行原路径。旧盘的动作完全不受阻挡。

每枚盘都换了柱，且 $P$ 在起点为空，故可重复构造。新路径长度至多 $b+1+a\le b+(H_q(u)+1)/2$。$\square$

**引理 3（分组恒等式）。** 固定 $p\ge3,\ell\ge1$。对每个 $3\le q\le p$ 取 $0\le e_q\le w_q(\ell)$，置

$$
 u_q=s_q(\ell)+e_q,\qquad E=\sum_{q=3}^p e_q,\qquad N=s_p(\ell+1)+E.
$$

将 (4) 用在 $\ell+1$，从 $p$ 逐柱展开到三柱，在三柱处使用 $s_3(\ell+1)=s_3(\ell)+1$、$w_3(\ell)=1$ 和 $c_3(\ell+1)=2c_3(\ell)+1$，得

$$
\begin{aligned}
 s_p(\ell+1)&=1+\sum_{q=3}^p s_q(\ell),\\
 w_p(\ell+1)&=\sum_{q=3}^p w_q(\ell),\\
 c_p(\ell+1)&=1+2\sum_{q=3}^p c_q(\ell).
\end{aligned}
$$

因此 $0\le E\le w_p(\ell+1)$。反过来，给定该范围内任一整数 $E$，从 $q=p$ 降到 $3$，每次取剩余量和 $w_q(\ell)$ 中较小者，就能分完。由 (5) 得

$$
 N=1+\sum_{q=3}^p u_q,\qquad
 \Phi_p(N)=1+2\sum_{q=3}^p\Phi_q(u_q). \tag{8}
$$

从两柱一盘的一步转移起，依次用引理 2 加入各组 $u_q$，它们均为正。令 $d_q=\Phi_q(u_q)-H_q(u_q)\ge0$。所得 $N$ 盘全动路径的实际长度 $m$ 满足

$$
\begin{aligned}
 4m&\le 4+2\sum_{q=3}^p (H_q(u_q)+1)\\
 &=2p+2\sum_{q=3}^p\Phi_q(u_q)-2\sum_{q=3}^p d_q\\
 &=\Phi_p(N)+2p-1-2\sum_{q=3}^p d_q.
\end{aligned}\tag{9}
$$

常数 $2p$ 来自初始的一步和 $p-2$ 次扩展。式 (9) 保留了所有可能的节省，尚未假设任何一个 $d_q$ 为零。$\square$

<a name="zh-4"></a>

### 4. 二进权重与供给引理

为使归纳适用于柱的子集，这一节起允许柱数 $a$ 为任意非负整数。零柱上只有零盘局面。定义

$$
 K_0(a)=K_j(0)=0,\qquad
 K_{j+1}(a+1)=K_{j+1}(a)+2K_j(a+1)+a. \tag{10}
$$

这些数非负且随 $a$ 不减，$K_j(1)=0$。**主要下界**是，对所有 $j\ge0$ 和任意 $a$ 柱 $n$ 盘、长度 $m$ 的全动路径，

$$
 2^j n\le m+K_j(a). \tag{11}
$$

先准备一个与此方向相反的存在性结论。对 (10) 按柱数求和得 $K_{j+1}(a)=\binom a2+2\sum_{b=1}^a K_j(b)$。对 $j$ 归纳，并使用 $\sum_{b=1}^a\binom{b+r}{r+2}=\binom{a+r+1}{r+3}$，得到

$$
 K_j(a)=\sum_{r=0}^{j-1}2^r\binom{a+r}{r+2}.
$$

这里的二项式求和式由 $\binom{b+r}{r+2}=\binom{b+r+1}{r+3}-\binom{b+r}{r+3}$ 逐项相消得到。当 $p\ge3$，上式给出 $K_{j+1}(p)-K_j(p)=2^j s_p(j+3)$。另一方面，令 $D_\ell=2^\ell s_p(\ell)-c_p(\ell)$，由定义得 $D_{\ell+1}-D_\ell=2^\ell s_p(\ell+1)$。因 $s_p(2)=p-1,c_p(2)=2p-3$，所以 $D_2=2p-1$。比较初值和相邻差得到

$$
 4K_j(p)+c_p(j+2)+2p-1=2^{j+2}s_p(j+2). \tag{12}
$$

**引理 4（供给）。** 对每个 $a,j$，存在某个 $N$ 和一条 $a$ 柱 $N$ 盘全动路径，其长度 $m$ 满足

$$
 m+K_j(a)\le 2^j N. \tag{13}
$$

**证明。** 当 $a=0,1$ 时取零盘空路径。当 $a=2$，有 $K_j(2)=2^j-1$，取一盘一步。当 $a\ge3$，在第 3 节取 $p=a,\ell=j+1$，所有 $e_q=0$。由 (9)、(12) 和 $N=s_a(j+2)$ 得

$$
 4m\le c_a(j+2)+2a-1=4(2^jN-K_j(a)).
$$

这只用了递归构造的上界。接下来证明 (11) 时可以使用 (13)，没有循环。$\square$

<a name="zh-5"></a>

### 5. 动作词与单侧界

开始对 $j$ 归纳证明 (11)。$j=0$ 时，全动路径至少有 $n$ 步。以下固定 $j$，令 $v=2^j$，假定 (11) 已对这一层的**全部柱数和盘数**成立。固定一组柱 $\mathcal P$，记 $p=|\mathcal P|$。我们要把权重从 $v$ 提高到 $2v$。

**动作词。** 把每一步写成两端的无序柱对，按时间顺序组成词 $W$，每个位置称为一个字母。记空词为 $\varepsilon$，连接为 $AB$，倒序为 $\overleftarrow W$。记 $U\preceq W$ 表示取保序子序列，可以跳过位置。说词在 $S$ 内，指它的每个字母都是 $S$ 的子集。说词避开 $x$，指没有字母含 $x$。只在确实存在相应的合法路径时，才说一个词能由该路径实现。

**单侧界。** 记 $\mathcal E_r$ 为可由 $r$ 盘全动路径实现的词的集合，$\mathcal W(D)$ 为所有在 $D$ 内的词的集合。对 $D\subseteq\mathcal P$ 和词 $W$ 定义

$$
 B_D(W)=\max\left\{vr-|U|\ \middle|
 \begin{array}{l}
 A\in\mathcal W(D),\quad U\preceq AW,\\
 U\in\mathcal E_r
 \end{array}\right\}. \tag{14}
$$

这里对任意有限预备词 $A$、任意 $r\ge0$ 和所有相应路径取最大。预备词中被选中的动作也计入 $|U|$。空路径给出零，归纳假设给出整数上界 $K_j(p)$，故最大值存在。原 Lean 记号 $\mathrm{Limit}(D,W;b)$ 对应 $B_D(W)\le b$。源码容许任意柱集作为字母，但能被真正选作动作的必是二元柱对。只用柱对就足以完成本证明。

有如下三条性质。

1. 若 $X\preceq W$，则 $B_D(X)\le B_D(W)$，因为 $AX\preceq AW$。
2. 若 $E\subseteq D$ 且 $P$ 在 $D$ 内，则 $B_E(PW)\le B_D(W)$。任意在 $E$ 内的预备词 $A$ 都可与 $P$ 合成在 $D$ 内的预备词 $AP$。
3. 若 $D\subseteq S$ 且 $W$ 在 $S$ 内，则

$$
 K_j(|D|)\le B_D(W)\le K_j(|S|). \tag{15}
$$

左侧取引理 4 在 $D$ 上提供的路径，把它的词用作预备词，只选这部分。右侧注意每枚盘都动过，所以它的起柱就是该盘第一次移动的出发柱，起柱和每次落点全在 $S$ 内。重新编号后可用 $|S|$ 柱的归纳假设。$S$ 为空时只可能选取零盘空路径。

**单盘投影。** 一枚盘初在 $x$，顺次扫描 $W$。当前在 $a$ 时，遇到不含 $a$ 的字母，保留该字母且盘不动。遇到 $\{a,b\}$ 时，把盘移到 $b$ 并删去该字母。若末柱为 $y$，留下的词为 $U$，记作 $x:W\longrightarrow U:y$。删除数 $d=|W|-|U|$ 就是这枚盘移动的次数。真正删去路径中最小盘时，其余每步的两端都避开它，故恰是这种投影。

投影可在任意间隙处截成两段，接点柱位一致。也可倒序，从 $y$ 反向扫描得到 $\overleftarrow U$。若 $d=0$，则 $x=y$ 且 $W$ 避开 $x$。首次删除之前的字母避开 $x$，末次删除之后的字母避开 $y$。

**引理 5（单侧投影）。** 给定上述投影，有

$$
 B_D(U)\le B_D(W)-g+d,\qquad
 g=0\quad\text{or}\quad (g=v,\ x\notin D,\ d>0). \tag{16}
$$

**证明。** $g=0$ 时用性质 1。设 $g=v$。任取 $A$ 在 $D$ 内和 $T\preceq AU$，并取一条实现 $T$ 的 $r$ 盘全动路径。把投影盘当作新增的最小盘。它起初在 $D$ 外，故可在 $A$ 中所有选中动作期间静止。然后扫描 $W$，每个被删字母都照投影移动这枚小盘。每个保留字母若入选 $T$，就在此处执行大盘路径的下一步，否则跳过。

每个大盘动作的两端都避开小盘。被跳过的字母不改变小盘的位置，小盘自身的动作也不会被大盘阻挡。合成路径恰有 $|T|+d$ 步，动作词是 $AW$ 的子序列，且 $d>0$ 保证新盘动过。故 $v(r+1)-(|T|+d)\le B_D(W)$，移项再取最大即得 (16)。$\square$

<a name="zh-6"></a>

### 6. 窗口及删盘引理

取 $L,R\subseteq S\subseteq\mathcal P$。$L,R$ 叫作左右接口，表示与相邻区间共用的柱集。对于切口左右的两段 $P,Q$，定义

$$
 b(P,Q)=B_L(P)+B_R(\overleftarrow Q).
$$

**窗口条件。** 对在 $S$ 内的词 $W$ 和整数 $u$，要求存在分解 $W=ABC$。有一根柱属于 $S\setminus L$ 且不出现于 $A$，另一根属于 $S\setminus R$ 且不出现于 $C$。称它们为见证柱，允许相同。另外，中段 $B$ 内的每个切口必须满足下列条件。

- 在间隙处切开，包括两端。每当 $B=PQ$，要求 $b(AP,QC)\le u+1$。
- 穿过字母 $M$ 切开，左右都保留该字母。每当 $B=PMQ$，要求 $b(APM,MQC)\le u$。

若 $B$ 为空，只需查一个间隙。若 $L,R$ 都是 $S$ 的真子集且 $b(W,W)\le u$，可取 $A=C=\varepsilon,B=W$。每个切口的两侧都是整词的子序列，故满足两类要求。倒序并交换接口也保持窗口条件。

**引理 6（删盘后重选窗口）。** 设 $W=ABC$ 满足上述条件，给定投影 $x:W\longrightarrow U:y$，共删 $d$ 个位置。各取 $g,h\in\{0,v\}$，满足

- 若 $g=v$，则 $x\in S\setminus L$，且 $AB$ 中有删除。
- 若 $h=v$，则 $y\in S\setminus R$，且 $BC$ 中有删除。

则 $U$ 对相同的 $S,L,R$ 满足窗口条件，新参数为

$$
 u'=u-g-h+d. \tag{17}
$$

**证明。** 原词位置为 $1,\ldots,|W|$，删去位置集为 $J$。间隙 $i$ 表示前 $i$ 个字母之后的位置。令 $a=|A|$，$b_0=|AB|$，用 $\pi(i)$ 表示前 $i$ 个位置中保留的个数。设

$$
 \alpha=\begin{cases}a&g=0,\\ \max(a,\min J)&g=v,\end{cases}
 \qquad
 \beta=\begin{cases}b_0&h=0,\\ \min(b_0,\max J-1)&h=v.\end{cases}
$$

只在对应参数为 $v$ 时取极值。引理假设保证 $\alpha,\beta\in[a,b_0]$。若 $\alpha=a$，左侧前缀仍避开原左见证柱。若 $\alpha>a$，它停在首次删除之后，因此所有留下的前缀字母都避开 $x\in S\setminus L$。故可用 $x$ 作新见证柱。同理，若 $\beta=b_0$ 可保留右见证柱。若 $\beta<b_0$，右侧后缀从最后一次删除处开始，留下的字母都避开 $y\in S\setminus R$。

若 $\alpha\le\beta$，以 $\pi(\alpha),\pi(\beta)$ 为新窗口的两个端点。每个新间隙都是某个 $i\in[\alpha,\beta]$ 的像，因为 $\pi$ 每次增加零或一。原切口左侧在 $g=v$ 时含首次删除，右侧在 $h=v$ 时含末次删除。对左侧正向、右侧反向各用 (16)。删除总数恰为 $d$，故新间隙界为 $u+1-g-h+d=u'+1$。新窗口内的每个字母来自某个未删位置 $\alpha<j\le\beta$。穿过它切开时，两边共有的字母未删，故删除总数仍为 $d$。两侧同样满足扣减条件，从旧界 $u$ 得到新界 $u'$。

若 $\alpha>\beta$，必有 $\alpha>a,\beta<b_0$，因而 $g=h=v$ 且 $\min J>\max J-1$。所以 $J=\{j\}$，$j=\alpha=\beta+1$，且 $a<j\le b_0$。两端投影后重合，新窗口只有一个间隙。原来穿过 $j$ 的切口两侧各含同一次删除。两次用 (16) 得

$$
 u-g-h+2=(u-g-h+1)+1=u'+1.
$$

这正是新间隙允许的界。两类切口相差的一单位在这里不可省略。$\square$

<a name="zh-7"></a>

### 7. 区间与链

仍固定第 $j$ 层的假设。对柱集 $S$，置 $s=|S|$，定义

$$
 \mu(S)=K_j(s),\qquad \lambda(S)=K_{j+1}(s).
$$

**区间。** 一个区间由 $S,L,R,W,u$ 组成，满足第 6 节的窗口条件，另要求 $s=1$ 时 $u\ge0$。见证柱的存在保证 $S$ 非空，$L,R$ 都是其真子集。区间的秩与费用为

$$
 k(S)=3^s,\qquad c(S,u)=\lambda(S)-2\mu(S)+u
 =K_{j+1}(s-1)+(s-1)+u. \tag{18}
$$

末项来自 (10)。费用和参数在整数中计算，不作非负截断。

**链。** 区间依次排列，相邻接口必须一致。单区间是链，记 $(L,R,W;k,c)$ 为两端接口、连接词、总秩和总费用。拼接规则为

$$
 (L,D,A;k_1,c_1)+(D,R,B;k_2,c_2)
 \longmapsto (L,R,AB;k_1+k_2,c_1+c_2-\lambda(D)). \tag{19}
$$

所以每个内部接口恰扣一次，括号顺序无关。两端接口都为空时称为闭链。倒序并交换接口保持费用和秩。

**延伸。** 若链的右接口为 $R$，则可追加任何在 $R$ 内的词 $P$，同时把右接口缩为任意 $E\subseteq R$，费用和秩不变。把 $P$ 并入末段分解的 $C$。旧右见证柱不在 $R$ 内，故也避开 $CP$。每个切口右侧倒读时增加的前缀 $\overleftarrow P$ 可按第 5 节性质 2 并入预备词。左侧不变，故新窗口成立。倒序执行此操作再倒回来即得左延伸。

**引理 7（空词）。** 词为空的链费用至少为 $\lambda(R)$。对一个区间，唯一间隙给出 $u+1\ge0$。若 $s\ge2$，则 $(s-1)+u\ge0$。若 $s=1$，另加的条件保证 $u\ge0$。利用 (18)、$|R|\le s-1$ 及常数对柱数的单调性即得结论。拼接为空词时两侧都为空词，故下界为 $\lambda(D)+\lambda(R)-\lambda(D)=\lambda(R)$。特别地，空词闭链的费用非负。$\square$

<a name="zh-8"></a>

### 8. 可拆区间与降秩

**可拆条件。** 区间存在分解 $W=AC$ 和两根**不同**的柱 $x\in S\setminus L$、$y\in S\setminus R$，其中 $A$ 避开 $x$，$C$ 避开 $y$，且

$$
 a=B_L(A),\qquad b=B_R(\overleftarrow C),\qquad a+b\le u+1.
$$

这个切口不必落在原窗口中。

**引理 8。** 如果一条闭链含有可拆区间，则同一个词有一条秩严格更低、费用不增的闭链。

**证明。** 写全词为 $PWQ$，其中 $P,Q$ 是该区间左右的链词，相应秩和费用为 $(k_P,c_P),(k_Q,c_Q)$。若一侧不存在，规定其秩、费用为零，该处外接口为空。令

$$
 E=S\setminus\{x\},\qquad F=S\setminus\{y\},\qquad I=E\cap F.
$$

有 $L\subseteq E,R\subseteq F$，$A,C$ 分别在 $E,F$ 内，$y\in E\setminus I,x\in F\setminus I$。先构造词为 $PA$、从空接口到 $I$ 的链，使得

$$
 k_{\mathrm{left}}\le k_P+3^{s-1},\qquad
 c_{\mathrm{left}}\le c_P+\lambda(E)-\mu(E)+a-\lambda(L). \tag{20}
$$

- 若 $L\subsetneq E$，由 (15) 有 $B_I(\overleftarrow A)\le\mu(E)$。在 $E$ 上新建一个左右接口为 $L,I$ 的区间，取整个 $A$ 作中段，参数 $a+\mu(E)$。两端真子集保证有见证柱，参数非负，第 6 节的整词判据保证窗口成立。由 (18) 计算费用，再按 (19) 接到左侧链，得到 (20)。若左侧不存在，直接使用新区间，因 $\lambda(\varnothing)=0$，公式不变。
- 若 $L=E$，左侧链必存在，因为 $y\in E$。此时新建区间会缺少左见证柱。改用第 7 节的延伸，把 $A$ 接入左侧链，并把它的右接口缩为 $I$。秩和费用均不变。由 (15)，$a\ge\mu(E)$，所以 (20) 仍成立。

将右侧链倒序，对 $\overleftarrow C$ 作上述构造，外接口为 $R$，柱集为 $F$。再倒回来得到从 $I$ 到空接口、词为 $CQ$ 的链，且

$$
 k_{\mathrm{right}}\le k_Q+3^{s-1},\qquad
 c_{\mathrm{right}}\le c_Q+\lambda(F)-\mu(F)+b-\lambda(R). \tag{21}
$$

在 $I$ 处拼接。新秩至多为 $k_P+2\cdot3^{s-1}+k_Q$，严格小于旧秩 $k_P+3^s+k_Q$。因 $|I|=s-2$，两次用 (10) 得

$$
\begin{aligned}
 2(K_{j+1}(s-1)-K_j(s-1))-K_{j+1}(s-2)
 &=K_{j+1}(s-1)+s-2\\
 &=K_{j+1}(s)-2K_j(s)-1.
\end{aligned}
$$

故 (20)、(21) 的费用上界相加再减 $\lambda(I)$，得到的新费用至多为

$$
 c_P+c_Q-\lambda(L)-\lambda(R)+c(S,u)+(a+b-u-1).
$$

末项非正，其余各项正好是旧闭链的费用。改变相邻段的接口在这里是允许的，因为我们保留了整条闭链的词和两端的空接口。$\square$

<a name="zh-9"></a>

### 9. 不可拆区间与投影

给定一段投影 $x:W\longrightarrow U:y$ 和左右接口 $L,R$。令 $d=|W|-|U|$，定义

$$
 \rho=v\mathbf 1_{\{x\in L\}},\qquad
 \sigma=v\mathbf 1_{\{y\in R\}}.
$$

**引理 9。** 若原区间不可拆，投影后可以保持 $S,L,R$ 不变，得到词为 $U$ 的区间。设旧、新费用分别为 $c,c'$，则

$$
 z=c-c'+d\ge|\rho-\sigma|,\qquad
 d>0\ \Longrightarrow\ z\ge 2v-\rho-\sigma. \tag{22}
$$

**证明。** 固定原窗口 $W=ABC$。

若 $d=0$，盘静止在 $x=y$，全词避开它。此时 $\rho=\sigma$。事实上，若 $x\notin L$ 且 $x\in R$，则 $x\in S$，取右见证柱 $z_0\in S\setminus R$，它必不同于 $x$。于是 $AB$ 避开 $x$，$C$ 避开 $z_0$，而窗口末间隙给出 $b(AB,C)\le u+1$，故可拆。若 $x\in L$ 且 $x\notin R$，则取左见证柱与 $x$，用首间隙的 $b(A,BC)\le u+1$ 即可拆。两者都矛盾。因此原区间不变就满足 (22)，即使静止柱在 $S$ 外也成立。

若 $d>0$，首次与末次删除表明 $x,y\in S$，且 $s\ge2$。取 $g=v-\rho,h=v-\sigma$。若 $g=v$，则 $x\notin L$。假如 $AB$ 中没有删除，扫描完 $AB$ 时盘仍在 $x$，并且 $AB$ 避开 $x$。取右见证柱 $z_0$。若 $z_0=x$，则 $C$ 也避开 $x$，不可能有删除。若 $z_0\ne x$，就在 $AB$ 后用末间隙拆分。两种可能都被排除，所以 $AB$ 中有删除。倒读 $W$ 时左右交换，盘从 $y$ 出发，故 $h=v$ 时 $BC$ 中有删除。

可用引理 6 取 $u'=u-g-h+d$。因 $s\ge2$ 无单柱附加条件。由 (18) 得

$$
 z=u-u'+d=g+h=2v-\rho-\sigma\ge|\rho-\sigma|,
$$

最后一步用 $0\le\rho,\sigma\le v$。$\square$

**引理 10（沿链合并）。** 若链中每个区间都不可拆，则投影后得到一条同秩、同外接口的新链，且整链满足 (22)。

在原区间分界处分割轨迹，逐段用引理 9。两段在接口 $D$ 相接，盘在接点占柱 $w$ 时，令 $\tau=v\mathbf 1_{\{w\in D\}}$。投影前后拼接都扣同一 $\lambda(D)$，删除数又相加，故 $z=z_1+z_2$。于是

$$
 z\ge|\rho-\tau|+|\tau-\sigma|\ge|\rho-\sigma|.
$$

左段有删除时，$z\ge(2v-\rho-\tau)+(\tau-\sigma)=2v-\rho-\sigma$。若左段无删除但右段有，则 $z\ge(\tau-\rho)+(2v-\tau-\sigma)=2v-\rho-\sigma$。反复拼接即得结论。特别地，闭链有 $\rho=\sigma=0$，只要整条轨迹删去过一步，就有

$$
 (|W|+c)-(|U|+c')\ge 2v. \tag{23}
$$

不需要这枚盘在每个区间中都移动。$\square$

<a name="zh-10"></a>

### 10. 双重归纳与全动下界

**引理 11（闭链界）。** 在第 5 节的归纳假设下，若 $W$ 是一条 $n$ 盘全动路径的动作词，且它有一条总秩为 $k$、费用为 $c$ 的闭链，则

$$
 2vn\le |W|+c. \tag{24}
$$

**证明。** 对 $(n,k)$ 按字典序归纳，先比较盘数，盘数相同时再比较秩。两者都是自然数，且断言对任意符合条件的词和链同时成立。

- $n=0$ 时没有动作，$W=\varepsilon$。引理 7 给出 $c\ge0$。
- 若有可拆区间，引理 8 给出同一 $W$ 的新闭链，秩 $k'<k$ 且费用 $c'\le c$。对 $(n,k')$ 使用归纳假设得 $2vn\le|W|+c'\le|W|+c$。
- 余下情形 $n>0$ 且无可拆区间。删去最小盘。其余盘的路径仍合法且全动，词为 $U$。最小盘动过，所以 $|U|<|W|$。由引理 10 和 (23) 得到 $U$ 的闭链。对 $n-1$ 盘用归纳假设，得到

$$
 2vn=2v(n-1)+2v\le |U|+c'+2v\le |W|+c.
$$

所有分支都严格减小归纳参数，故 (24) 成立。$\square$

**建立初始闭链。** $n=0$ 时 (11) 直接成立。若有 $n>0$ 盘的路径，则 $p>0$。取 $S=\mathcal P$，两侧接口都为空。由 (15)，$B_\varnothing(W)$ 和 $B_\varnothing(\overleftarrow W)$ 都至多为 $K_j(p)$。取 $u=2K_j(p)$，中段为全词，两端外侧词均空。任取一柱同时作两侧见证柱，第 6 节的整词判据给出一个区间，单柱时也满足 $u\ge0$。

此单段闭链的费用由 (18) 恰为 $K_{j+1}(p)$。代入 (24)，用 $|W|=m$，得到

$$
 2^{j+1}n\le m+K_{j+1}(p).
$$

这完成了从 $j$ 到 $j+1$ 的归纳，也就证明了所有柱数上的 (11)。式 (18) 用到的 $K_{j+1}$ 只是 (10) 定义的数。直到这一步才证明它给出有效的下界。

<a name="zh-11"></a>

### 11. 增盘反证与两个精确值

回到 $p\ge3$。先固定任意 $N\ge p-1=s_p(2)$。取唯一的 $j\ge0$ 使 $s_p(j+2)\le N<s_p(j+3)$，写 $N=s_p(j+2)+E$。由 (11)、(12)、(5)，每条 $N$ 盘全动路径的长度 $m$ 都满足

$$
\begin{aligned}
 4m&\ge 2^{j+2}N-4K_j(p)\\
    &=c_p(j+2)+2^{j+2}E+2p-1\\
    &=\Phi_p(N)+2p-1.
\end{aligned}\tag{25}
$$

**整塔最优性。** 给定原盘数 $n\ge1$，写成 $n=s_p(\ell)+e$，其中 $\ell\ge1$，$0\le e<w_p(\ell)$。在引理 3 中令 $e_p=e$，其余 $e_q=0$。这样 $u_p=n$，构造的全动路径使用

$$
 N=s_p(\ell+1)+e=n+w_p(\ell)>n,\qquad N\ge p-1.
$$

对这条路径同时使用 (25) 和 (9)，得到

$$
 \Phi_p(N)+2p-1\le4m
 \le\Phi_p(N)+2p-1-2\sum_{q=3}^p d_q.
$$

每个 $d_q$ 都非负，故全为零。特别地 $d_p=\Phi_p(n)-H_p(n)=0$。若原问题能省一步，则上式右端至少比左端小二。这里没有假设较大盘数的整塔最优性，用到的只是对任意全动路径独立证明的 (25)。零盘时空路径最优。结合 (2)，定理得证。$\square$

**全动路径的精确值。** 对最初任取的 $N\ge p-1$，取 $\ell=j+1$，把 $E$ 按引理 3 分给各个 $e_q$。式 (9) 构造的路径满足 $4m\le\Phi_p(N)+2p-1$，由 (25) 必取等号。这也证明分子能被四整除。若 $0\le N<p-1$，把每枚盘单独放在一根柱上。按任意顺序把尚未移动的盘各移一次，每次选一根当前的空柱作目标。每步又腾出一根柱，故恰好 $N$ 步可行，且全动至少需要 $N$ 步。这就证明了 (3)。$\square$

<a name="zh-12"></a>

### 12. 五柱实例与 Lean 命题对照

**算例。** 取 $p=5,n=122$。有 $s_5(8)=\binom{10}{3}=120$，$w_5(8)=45$，故 $\ell=8,e=2$。式 (5) 给出 $c_5(8)=7423$ 和 $\Phi_5(122)=7423+2\cdot256=7935$。保留这个偏移量并升一级。

$$
\begin{aligned}
 (u_3,u_4,u_5)&=(8,36,122),\qquad N=1+8+36+122=167,\\
 \Phi_5(167)&=1+2(255+1793+7935)=19967,\\
 4m&\ge 4(2^7\cdot167-K_7(5))=4(21376-16382)=19976.
\end{aligned}
$$

所以 $\Gamma_5(167)=4994$。假如 $H_5(122)\le7934$，式 (9) 就会给出 $4m\le19967+9-2=19974$，违反上式。矛盾来自**同一条** 167 盘全动路径的两个界。

**与 Lean 题面的对应。** 需要核对三个对象。

1. **步与路径。** 若相邻局面 $X,Y$ 满足 `LegalMove`，取唯一换柱的盘 $d$，则动作 $(d,Y(d))$ 合法。更新 $X$ 后在 $d$ 处得到 $Y(d)$，其余位置不变，所以结果就是 $Y$。反之，合法列表动作使恰好一枚盘换柱且满足两端无小盘的条件。对 $m$ 归纳，长度为零时两端相同。正长度时取出第一步，对剩余部分归纳，再接回第一步。这就在 $m+1$ 个局面的序列与 $m$ 步的合法列表之间双向转换，起终点和步数保持不变。第 5 节的无序柱对词只用作辅助记录。
2. **递推。** 题面在 $n=k+2$ 时用 $i=0,\ldots,k$ 枚举 $u=i+1$，余下 $k+1-i=n-u$ 枚，恰好遍历 (1) 的全部正分割。第 2 节证明容许 $u=0$ 也不改变数值。三柱、零盘和单盘的初值相同。
3. **最小元。** 令 $\mathcal T$ 为上述局面序列从整塔 $s$ 到整塔 $t$ 的所有步数所成的集合。第 1 节给出 $\Phi_p(n)\in\mathcal T$。由第 11 节，每个 $m\in\mathcal T$ 满足 $m\ge H_p(n)=\Phi_p(n)$。这两句正是 `IsLeast` 所要求的两部分。题面只取 $n\ge1$，两句对 $n=0$ 也成立。

**源码里的下标与取整。** 源码用 $i=p-3$，用 `cap` 表示 $K$。在 `cell_bound` 中，盘数写成 $s_p(t+3)+e$，即 (25) 的 $j=t+1$。自然数除法向下取整，因此它的下界为

$$
 \left\lfloor\frac{\Phi_p(N)+2i+8}{4}\right\rfloor
 =\left\lceil\frac{\Phi_p(N)+2p-1}{4}\right\rceil .
$$

这是因为两个分子相差三。源码另行处理靠前的各段。这里用 (12) 涵盖 $j=0$，并在 (9) 中同时记录各组的节省量，使第 11 节对所有正盘数使用同一个论证。

<a name="zh-13"></a>

### 13. 附录　同盘数的截取不等式

下面直接从整塔路径得出

$$
 4\Gamma_p(n)\le H_p(n)+2p-1,\qquad p\ge3,\ n\ge0. \tag{26}
$$

它与 (25) 联用，在 $n\ge p-1$ 时也可推出 $\Phi_p(n)\le H_p(n)$。以下对 (26) 的证明独立于第 11 节。

**截取引理。** 记 $G_p(n)=H_p(n)$ 对 $p\ge3$ 成立，另定义辅助量 $G_2(n)=1$。若词 $W$ 含有一条从整塔出发的 $n$ 盘全动路径的词作为子序列，则有一条起终点自由的 $n$ 盘全动路径，其词 $V\preceq W$ 满足

$$
 4|V|+G_p(n)\le 4|W|+2p-3. \tag{27}
$$

**证明。** 对柱数归纳。两柱时取已给路径即可。此时 $n\le1$，因为移动任一非最小盘都要求至少一枚小盘同时避开仅有的两根柱。对 $p\ge3,n\le1$，取已给路径也足够，因 $H_p(n)\le1$。以下设 $p\ge3,n\ge2$。把已给路径截到最大盘从起柱 $P$ 首次移往 $X$ 的那一步，含该步，记截出的路径为 $U$。所有小盘在此前必须离开 $P$，故 $U$ 全动，且 $|U|\le|W|$。这里也用路径符号表示其词。

**选出一根可删的柱。** 在 $U$ 的末步之前，考察当时被占用且不同于 $P$ 的各柱 $Y$。至少有一根，且不含 $X$。对每根 $Y$，记从初态至此刻来过它的最大盘号为 $d_Y$。选使 $d_Y$ 最小的柱 $L$，令 $d=d_L$，$r=d+1$，$k=n-r$。最大盘一直在 $P$，故 $k\ge1$。把 $0,\ldots,d$ 叫小盘组，其余叫大盘组。整个 $U$ 中大盘组都避开 $L$，末步也只用 $P,X$。

写 $U=AB$，其中 $A$ 是盘 $d$ 首动前的严格前缀。盘 $d$ 仍在起柱时大盘都被压住，故 $A$ 只移动编号小于 $d$ 的盘。我们断言每枚小盘在 $B$ 内都动过。盘 $d$ 在 $B$ 的第一步移动。对于 $i<d$，令 $Y$ 是 $U$ 末步前盘 $i$ 所在的柱。由 $d_Y\ge d$，有一枚编号至少为 $d$ 的盘曾到过 $Y$。它原在 $P$，只能在 $B$ 内到达 $Y$。到达时 $i$ 必避开 $Y$，随后又在 $Y$，所以 $i$ 也在 $B$ 内移动过。

只保留小盘组，执行 $A$ 和盘 $d$ 的首动。然后倒放 $A$，并在倒放时互换该步的两根柱名。首动前所有更小盘都避开这两根柱，故交换柱名恰使倒放的起点与当前局面相同。终点是转移后的整塔，因而

$$
 H_p(r)\le2|A|+1. \tag{28}
$$

**投影与插回。** 只保留大盘组得到路径 $D$。它从整塔出发，全动，且不用 $L$。删去这根柱，用少一柱的 (27) 取得一条全动路径，词为 $V'\preceq D$，满足

$$
 4|V'|+G_{p-1}(k)\le4|D|+2p-5.
$$

$D$ 的动作全在 $B$ 内。保留 $B$ 的小盘初态及全部小盘动作，大盘改从新路径的初态出发。在 $V'\preceq D$ 选中的时刻照新路径移动大盘，跳过其余的大盘动作。小盘不受大盘阻挡，所以每个时刻的小盘位置与原来一致。新大盘动作与原动作使用相同的无序柱对，故小盘仍避开两端。大盘之间的合法性由新路径保证。所得路径全动，词 $V\preceq B\preceq W$，且

$$
 |V|=|U|-|A|-|D|+|V'|.
$$

把 $r$ 枚小盘暂存到一根辅助柱，在其余柱上转移 $k$ 枚大盘，再放回小盘，得 $H_p(n)\le2H_p(r)+G_{p-1}(k)$。当 $p=3$ 时，$D$ 是两柱全动路径，迫使 $k=1$，中间一步的费用恰为 $G_2(1)=1$。合并上述各式和 (28)，

$$
\begin{aligned}
 4|V|+H_p(n)
 &\le4|U|-4|A|-4|D|+4|V'|+2H_p(r)+G_{p-1}(k)\\
 &\le4|U|+2+(2p-5)\le4|W|+2p-3.
\end{aligned}
$$

归纳完成，(27) 得证。$\square$

**推出 (26)。** 零盘情形直接成立。对 $n\ge1$，在引理 2 的疏散路径下方放入最大盘，疏散后将它移到另一根空柱。所得路径从整塔出发，每枚盘都动过，词 $W$ 满足 $2|W|\le H_p(n)+1$。由 (27)，

$$
 4\Gamma_p(n)+H_p(n)\le4|V|+H_p(n)
 \le4|W|+2p-3\le2H_p(n)+2p-1.
$$

减去 $H_p(n)$ 即得 (26)。$\square$

<a name="en"></a>

## English proof

<a name="en-1"></a>

### 1. Statement, rules and strategy

**Theorem (Frame–Stewart optimality).** Fix $p\ge3$ pegs, $n\ge0$ disks of distinct sizes and two different pegs $s,t$. The minimum number $H_p(n)$ of moves to transfer the full tower from $s$ to $t$ equals the recurrence value $\Phi_p(n)$ defined below.

$$
\begin{aligned}
&\Phi_p(0)=0,\qquad \Phi_p(1)=1,\qquad \Phi_3(n)=2^n-1,\\
&\Phi_p(n)=\min_{1\le u<n}\{2\Phi_p(u)+\Phi_{p-1}(n-u)\}
\quad(p\ge4,\ n\ge2).
\end{aligned}\tag{1}
$$

**Rules.** Number the disks $0,\ldots,n-1$ in increasing order of size. A configuration assigns one peg to each disk, since size determines the order on each peg. A move costs one and takes disk $d$ from its current peg $x$ to any different peg $y$. It is legal exactly when every $i<d$ avoids both $x$ and $y$. This exposes $d$ and excludes smaller disks from the destination. Paths can be reversed. Deleting any disks and their moves preserves legality. Relabeling the pegs preserves length, so $H_p(n)$ is independent of the particular pair $s,t$.

**Upper bound.** Use the empty path for zero disks and one move for a single disk. For the remaining cases on three pegs, move the top $n-1$ disks to the intermediate peg, move the largest disk, then restore the smaller ones. The count $T(0)=0$, $T(n)=2T(n-1)+1$ gives a path of length $2^n-1$. With at least four pegs, choose a minimizing split in (1). Park the smallest $u$ disks on a third peg using all pegs, transfer the remaining tower on the other $p-1$ pegs, then restore the parked tower on the target. Larger disks do not obstruct the smaller ones. Induction on disk count gives a path of exactly $\Phi_p(n)$ moves. Hence

$$
 H_p(n)\le\Phi_p(n). \tag{2}
$$

**A second minimum.** An **essential path** has arbitrary endpoints and moves every disk at least once. A disk may return to its initial peg. Write $\Gamma_p(n)$ for the minimum length. Tower transfers give examples, so both minima exist by well-ordering of the nonnegative integers. We shall also prove

$$
 \Gamma_p(n)=
 \begin{cases}
 n,&0\le n<p-1,\\
 (\Phi_p(n)+2p-1)/4,&n\ge p-1.
 \end{cases}\tag{3}
$$

**The obstacle and the route.** An arbitrary shortest path might interleave groups or move the largest disk repeatedly. Comparing recursive splits alone cannot rule this out. Sections 2–4 use the construction to prepare a family of constants and witnesses. Sections 5–10 prove lower bounds of slopes $2^j$ for every essential path. Section 11 shows that a saving of even one move on the original tower would violate one of these bounds at a larger disk count. The appendix proves a separate comparison at the original size, unused in the main argument.

<a name="en-2"></a>

### 2. The linear pieces of the recurrence

For $\ell\ge0$, define the start, width and initial value of a piece. A binomial coefficient with upper index smaller than the lower one is zero, as is an empty sum.

$$
 s_p(\ell)=\binom{\ell+p-3}{p-2},\quad
 w_p(\ell)=\binom{\ell+p-3}{p-3},\quad
 c_p(\ell)=\sum_{j=0}^{\ell-1}2^j w_p(j).
$$

Pascal's identity gives $s_p(0)=0$, $s_p(\ell+1)=s_p(\ell)+w_p(\ell)$, and the widths $w_p(\ell)\ge1$ are nondecreasing in $\ell$. These pieces cover all nonnegative integers. For three pegs the three quantities are $\ell,1,2^\ell-1$. For $p\ge4,\ell\ge1$,

$$
\begin{aligned}
s_p(\ell)&=s_p(\ell-1)+s_{p-1}(\ell),\\
w_p(\ell)&=w_p(\ell-1)+w_{p-1}(\ell),\\
c_p(\ell)&=2c_p(\ell-1)+c_{p-1}(\ell).
\end{aligned}\tag{4}
$$

The first two identities again follow from Pascal's identity. For the third, apply the second at $j$, multiply by $2^j$, sum for $1\le j<\ell$, and include the term $w_p(0)=w_{p-1}(0)=1$.

**Allowing an empty parked block.** First prove $\Phi_{p+1}(n)\le\Phi_p(n)$ by strong induction on $n$ simultaneously for all $p\ge3$. The values agree when $n\le1$. For $n\ge2,p=3$, take $u=1$ on four pegs at cost $2+2^{n-1}-1\le2^n-1$. For $p\ge4$, reuse a minimizing positive split for $p$ pegs on $p+1$ pegs. Both disk counts are smaller than $n$, so neither cost increases by induction. Thus for $n\ge2$ the extra candidate $u=0$ costs $\Phi_{p-1}(n)\ge\Phi_p(n)$. At $n=1$ the choice $u=0$ gives one. The recurrence allowing zero determines its values uniquely by induction first on pegs and then on disks, so both conventions agree.

**Lemma 1.** On each piece we have

$$
 \Phi_p(s_p(\ell)+e)=c_p(\ell)+2^\ell e,\qquad 0\le e\le w_p(\ell). \tag{5}
$$

**Proof.** First attain the right-hand side. On three pegs $e=0,1$ and direct substitution suffices. Level zero also consists only of zero and one disk. For $p\ge4,\ell\ge1$, take $e_1=\min(e,w_p(\ell-1))$ and $e_2=e-e_1$. By (4), $0\le e_2\le w_{p-1}(\ell)$. Split into

$$
 u=s_p(\ell-1)+e_1,\qquad k=s_{p-1}(\ell)+e_2.
$$

Here $k\ge1$. By induction on $p$ and, for fixed $p$, on $\ell$, the cost is $2(c_p(\ell-1)+2^{\ell-1}e_1)+c_{p-1}(\ell)+2^\ell e_2$, the required value.

Conversely, at every disk count $n$, the cost $f$ of every recursive plan satisfies

$$
 f\ge c_p(\ell)+2^\ell(n-s_p(\ell)). \tag{6}
$$

On three pegs, every increment to the right of $\ell$ is at least $2^\ell$ and every increment subtracted to its left is at most $2^\ell$. At level zero we only need $f\ge n$, since every disk changes pegs in a tower transfer. For the remaining cases induct again on $(p,\ell)$. For any split $n=u+k$, double (6) at $(p,\ell-1)$ for the top block and add (6) at $(p-1,\ell)$ for the lower block. Equation (4) gives (6). For the empty plan use both bounds at $u=k=0$. This matches the constructed cost and proves (5). The minimum so far is only over recursive plans. $\square$

<a name="en-3"></a>

### 3. Building essential paths from towers

**Lemma 2 (evacuation and extension).** Fix $q\ge3,u\ge1$. There is a path from a tower of $u-1$ disks that ends with both the source and another prescribed peg empty, of length $a$ with

$$
 2a+1\le H_q(u). \tag{7}
$$

Take a shortest transfer of $u$ disks. The strict prefix before the first move of the largest disk leaves both endpoints of that move clear of smaller disks. The reversed strict suffix after its last move does the same. These pieces are disjoint and omit at least one move. Choose the shorter, remove the largest disk, and relabel the pegs to obtain (7). No assumption on the number of moves of the largest disk is needed. For $u=1$ both pieces can be empty.

Suppose a path of $b$ moves on $q-1$ pegs with $h$ disks starts with a vacant peg $Q$ and changes the peg of every disk between its endpoints. Add a peg $P$ and $u$ disks, of which $u-1$ are smaller than all old disks and one is larger than all old disks. Use $P$ as the source and $Q$ as the other cleared peg in (7). Construct the new path as follows.

1. Keep the initial arrangement of the old disks. Place the new small disks above them as at the end of the evacuation, avoiding $P,Q$. Put the new largest disk alone on $Q$.
2. Move the largest disk from $Q$ to the empty peg $P$. Reverse the evacuation to gather all new small disks on $P$. Every other disk is larger than these.
3. Leave the new disks on $P$ and execute the original path on the other pegs. None of the old moves is obstructed.

Every disk changes pegs and $P$ is initially vacant, so the construction can be iterated. The new path has length at most $b+1+a\le b+(H_q(u)+1)/2$. $\square$

**Lemma 3 (group identities).** Fix $p\ge3,\ell\ge1$. Choose $0\le e_q\le w_q(\ell)$ for each $3\le q\le p$ and put

$$
 u_q=s_q(\ell)+e_q,\qquad E=\sum_{q=3}^p e_q,\qquad N=s_p(\ell+1)+E.
$$

Expand (4) at $\ell+1$ down from $p$ to three pegs, where $s_3(\ell+1)=s_3(\ell)+1$, $w_3(\ell)=1$ and $c_3(\ell+1)=2c_3(\ell)+1$. This gives

$$
\begin{aligned}
 s_p(\ell+1)&=1+\sum_{q=3}^p s_q(\ell),\\
 w_p(\ell+1)&=\sum_{q=3}^p w_q(\ell),\\
 c_p(\ell+1)&=1+2\sum_{q=3}^p c_q(\ell).
\end{aligned}
$$

Thus $0\le E\le w_p(\ell+1)$. Conversely, for any integer $E$ in this range, go from $q=p$ down to $3$ and allocate the smaller of the remaining amount and $w_q(\ell)$. The second identity guarantees exhaustion. By (5),

$$
 N=1+\sum_{q=3}^p u_q,\qquad
 \Phi_p(N)=1+2\sum_{q=3}^p\Phi_q(u_q). \tag{8}
$$

Start with one disk moving once on two pegs. Apply Lemma 2 successively to the groups of sizes $u_q$, all positive. Let $d_q=\Phi_q(u_q)-H_q(u_q)\ge0$. The resulting essential path on $N$ disks has actual length $m$ satisfying

$$
\begin{aligned}
 4m&\le 4+2\sum_{q=3}^p (H_q(u_q)+1)\\
 &=2p+2\sum_{q=3}^p\Phi_q(u_q)-2\sum_{q=3}^p d_q\\
 &=\Phi_p(N)+2p-1-2\sum_{q=3}^p d_q.
\end{aligned}\tag{9}
$$

The constant $2p$ comes from the initial move and the $p-2$ extensions. Equation (9) retains every possible saving without assuming that any $d_q$ vanishes. $\square$

<a name="en-4"></a>

### 4. Dyadic weights and the supply lemma

To allow induction on subsets of pegs, from here on let $a$ be any nonnegative peg count. With zero pegs the only configuration has zero disks. Define

$$
 K_0(a)=K_j(0)=0,\qquad
 K_{j+1}(a+1)=K_{j+1}(a)+2K_j(a+1)+a. \tag{10}
$$

These numbers are nonnegative and nondecreasing in $a$, with $K_j(1)=0$. The **main lower bound** asserts that for every $j\ge0$ and every essential path of length $m$ on $a$ pegs and $n$ disks,

$$
 2^j n\le m+K_j(a). \tag{11}
$$

First prepare an existence result in the opposite direction. Summing (10) over peg counts gives $K_{j+1}(a)=\binom a2+2\sum_{b=1}^a K_j(b)$. Induction on $j$ using $\sum_{b=1}^a\binom{b+r}{r+2}=\binom{a+r+1}{r+3}$ yields

$$
 K_j(a)=\sum_{r=0}^{j-1}2^r\binom{a+r}{r+2}.
$$

The binomial sum follows by telescoping $\binom{b+r}{r+2}=\binom{b+r+1}{r+3}-\binom{b+r}{r+3}$. For $p\ge3$ the formula gives $K_{j+1}(p)-K_j(p)=2^j s_p(j+3)$. On the other hand, put $D_\ell=2^\ell s_p(\ell)-c_p(\ell)$. Then $D_{\ell+1}-D_\ell=2^\ell s_p(\ell+1)$ by definition. Since $s_p(2)=p-1$ and $c_p(2)=2p-3$, we have $D_2=2p-1$. Matching the initial values and differences gives

$$
 4K_j(p)+c_p(j+2)+2p-1=2^{j+2}s_p(j+2). \tag{12}
$$

**Lemma 4 (supply).** For every $a,j$ there exist some $N$ and an essential path on $a$ pegs and $N$ disks of length $m$ satisfying

$$
 m+K_j(a)\le 2^j N. \tag{13}
$$

**Proof.** For $a=0,1$ use the empty path on zero disks. For $a=2$ we have $K_j(2)=2^j-1$ and use one disk moving once. For $a\ge3$, set $p=a,\ell=j+1$ and all $e_q=0$ in Section 3. By (9), (12) and $N=s_a(j+2)$,

$$
 4m\le c_a(j+2)+2a-1=4(2^jN-K_j(a)).
$$

Only the upper bound from the recursive construction was used. Thus (13) may be used in proving (11) without circularity. $\square$

<a name="en-5"></a>

### 5. Move words and one-sided bounds

Begin the induction on $j$ for (11). At $j=0$ every essential path has at least $n$ moves. Fix $j$, write $v=2^j$, and assume (11) at this level for **all peg and disk counts**. Fix a peg set $\mathcal P$ of size $p$. Our task is to increase the weight from $v$ to $2v$.

**Move words.** Record each move by its unordered pair of endpoint pegs, forming a word $W$ in chronological order. Each position is a letter. Write $\varepsilon$ for the empty word, $AB$ for concatenation and $\overleftarrow W$ for reversal. Write $U\preceq W$ for an order-preserving subsequence, possibly with gaps. A word lies in $S$ if every letter is a subset of $S$. It avoids $x$ if no letter contains $x$. Realization of a word always requires an actual legal path.

**One-sided bound.** Let $\mathcal E_r$ consist of words realized by essential paths on $r$ disks, and let $\mathcal W(D)$ be the set of all words in $D$. For $D\subseteq\mathcal P$ and a word $W$, define

$$
 B_D(W)=\max\left\{vr-|U|\ \middle|
 \begin{array}{l}
 A\in\mathcal W(D),\quad U\preceq AW,\\
 U\in\mathcal E_r
 \end{array}\right\}. \tag{14}
$$

The maximum ranges over arbitrary finite preparatory words $A$, all $r\ge0$ and all such paths. Selected preparatory moves count toward $|U|$. The empty path gives zero and the induction hypothesis gives the integer upper bound $K_j(p)$, so a maximum exists. The Lean predicate $\mathrm{Limit}(D,W;b)$ corresponds to $B_D(W)\le b$. The source permits arbitrary peg sets as letters, but only pairs can be selected as actual moves. Pairs suffice throughout this proof.

We will use three properties.

1. If $X\preceq W$, then $B_D(X)\le B_D(W)$, since $AX\preceq AW$.
2. If $E\subseteq D$ and $P$ lies in $D$, then $B_E(PW)\le B_D(W)$. Any preparatory word $A$ in $E$ combines with $P$ to give a preparatory word $AP$ in $D$.
3. If $D\subseteq S$ and $W$ lies in $S$, then

$$
 K_j(|D|)\le B_D(W)\le K_j(|S|). \tag{15}
$$

For the left inequality use the word of the path supplied by Lemma 4 on $D$ as the preparation, selecting only that part. For the right inequality, each disk moves, so its initial peg is the source of its own first move. That peg and every subsequent destination lie in $S$. Relabel and apply the induction hypothesis on $|S|$ pegs. If $S$ is empty only the empty path on zero disks is possible.

**One-disk projection.** Start a disk at $x$ and scan $W$. If the disk is at $a$ and a letter avoids $a$, retain the letter and keep the disk in place. On seeing $\{a,b\}$ move it to $b$ and delete that letter. Denote the projection by $x:W\longrightarrow U:y$, with surviving word $U$ and final peg $y$. The number $d=|W|-|U|$ of deletions counts this disk's moves. Removing the smallest disk of a real path is such a projection because all other moves avoid its current peg.

We can split a projection at any gap, with matching peg at the join. Reversing from $y$ produces $\overleftarrow U$. If $d=0$, then $x=y$ and $W$ avoids $x$. Letters before the first deletion avoid $x$, and those after the last deletion avoid $y$.

**Lemma 5 (one-sided projection).** For this projection,

$$
 B_D(U)\le B_D(W)-g+d,\qquad
 g=0\quad\text{or}\quad (g=v,\ x\notin D,\ d>0). \tag{16}
$$

**Proof.** For $g=0$ use property 1. Suppose $g=v$. Take any $A$ in $D$, any $T\preceq AU$ and a realizing essential path on $r$ disks. Introduce the projected disk as the new smallest. It starts outside $D$ and may wait through all selected moves of $A$. Then scan $W$, performing the small disk's move at every deleted letter. At a surviving letter selected for $T$, execute the next move of the larger disks. Skip all other surviving letters.

Every large move avoids the small disk at both endpoints. Skipped letters do not change its position, and larger disks never obstruct its own moves. The combined path has exactly $|T|+d$ moves and its word is a subsequence of $AW$. The condition $d>0$ ensures that the new disk moves. Hence $v(r+1)-(|T|+d)\le B_D(W)$. Rearrangement and maximization give (16). $\square$

<a name="en-6"></a>

### 6. Windows and the deletion lemma

Take $L,R\subseteq S\subseteq\mathcal P$. The left and right interfaces $L,R$ are peg sets shared with neighboring intervals. For the two sides $P,Q$ of a cut put

$$
 b(P,Q)=B_L(P)+B_R(\overleftarrow Q).
$$

**Window condition.** For a word $W$ in $S$ and an integer $u$, require a factorization $W=ABC$. Some peg in $S\setminus L$ must be absent from $A$ and some peg in $S\setminus R$ absent from $C$. These witnesses may coincide. Require in addition the following conditions at every cut in the middle part $B$.

- Cut at a gap, including either end. For every $B=PQ$ require $b(AP,QC)\le u+1$.
- Cut through a letter $M$, keeping it on both sides. For every $B=PMQ$ require $b(APM,MQC)\le u$.

An empty middle part has just one gap. If $L,R$ are proper subsets of $S$ and $b(W,W)\le u$, take $A=C=\varepsilon,B=W$. Both sides at any cut are subsequences of the whole word, so both requirements hold. Reversing the word and exchanging the interfaces also preserves the window condition.

**Lemma 6 (choosing a new window after deletion).** Suppose $W=ABC$ satisfies the condition and let $x:W\longrightarrow U:y$ delete $d$ positions. Choose $g,h\in\{0,v\}$ subject to

- If $g=v$, then $x\in S\setminus L$ and there is a deletion in $AB$.
- If $h=v$, then $y\in S\setminus R$ and there is a deletion in $BC$.

Then $U$ satisfies the window condition on the same $S,L,R$ with parameter

$$
 u'=u-g-h+d. \tag{17}
$$

**Proof.** Number the positions $1,\ldots,|W|$ and let $J$ be the set deleted. Gap $i$ follows the first $i$ letters. Put $a=|A|$, $b_0=|AB|$, and let $\pi(i)$ count the retained positions among the first $i$. Set

$$
 \alpha=\begin{cases}a&g=0,\\ \max(a,\min J)&g=v,\end{cases}
 \qquad
 \beta=\begin{cases}b_0&h=0,\\ \min(b_0,\max J-1)&h=v.\end{cases}
$$

Extrema are taken only for a nonzero parameter. The hypotheses give $\alpha,\beta\in[a,b_0]$. If $\alpha=a$, the retained prefix still avoids the old left witness. If $\alpha>a$, it ends just after the first deletion, so all its surviving letters avoid $x\in S\setminus L$. Use $x$ as the new witness. If $\beta=b_0$ keep the right witness. If $\beta<b_0$, the suffix starts at the last deletion and all its surviving letters avoid $y\in S\setminus R$.

If $\alpha\le\beta$, use $\pi(\alpha),\pi(\beta)$ as the new window endpoints. Every new gap is the image of some $i\in[\alpha,\beta]$ because $\pi$ increases by zero or one at each step. The old left side includes the first deletion when $g=v$, and the right side includes the last when $h=v$. Apply (16) forward on the left and backward on the right. The two deletion counts sum to $d$, so the new gap bound is $u+1-g-h+d=u'+1$. Every new middle letter comes from a retained position $\alpha<j\le\beta$. Cutting through it shares a letter that survived, so the deletion counts still sum to $d$. The same deductions apply on both sides, now taking the old bound $u$ to $u'$.

If $\alpha>\beta$, necessarily $\alpha>a,\beta<b_0$, so $g=h=v$ and $\min J>\max J-1$. Thus $J=\{j\}$ with $j=\alpha=\beta+1$ and $a<j\le b_0$. Both endpoints project to the same gap, the only cut in the new window. The old cut through $j$ contains the unique deletion on each side. Applying (16) twice gives

$$
 u-g-h+2=(u-g-h+1)+1=u'+1.
$$

This is exactly the permitted gap bound. The one-unit difference between the two types of cut accounts for the shared move. $\square$

<a name="en-7"></a>

### 7. Intervals and chains

Keep the induction hypothesis at level $j$. For a peg set $S$ put $s=|S|$ and define

$$
 \mu(S)=K_j(s),\qquad \lambda(S)=K_{j+1}(s).
$$

**Interval.** An interval consists of $S,L,R,W,u$ satisfying the window condition of Section 6, with the additional requirement $u\ge0$ if $s=1$. The witnesses ensure $S$ is nonempty and both interfaces are proper subsets. Its rank and cost are

$$
 k(S)=3^s,\qquad c(S,u)=\lambda(S)-2\mu(S)+u
 =K_{j+1}(s-1)+(s-1)+u. \tag{18}
$$

The last expression follows from (10). Costs and parameters use integer arithmetic without truncation at zero.

**Chain.** Arrange intervals in sequence with matching adjacent interfaces. A single interval is a chain. Write $(L,R,W;k,c)$ for the two outer interfaces, concatenated word, total rank and total cost. The joining rule is

$$
 (L,D,A;k_1,c_1)+(D,R,B;k_2,c_2)
 \longmapsto (L,R,AB;k_1+k_2,c_1+c_2-\lambda(D)). \tag{19}
$$

Each internal interface contributes exactly one subtraction, independently of parenthesization. A chain is closed if both outer interfaces are empty. Reversing and exchanging interfaces preserves rank and cost.

**Extension.** At a right interface $R$ one may append any word $P$ in $R$ and shrink the interface to any $E\subseteq R$ without changing cost or rank. Include $P$ in the last interval's part $C$. The old right witness is outside $R$ and still avoids $CP$. Reading the right side of each cut backward adds a prefix $\overleftarrow P$, which property 2 of Section 5 absorbs into the preparation. The left side is unchanged. Reversing, extending and reversing back gives left extension.

**Lemma 7 (empty word).** A chain with empty word costs at least $\lambda(R)$. For a single interval the only gap gives $u+1\ge0$. If $s\ge2$, then $(s-1)+u\ge0$. If $s=1$, the extra requirement gives $u\ge0$. Apply (18), $|R|\le s-1$ and monotonicity in the peg count. A concatenation with empty word has both words empty, so its lower bound is $\lambda(D)+\lambda(R)-\lambda(D)=\lambda(R)$. In particular a closed chain with empty word has nonnegative cost. $\square$

<a name="en-8"></a>

### 8. Splitting an interval and lowering the rank

**Splitting criterion.** An interval is splittable if there are a factorization $W=AC$ and two **distinct** pegs $x\in S\setminus L$, $y\in S\setminus R$, with $A$ avoiding $x$, $C$ avoiding $y$, and

$$
 a=B_L(A),\qquad b=B_R(\overleftarrow C),\qquad a+b\le u+1.
$$

The cut need not belong to the original window.

**Lemma 8.** If a closed chain contains a splittable interval, the same word has a closed chain of strictly smaller rank and no greater cost.

**Proof.** Write the full word as $PWQ$, where $P,Q$ are the words of the surrounding chains with ranks and costs $(k_P,c_P),(k_Q,c_Q)$. A missing side has rank and cost zero and forces the corresponding interface to be empty. Put

$$
 E=S\setminus\{x\},\qquad F=S\setminus\{y\},\qquad I=E\cap F.
$$

Then $L\subseteq E,R\subseteq F$, the words $A,C$ lie in $E,F$ respectively, and $y\in E\setminus I,x\in F\setminus I$. First construct a chain on $PA$ from the empty interface to $I$ satisfying

$$
 k_{\mathrm{left}}\le k_P+3^{s-1},\qquad
 c_{\mathrm{left}}\le c_P+\lambda(E)-\mu(E)+a-\lambda(L). \tag{20}
$$

- If $L\subsetneq E$, (15) gives $B_I(\overleftarrow A)\le\mu(E)$. Make an interval on $E$ with interfaces $L,I$, the whole of $A$ as middle part, and parameter $a+\mu(E)$. Both interfaces are proper and admit witnesses. The parameter is nonnegative, and the whole-word test of Section 6 gives a window. Compute the cost by (18) and join to the left chain by (19) to obtain (20). If there is no left chain, use the new interval alone since $\lambda(\varnothing)=0$.
- If $L=E$, the left chain exists because $y\in E$. A new interval would lack a left witness. Instead use the extension of Section 7 to append $A$ to the left chain and shrink its right interface to $I$. Rank and cost are unchanged. By (15), $a\ge\mu(E)$, so (20) still holds.

Reverse the right chain and perform the construction with $\overleftarrow C$, outer interface $R$ and peg set $F$. Reverse back to get a chain on $CQ$ from $I$ to the empty interface, with

$$
 k_{\mathrm{right}}\le k_Q+3^{s-1},\qquad
 c_{\mathrm{right}}\le c_Q+\lambda(F)-\mu(F)+b-\lambda(R). \tag{21}
$$

Join along $I$. The new rank is at most $k_P+2\cdot3^{s-1}+k_Q$, strictly below the old rank $k_P+3^s+k_Q$. Since $|I|=s-2$, two applications of (10) give

$$
\begin{aligned}
 2(K_{j+1}(s-1)-K_j(s-1))-K_{j+1}(s-2)
 &=K_{j+1}(s-1)+s-2\\
 &=K_{j+1}(s)-2K_j(s)-1.
\end{aligned}
$$

Thus adding the cost bounds in (20) and (21) and subtracting $\lambda(I)$ bounds the new cost by

$$
 c_P+c_Q-\lambda(L)-\lambda(R)+c(S,u)+(a+b-u-1).
$$

The final parenthesis is nonpositive. The other terms give exactly the old cost. Changing neighboring interfaces is permissible because the entire word and both empty outer interfaces are preserved. $\square$

<a name="en-9"></a>

### 9. Projecting an unsplittable interval

For a projection $x:W\longrightarrow U:y$ with interfaces $L,R$, put $d=|W|-|U|$ and define

$$
 \rho=v\mathbf 1_{\{x\in L\}},\qquad
 \sigma=v\mathbf 1_{\{y\in R\}}.
$$

**Lemma 9.** For an unsplittable interval one can keep $S,L,R$ and obtain an interval with word $U$. If the old and new costs are $c,c'$, then

$$
 z=c-c'+d\ge|\rho-\sigma|,\qquad
 d>0\ \Longrightarrow\ z\ge 2v-\rho-\sigma. \tag{22}
$$

**Proof.** Fix an original window $W=ABC$.

If $d=0$, the disk stays on $x=y$ and the whole word avoids it. We claim $\rho=\sigma$. If $x\notin L$ and $x\in R$, then $x\in S$. The right witness $z_0\in S\setminus R$ is distinct from $x$. Now $AB$ avoids $x$, $C$ avoids $z_0$, and the last gap gives $b(AB,C)\le u+1$, so a split is possible. If $x\in L$ and $x\notin R$, use the left witness and $x$ with the first gap bound $b(A,BC)\le u+1$. Both cases contradict unsplittability. Leaving the interval unchanged proves (22), even if the stationary peg lies outside $S$.

If $d>0$, the first and last deletions imply $x,y\in S$ and $s\ge2$. Take $g=v-\rho,h=v-\sigma$. If $g=v$, then $x\notin L$. Suppose no deletion occurs in $AB$. After scanning it the disk is still at $x$ and $AB$ avoids $x$. Take the right witness $z_0$. If $z_0=x$, then $C$ also avoids $x$, precluding any deletion. If $z_0\ne x$, the last gap yields a split after $AB$. Both alternatives fail, so $AB$ contains a deletion. Reading the reversed word exchanges the interfaces and starts the disk at $y$. Thus $h=v$ forces a deletion in $BC$.

Lemma 6 now gives $u'=u-g-h+d$. Since $s\ge2$, no single-peg condition applies. By (18),

$$
 z=u-u'+d=g+h=2v-\rho-\sigma\ge|\rho-\sigma|,
$$

where the last inequality uses $0\le\rho,\sigma\le v$. $\square$

**Lemma 10 (joining along a chain).** If every interval is unsplittable, projection yields a chain of the same rank and outer interfaces satisfying (22) for the chain as a whole.

Split the trajectory at the original boundaries and apply Lemma 9 interval by interval. At a join with interface $D$ and disk position $w$ write $\tau=v\mathbf 1_{\{w\in D\}}$. Joining subtracts the same $\lambda(D)$ before and after projection. Since deletion counts add, $z=z_1+z_2$. Thus

$$
 z\ge|\rho-\tau|+|\tau-\sigma|\ge|\rho-\sigma|.
$$

If the left part has a deletion, then $z\ge(2v-\rho-\tau)+(\tau-\sigma)=2v-\rho-\sigma$. If only the right part has a deletion, then $z\ge(\tau-\rho)+(2v-\tau-\sigma)=2v-\rho-\sigma$. Repeated joining proves the claim. In a closed chain $\rho=\sigma=0$, so even one deletion anywhere implies

$$
 (|W|+c)-(|U|+c')\ge 2v. \tag{23}
$$

The disk need not move in every interval. $\square$

<a name="en-10"></a>

### 10. Double induction and the essential-path bound

**Lemma 11 (closed-chain bound).** Under the induction hypothesis of Section 5, suppose $W$ is the word of an essential path on $n$ disks and has a closed chain of total rank $k$ and cost $c$. Then

$$
 2vn\le |W|+c. \tag{24}
$$

**Proof.** Induct lexicographically on $(n,k)$, first comparing the disk count, then the rank when the counts agree. Both are natural numbers. The assertion is simultaneous over all eligible words and chains.

- At $n=0$ there are no moves, so $W=\varepsilon$. Lemma 7 gives $c\ge0$.
- If an interval is splittable, Lemma 8 supplies a new closed chain on the same $W$ with rank $k'<k$ and cost $c'\le c$. Induction at $(n,k')$ gives $2vn\le|W|+c'\le|W|+c$.
- Otherwise $n>0$ and every interval is unsplittable. Delete the smallest disk. The remaining path is legal and essential, with word $U$. The deleted disk moved, so $|U|<|W|$. Lemma 10 supplies a closed chain on $U$ satisfying (23). Induction on $n-1$ disks gives

$$
 2vn=2v(n-1)+2v\le |U|+c'+2v\le |W|+c.
$$

Every inductive call strictly decreases the parameter. This proves (24). $\square$

**Initial closed chain.** Equation (11) holds directly for $n=0$. A path on $n>0$ disks requires $p>0$. Take $S=\mathcal P$ and both interfaces empty. By (15), $B_\varnothing(W)$ and $B_\varnothing(\overleftarrow W)$ are each at most $K_j(p)$. Set $u=2K_j(p)$ and take the entire word as middle part with empty outer words. Any peg can witness both ends. The whole-word test of Section 6 yields an interval, with $u\ge0$ even for one peg.

This single-interval closed chain costs exactly $K_{j+1}(p)$ by (18). Substituting in (24) and using $|W|=m$ gives

$$
 2^{j+1}n\le m+K_{j+1}(p).
$$

This completes the induction from $j$ to $j+1$ and proves (11) for every peg count. The $K_{j+1}$ appearing in (18) was merely the number defined by (10). Only now have we proved the associated bound.

<a name="en-11"></a>

### 11. Lifting a saving and proving both minima

Return to $p\ge3$. Fix any $N\ge p-1=s_p(2)$. Choose the unique $j\ge0$ with $s_p(j+2)\le N<s_p(j+3)$ and write $N=s_p(j+2)+E$. By (11), (12) and (5), every essential path on $N$ disks has length $m$ satisfying

$$
\begin{aligned}
 4m&\ge 2^{j+2}N-4K_j(p)\\
    &=c_p(j+2)+2^{j+2}E+2p-1\\
    &=\Phi_p(N)+2p-1.
\end{aligned}\tag{25}
$$

**Optimality of tower transfers.** For the original disk count $n\ge1$, write $n=s_p(\ell)+e$ with $\ell\ge1$ and $0\le e<w_p(\ell)$. In Lemma 3 take $e_p=e$ and $e_q=0$ for all other $q$. Then $u_p=n$ and the essential path uses

$$
 N=s_p(\ell+1)+e=n+w_p(\ell)>n,\qquad N\ge p-1.
$$

Apply both (25) and (9) to this path to obtain

$$
 \Phi_p(N)+2p-1\le4m
 \le\Phi_p(N)+2p-1-2\sum_{q=3}^p d_q.
$$

All $d_q$ are nonnegative, hence all vanish. In particular $d_p=\Phi_p(n)-H_p(n)=0$. Saving even one move in the original problem would put the right endpoint at least two below the left. The only lower bound used at the larger disk count is (25), proved independently for arbitrary essential paths. With zero disks the empty path is optimal. Together with (2) this proves the theorem. $\square$

**Exact length of essential paths.** For the arbitrary $N\ge p-1$ chosen at the start, take $\ell=j+1$ and distribute $E$ among the $e_q$ as in Lemma 3. The path constructed in (9) satisfies $4m\le\Phi_p(N)+2p-1$, so (25) forces equality. This also proves divisibility of the numerator by four. For $0\le N<p-1$, place the disks on distinct pegs. Move each disk once in any order to a currently empty peg. Each move frees another peg, so exactly $N$ moves suffice. Every essential path needs at least $N$ moves. This proves (3). $\square$

<a name="en-12"></a>

### 12. A five-peg example and the Lean statement

**Example.** Take $p=5,n=122$. Since $s_5(8)=\binom{10}{3}=120$ and $w_5(8)=45$, we have $\ell=8,e=2$. Formula (5) gives $c_5(8)=7423$ and $\Phi_5(122)=7423+2\cdot256=7935$. Keep the offset and go up one level.

$$
\begin{aligned}
 (u_3,u_4,u_5)&=(8,36,122),\qquad N=1+8+36+122=167,\\
 \Phi_5(167)&=1+2(255+1793+7935)=19967,\\
 4m&\ge 4(2^7\cdot167-K_7(5))=4(21376-16382)=19976.
\end{aligned}
$$

Thus $\Gamma_5(167)=4994$. If $H_5(122)\le7934$, (9) would give $4m\le19967+9-2=19974$, contradicting the last line. The two bounds apply to **the same** essential path on 167 disks.

**Matching the Lean statement.** Three identifications are needed.

1. **Moves and paths.** If consecutive boards $X,Y$ satisfy `LegalMove`, let $d$ be the unique disk changing pegs. The move $(d,Y(d))$ is legal. Updating $X$ gives $Y(d)$ at $d$ and leaves all other entries unchanged, hence yields $Y$. Conversely a legal list move changes exactly one disk and clears both endpoints of smaller disks. Induct on $m$. For length zero the endpoints coincide. For positive length remove the first step, apply induction to the tail and restore the step. This converts in either direction between a sequence of $m+1$ boards and a legal list of $m$ moves, preserving endpoints and length. Unordered pairs in Section 5 serve only as auxiliary records.
2. **Recurrence.** For $n=k+2$ the statement takes $i=0,\ldots,k$ and $u=i+1$, leaving $k+1-i=n-u$ disks. This enumerates exactly the positive splits of (1). Section 2 proves that allowing $u=0$ leaves the value unchanged. The base cases of three pegs, zero disks and one disk agree.
3. **Least element.** Let $\mathcal T$ be the set of lengths of such board sequences from the tower on $s$ to the tower on $t$. Section 1 gives $\Phi_p(n)\in\mathcal T$. By Section 11 every $m\in\mathcal T$ satisfies $m\ge H_p(n)=\Phi_p(n)$. These are exactly the two parts of `IsLeast`. The stated theorem assumes $n\ge1$, and both assertions hold also at $n=0$.

**Indices and rounding in the source.** The source uses $i=p-3$ and writes `cap` for $K$. In `cell_bound` the disk count is $s_p(t+3)+e$, so $j=t+1$ in (25). Natural-number division rounds down, giving the lower bound

$$
 \left\lfloor\frac{\Phi_p(N)+2i+8}{4}\right\rfloor
 =\left\lceil\frac{\Phi_p(N)+2p-1}{4}\right\rceil .
$$

The numerators differ by three. The source treats the early pieces separately. Here (12) also includes $j=0$, and (9) keeps track of possible savings in all groups at once. This lets Section 11 use one argument for every positive disk count.

<a name="en-13"></a>

### 13. Appendix. Clipping at the original disk count

We now derive directly from tower paths that

$$
 4\Gamma_p(n)\le H_p(n)+2p-1,\qquad p\ge3,\ n\ge0. \tag{26}
$$

Together with (25) it gives another derivation of $\Phi_p(n)\le H_p(n)$ when $n\ge p-1$. The proof of (26) below is independent of Section 11.

**Clipping lemma.** Set $G_p(n)=H_p(n)$ for $p\ge3$ and introduce the auxiliary constant $G_2(n)=1$. Suppose $W$ contains as a subsequence the word of an essential path on $n$ disks starting from a tower. There is an essential path on $n$ disks with free endpoints whose word $V\preceq W$ satisfies

$$
 4|V|+G_p(n)\le 4|W|+2p-3. \tag{27}
$$

**Proof.** Induct on the peg count. For two pegs use the given path itself. Here $n\le1$ because moving a disk other than the smallest would require a smaller disk to avoid both available pegs. For $p\ge3,n\le1$ the given path again suffices since $H_p(n)\le1$. Assume $p\ge3,n\ge2$. Truncate the given path through the first move of the largest disk, from its source $P$ to $X$, including that move. Call the resulting path $U$. All smaller disks must already have left $P$, so $U$ is essential and $|U|\le|W|$. We also use a path symbol for its word.

**Choosing a peg to remove.** Just before the last move of $U$, consider all occupied pegs $Y$ other than $P$. There is at least one, and $X$ is excluded. Let $d_Y$ be the largest index of a disk that has visited $Y$ up to this time, including the current board. Choose $L$ minimizing $d_Y$ and put $d=d_L$, $r=d+1$ and $k=n-r$. The largest disk has stayed on $P$, so $k\ge1$. Call disks $0,\ldots,d$ the small group and the remaining disks the large group. The large group avoids $L$ throughout $U$, including the final move, which only uses $P,X$.

Write $U=AB$, where $A$ is the strict prefix before the first move of disk $d$. While $d$ stays on the source it blocks every larger disk, so only indices below $d$ move in $A$. Every small disk moves in $B$. Indeed, $d$ moves at its first step. For $i<d$, let $Y$ be the peg of disk $i$ just before the final move of $U$. Since $d_Y\ge d$, some disk of index at least $d$ visited $Y$. It started on $P$ and could only have arrived in $B$. At that arrival disk $i$ had to avoid $Y$ but later occupied it, so $i$ too moved in $B$.

Keep only the small group and perform $A$ followed by the first move of $d$. Then replay $A$ backwards with the two pegs of this move interchanged. All smaller disks avoided the two pegs just before the move, so the relabelled reversal starts at exactly the current board. Its endpoint is the transferred tower. Thus

$$
 H_p(r)\le2|A|+1. \tag{28}
$$

**Projection and reinsertion.** Keep only the large group to obtain a path $D$. It starts from a tower, is essential and avoids $L$. Remove that peg and apply (27) on one fewer peg to obtain an essential path with word $V'\preceq D$ satisfying

$$
 4|V'|+G_{p-1}(k)\le4|D|+2p-5.
$$

All moves of $D$ occur in $B$. Retain the initial small-disk positions of $B$ and all its small moves. Start the large disks at the initial board of the new path. At positions selected by $V'\preceq D$, make the corresponding new large moves, skipping all other large moves. The small disks are unaffected by larger ones, so their positions agree with the original at each time. Each new large move uses the same unordered peg pair as the original move there, hence small disks still avoid both endpoints. Legality among large disks follows from the new path. The result is essential, with word $V\preceq B\preceq W$ and

$$
 |V|=|U|-|A|-|D|+|V'|.
$$

Park the $r$ small disks on a spare peg, transfer the $k$ large disks on the remaining pegs and restore the small ones. This gives $H_p(n)\le2H_p(r)+G_{p-1}(k)$. When $p=3$, the two-peg essential path $D$ forces $k=1$, and the middle move costs exactly $G_2(1)=1$. Combining these estimates with (28) gives

$$
\begin{aligned}
 4|V|+H_p(n)
 &\le4|U|-4|A|-4|D|+4|V'|+2H_p(r)+G_{p-1}(k)\\
 &\le4|U|+2+(2p-5)\le4|W|+2p-3.
\end{aligned}
$$

This completes the induction and proves (27). $\square$

**Derivation of (26).** The zero-disk case is immediate. For $n\ge1$, place the largest disk beneath the tower in the evacuation of Lemma 2 and move it to the other vacant peg after the evacuation. This path starts at a tower and moves every disk. Its word $W$ satisfies $2|W|\le H_p(n)+1$. By (27),

$$
 4\Gamma_p(n)+H_p(n)\le4|V|+H_p(n)
 \le4|W|+2p-3\le2H_p(n)+2p-1.
$$

Subtracting $H_p(n)$ gives (26). $\square$

<a name="source-guide"></a>

## Lean 源码对照 / Lean source guide

以下链接固定到同一提交。各行按数学内容对应，段落次序与源码中的声明次序有别。

The links point to a single commit. Rows match mathematical content, which is presented here in a different order from the source declarations.

| § | 内容 / Topic | 源码 / Source |
|---|---|---|
| 1–2 | 整塔转移与分段 / Transfers and levels | [Evacuation.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiEvacuation.lean) · [FrameLevels.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFrameLevels.lean) |
| 3 | 疏散、扩展与节省量 / Evacuation, extension and savings | [FourPeg.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFourPeg.lean#L333-L382) · [Propagation.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L305-L367) |
| 4 | 权重与供给 / Weights and witnesses | [AllPegWitness.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L74-L102) · [AllPegWitness.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L160-L208) |
| 5 | 动作记录与投影 / Recording and projection | [ReplayGates.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplayGates.lean) · [IntervalWalk.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWalk.lean) |
| 6 | 窗口与两类切口 / Windows and cuts | [IntervalWindow.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L148-L253) |
| 7–9 | 区间、拆分、投影与拼接 / Intervals, splits, projections and joins | [IntervalBag.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean) · [IntervalChain.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean) |
| 10 | 从一个权重到下一个 / Induction on the weight | [IntervalUpgrade.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean) |
| 11 | 全动下界与最优性 / Essential lower bounds and optimality | [AllPegWitness.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L209-L245) · [AllExact.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean) |
| 12 | 题面与最终定理 / Statement and final theorem | [Solution.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean) · [frame_stewart / optimal](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L243-L255) |
| 13 | 同盘数截取 / Clipping | [TowerClip.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean) |

**出处与许可 / Attribution and licenses**

- agolkjaoi, [Frame–Stewart optimality for the multi-peg Tower of Hanoi](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/README.md) · [项目元数据 / Project metadata](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/formalization.yaml) · [早期存档 / Earlier archive, Zenodo v1](https://doi.org/10.5281/zenodo.25256920).
- The Formal Conjectures Authors, [FrameStewart.lean](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Arxiv/2505.12941/FrameStewart.lean#L38-L58). 题面来源与改编说明见 [Solution.lean 文件头](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L1-L17)。The source records the adaptation of the statement under [Apache 2.0](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/third_party/Apache-2.0.txt).
- 原证明项目的 [MIT 许可 / MIT license of the proof project](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/LICENSE) 如下。

```text
MIT License

Copyright (c) 2026 agolkjaoi

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
