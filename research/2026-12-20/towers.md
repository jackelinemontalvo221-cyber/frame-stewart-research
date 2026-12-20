# 从全动路径到 Frame–Stewart 最优性

2026 年 12 月 20 日。本文根据 agolkjaoi 的 [Lean 工程](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)整理，固定版本为 b9e78a11649fbbb41541add27ec144b9d1f06642。原项目的[说明](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/README.md)和[来源记录](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/formalization.yaml)列出了作者、人工智能参与情况和早期版本。下文用普通数学语言重述，附源码定位。本章记录数学推导、源码对照与有限算例。Lean 编译和依赖公理须单独核查。

**结论。** 对任意 $p\ge3$ 根柱、$n\ge0$ 枚盘、任意不同的起柱和目标柱，整塔最少步数 $H_p(n)$ 等于 Frame–Stewart 构造值 $\Phi_p(n)$。若起终配置均不预先指定，仅要求每枚盘至少移动一次，最少步数记作 $\Gamma_p(n)$，则
$$
 \Gamma_p(n)=
 \begin{cases}
 n,&0\le n<p-1,\\
 \dfrac{\Phi_p(n)+2p-1}{4},&n\ge p-1.
 \end{cases}
$$

本文的关键输入是[全动路径的下界](upgrade.md)。第 1 至 5 节独立于这个下界，特别是第 5 节构造了该下界证明所需的例子。第 6、7 节才调用下界，证明上述两个结论。第 8 节还原源码中另一种在**相同盘数**间比较的方法。第 9 节核对正式题面，第 10 节给出复算。

## 1. 三个极小量

将盘从小到大编号为 $0,\ldots,n-1$。每个盘所在的柱确定了整个盘面，因为同柱上盘的堆叠顺序唯一。把盘 $d$ 从柱 $x$ 移到 $y$ 的充要条件是 $x\ne y$，且每枚编号小于 $d$ 的盘都不在 $x,y$ 上。每步费用为一。因而任意合法路径可倒放，任意删盘并删去相应动作也仍合法。

- $H_p(n)$ 对两座指定的整塔取极小。柱名任意置换不改变合法性，因此不同起终柱的选取无关紧要。源码中 `distance` 取的是对所有有序柱对都足够的最小预算，重合的柱对只需零步，其余柱对等价，故与 $H_p(n)$ 一致。
- $\Gamma_p(n)$ 对所有全动路径取极小。全动指每盘都动过，允许回到原柱。下文构造的路径还满足每盘起终柱不同。这一更强条件只用于上界构造。
- $\Phi_p(n)$ 对递归分割方案取极小。规定 $\Phi_p(0)=0,\ \Phi_p(1)=1,\ \Phi_3(n)=2^n-1$。对 $p\ge4,\ n\ge2$ 规定
  $$
   \Phi_p(n)=\min_{1\le u<n}\{2\Phi_p(u)+\Phi_{p-1}(n-u)\}.
  $$

这些最小值都存在。三柱上按盘数归纳，把上面 $n-1$ 枚移到中间柱，移动最大盘，再把上面的盘移到目标柱，恰花 $2^n-1$ 步。柱数更多时仍可使用三柱。非空整塔转移必使每盘换柱。空塔用空路径。合法路径的长度均为非负整数。

对 $p\ge4$，先用 $p$ 柱把最小的 $u$ 枚暂存到第三柱，再用其余 $p-1$ 柱转移底下 $n-u$ 枚，最后把暂存部分放回塔顶。第一和第三段不受较大盘影响，中段不用暂存柱。按盘数归纳，取使递推最小的分割即构成恰好 $\Phi_p(n)$ 步的合法路径。因此
$$
 H_p(n)\le\Phi_p(n). \tag{1}
$$
此时尚未限制任意合法路径的分割方式。

**源码定位。** [盘面与动作](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiEvacuation.lean#L11-L29)、[全动下界](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiEvacuation.lean#L386-L388)、[分割转移](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFourPeg.lean#L223-L234)、[柱名置换](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFourPeg.lean#L300-L312)、[距离与递归方案](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L33-L75)。

## 2. 构造值的分段公式

以下用实际柱数 $p$，对应 Lean 的指标 $i=p-3$。定义整数 $\ell\ge0$ 上的分段起点、段宽和起点费用
$$
 s_p(\ell)=\binom{\ell+p-3}{p-2},\qquad
 w_p(\ell)=\binom{\ell+p-3}{p-3},\qquad
 c_p(\ell)=\sum_{j=0}^{\ell-1}2^jw_p(j).
$$
上标小于下标的二项式系数取零，空和为零。三柱时三者分别为 $\ell,1,2^\ell-1$。帕斯卡恒等式给出
$$
 s_p(\ell+1)=s_p(\ell)+w_p(\ell).
$$
因此起点从零严格递增且无界，段宽非减。对 $p\ge4,\ell\ge1$ 还有
$$
 \begin{aligned}
 s_p(\ell)&=s_p(\ell-1)+s_{p-1}(\ell),\\
 w_p(\ell)&=w_p(\ell-1)+w_{p-1}(\ell),\\
 c_p(\ell)&=2c_p(\ell-1)+c_{p-1}(\ell).
 \end{aligned} \tag{2}
$$
最后一行来自把第二行乘 $2^\ell$ 后按指标求和，零级的 $w_p(0)=w_{p-1}(0)=1$ 单列。

**允许暂存零枚。** 内部方案 `Plan` 允许 $u=0$。先独立证明递推值满足 $\Phi_{p+1}(n)\le\Phi_p(n)$。对 $n$ 强归纳并对所有 $p$ 同时做。$n\le1$ 时两值相同。$n\ge2$ 且 $p=3$ 时，四柱取 $u=1$，费用为 $2+2^{n-1}-1\le2^n-1$。若 $p\ge4$，取 $p$ 柱递推的最优正分割 $u,n-u$，两项盘数均小于 $n$，各增一柱后由归纳假设费用都不增加。该分割在 $p+1$ 柱可用，故单调性得证。于是对 $p\ge4,n\ge2$，增列的 $u=0$ 项为 $\Phi_{p-1}(n)\ge\Phi_p(n)$，不会降低最小值。$n=1$ 时仅有 $u=0$，给出一。允许零的递推由先对柱数、再对盘数归纳唯一确定，因为右端每项或少一柱，或同柱而盘数减少。两种定义一致。

**分段公式。** 记 $C_p(\ell,e)=c_p(\ell)+2^\ell e$，则
$$
 \Phi_p\big(s_p(\ell)+e\big)=C_p(\ell,e),\qquad 0\le e\le w_p(\ell). \tag{3}
$$
这里允许两段共用一个端点。

先证明可达性。三柱时 $e=0,1$，直接代入。零级时 $e=0,1$ 对应空塔和单盘。对 $p\ge4,\ell\ge1$，令
$$
 e_1=\min(e,w_p(\ell-1)),\qquad e_2=e-e_1.
$$
由 (2) 有 $0\le e_2\le w_{p-1}(\ell)$。取小盘数 $s_p(\ell-1)+e_1$ 和大盘数 $s_{p-1}(\ell)+e_2$，后者至少为一。对 $p$ 归纳、同一 $p$ 内对 $\ell$ 归纳，即有分割方案使费用为
$$
 2C_p(\ell-1,e_1)+C_{p-1}(\ell,e_2)=C_p(\ell,e).
$$

再对任意分割方案费用 $f$ 证明支持线
$$
 f\ge c_p(\ell)+2^\ell(n-s_p(\ell)) \quad(n\ge0). \tag{4}
$$
三柱时从 $0$ 盘起，每增加一盘的增量依次为 $1,2,4,\ldots$。若 $n\ge\ell$，从 $\ell$ 增至 $n$ 每步不少于 $2^\ell$，若 $n<\ell$，从 $n$ 增至 $\ell$ 每步至多 $2^\ell$，得到 (4)。任意柱数的零级只需 $f\ge n$，由每盘至少移动一次或直接按方案递推可得。对 $p\ge4,\ell\ge1$，若方案把 $n=u+k$ 拆开，将 $(p,\ell-1)$ 的式 (4) 用于 $u$，乘二，再加上 $(p-1,\ell)$ 对 $k$ 的式 (4)，用 (2) 即得所求。空方案可把同样的两式用于 $u=k=0$、各取费用零。这完成相同的二重归纳。(4) 与上面的可达性合起来即得 (3)。至此证明的最小性只在递归方案之内。

**源码定位。** [width、start、base 与 cost](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L11-L31)、[cell_plan、plan_support 和 optimal_split_cost](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L87-L150)、[相邻级及单调性](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L451-L471)、[允许零的递推与唯一性](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean#L13-L80)、[extra_peg 和 value_eq](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L142-L225)。

## 3. 把较短整塔路径变成较短全动路径

### 3.1 从任意整塔转移取出疏散

固定 $q\ge3$ 和 $u\ge1$，取一条长度 $H_q(u)$ 的整塔路径。在最大盘首动前，顶上的 $u-1$ 枚盘已避开起柱和该次动作的目的柱。最大盘末动后的一段倒放，顶上的盘也从目标柱疏散，终点避开末次动作的两个端点。这两段不交，至少漏掉一次最大盘移动。因此有一条疏散，其长度 $a$ 满足
$$
 2a+1\le H_q(u). \tag{5}
$$
即使首动、末动是同一步，估计仍成立。起柱与另一根空柱可以通过换名指定。源码还把这段疏散缩短为同一约束下最短的一条，(5) 仍成立。$u=1$ 取空疏散。

### 3.2 加一柱和一组盘

设已有一条 $q-1$ 柱、$h$ 盘、至多 $b$ 步的合法路径，每枚盘的起终柱不同，且可指定任意一柱在起点为空。这个性质对应 `ChangingPath`。

加入新柱 $P$。令 $Q$ 为旧路径起点预留的空柱。将 (5) 的疏散换名，使起柱为 $P$，另一个要空出的柱为 $Q$。加入 $u$ 枚盘，其中 $u-1$ 枚小于所有旧盘，最后一枚大于所有旧盘。构造初态如下。

1. 旧盘按原路径的初态摆放，避开 $P,Q$。
2. 新添的小盘按疏散终态摆放，也避开 $P,Q$。它们可以放在旧盘上方。
3. 新添的最大盘单独置于 $Q$。

先把最大盘从 $Q$ 移到 $P$。这一步两端都没有更小盘。倒放疏散，把新增小盘收拢到 $P$，期间其他盘都更大，合法性不受影响。最后在 $P$ 以外的柱上播放原路径。新增小盘和最大盘一直留在 $P$，与原路径不冲突。每枚新盘的终柱 $P$ 都与它的起柱不同，旧盘也各自换柱。初态的 $P$ 为空，整体换名即可把空柱指定到任何位置。路径长至多
$$
 b+1+a\ \le\ b+\frac{H_q(u)+1}{2}. \tag{6}
$$
这是全动问题的合法例子，初态不要求是一座塔。若错误地要求这一步构造的起终点都必须是整塔，就无法这样拼接。

**源码定位。** [ChangingPath](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFourPeg.lean#L268-L271)、[两柱起例及 changing_extend](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiFourPeg.lean#L314-L394)、[evacuation_at_distance 和 extend_by_distance](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L305-L326)。其中第一个疏散引理用“下界 $H_q(u)+1$ 不成立”调用已建立的疏散分解，未预设 $H_q(u)=\Phi_q(u)$。

## 4. 盘数和费用的两个精确恒等式

固定 $p\ge3,\ell\ge1$。对 $3\le q\le p$，令
$$
 0\le e_q\le w_q(\ell),\qquad u_q=s_q(\ell)+e_q,\qquad
 E=\sum_{q=3}^p e_q,\qquad N=s_p(\ell+1)+E .
$$
由 (2) 及三柱初值得
$$
\begin{aligned}
 s_p(\ell+1)&=1+\sum_{q=3}^p s_q(\ell),\\
 w_p(\ell+1)&=\sum_{q=3}^p w_q(\ell),\\
 c_p(\ell+1)&=1+2\sum_{q=3}^p c_q(\ell).
\end{aligned}
$$
例如第三式是在 $c_p(\ell+1)$ 中先拆出 $2c_p(\ell)$，余项 $c_{p-1}(\ell+1)$ 再拆，最后用 $c_3(\ell+1)=2c_3(\ell)+1$。前两式分别以 $s_3(\ell+1)=s_3(\ell)+1$ 和 $w_3(\ell+1)=w_3(\ell)=1$ 收尾。因此 $E\le w_p(\ell+1)$，且给定此范围内任一 $E$，从 $q=p$ 到 $3$ 每次填入当前余量和 $w_q(\ell)$ 中的较小者，就能填满。结合 (3) 得
$$
 N=1+\sum_{q=3}^p u_q,\qquad
 \Phi_p(N)=1+2\sum_{q=3}^p\Phi_q(u_q). \tag{7}
$$

从两柱上一枚盘的一步路径出发，依次应用第 3 节的构造，加入 $u_3,\ldots,u_p$ 枚盘。每个 $u_q$ 都至少为一，最后得到 $p$ 柱 $N$ 盘的全动路径。令其实际长度为 $m$，并记
$$
 d_q=\Phi_q(u_q)-H_q(u_q)\ge0.
$$
由 (6)、(7) 有
$$
 \begin{aligned}
 4m
 &\le 4+2\sum_{q=3}^p\big(H_q(u_q)+1\big)\\
 &=2p+2\sum_{q=3}^p\Phi_q(u_q)-2\sum_{q=3}^p d_q\\
 &=\Phi_p(N)+2p-1-2\sum_{q=3}^p d_q. \tag{8}
 \end{aligned}
$$
第一行有 $p-2$ 个加一项，故第二行常数为 $4+2(p-2)=2p$。第三行减去的一来自 (7) 的两柱起例。这里各组的 $H_q$ 是真实整塔距离，其上界只需 (1)。

**源码定位。** [GroupOffsets](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L298-L303)、[essential_upper_of_groups 和 no_savings_of_essential_lower](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L328-L367)、[任意偏移量的分配](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L369-L385)。Lean 用自然数截断减法定义 `gap`，先用可达性证明被减数不小于减数，故 (8) 中按普通整数相减无损。

<a id="supply"></a>

## 5. 全动支持线的常数与供给引理

### 5.1 精确常数

对任意非负整数 $t,a$，定义与源码 `cap` 相同的常数
$$
 K_0(a)=K_t(0)=0,\qquad
 K_{t+1}(a+1)=K_{t+1}(a)+2K_t(a+1)+a. \tag{9}
$$
对 $p\ge3$ 有
$$
 4K_t(p)+c_p(t+2)+2p-1=2^{t+2}s_p(t+2). \tag{10}
$$
这里采用一条直接的二项式推导来复核源码中的常数。这是我的推断，不是文献里的原话。由 (9) 对柱数求和，
$$
 K_{t+1}(a)=\binom a2+2\sum_{b=1}^a K_t(b).
$$
对 $t$ 归纳得
$$
 K_t(a)=\sum_{j=0}^{t-1}2^j\binom{a+j}{j+2}.
$$
确实，初值为空和，代入求和式后，对每个 $j$ 用
$\sum_{b=1}^a\binom{b+j}{j+2}=\binom{a+j+1}{j+3}$，再把 $\binom a2$ 作为首项即可。因而
$$
 K_{t+1}(p)-K_t(p)=2^t\binom{p+t}{t+2}=2^t s_p(t+3).
$$
再令 $D_\ell=2^\ell s_p(\ell)-c_p(\ell)$。由 $s_p(\ell+1)=s_p(\ell)+w_p(\ell)$ 和 $c_p(\ell+1)=c_p(\ell)+2^\ell w_p(\ell)$ 得
$$
 D_{\ell+1}-D_\ell=2^\ell s_p(\ell+1).
$$
由于 $s_p(2)=p-1,\ c_p(2)=2p-3$，有 $D_2=2p-1$。所以 $D_{t+2}=4K_t(p)+2p-1$，即 (10)。

### 5.2 供给引理

**引理。** 对任意 $a,t\ge0$，存在某个盘数 $N$ 和一条 $a$ 柱、$N$ 盘、长度 $m$ 的全动路径满足
$$
 m+K_t(a)\le 2^t N. \tag{11}
$$

**证明。** 若 $K_t(a)=0$，取零盘空路径，连 $a=0$ 也适用。$a=0,1$ 时常数恒为零。$a=2$ 时由 (9) 或显式和式有 $K_t(2)=2^t-1$，取一盘一步。$a\ge3$ 时，在第 4 节取 $p=a,\ell=t+1$ 及全部 $e_q=0$。得到 $N=s_a(t+2)$，且
$$
 4m\le \Phi_a(N)+2a-1
 =c_a(t+2)+2a-1=4\big(2^tN-K_t(a)\big).
$$
这就给出 (11)。$\square$

特别要注意 (11) 的不等号方向。这一节仅用递归构造的上界，没有用到全动路径下界、整塔最优性或更小柱数的精确解。在[区间链证明](chain.md)中用它提供一条能实际执行的辅助路径，不会循环论证。

**源码定位。** [cap 及 agree](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L15-L58)、[exact_constant](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplayGeneral.lean#L53-L81)、[active_path 和 supply](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L62-L102)。在 `exact_constant` 里 $i=p-3$，其指标 $t'$ 对应 (10) 的 $t=t'+1$，所以 $2i+5=2p-1$，且 $t'+3=t+2$。源码在 $t=0$ 可直接用零盘，本节的二项式推导也涵盖此时的 (10)。

## 6. 增加盘数，排除整塔路径的任何节省

现在才调用[全动路径的下界](upgrade.md)。对任意 $a$ 柱、$N$ 盘、长度 $m$ 的全动路径以及每个 $t\ge0$，有
$$
 2^tN\le m+K_t(a). \tag{12}
$$
结合第 5 节，这也说明 $K_t(a)$ 是能在所有盘数同时成立的最小常数。

先取 $p\ge3,N\ge p-1$。可写成 $N=s_p(t+2)+E$，其中 $t\ge0,\ 0\le E\le w_p(t+2)$。由 (12)、(10) 和 (3) 得
$$
 \begin{aligned}
 4m&\ge 2^{t+2}N-4K_t(p)\\
 &= c_p(t+2)+2^{t+2}E+2p-1\\
 &= \Phi_p(N)+2p-1. \tag{13}
 \end{aligned}
$$

现在给定原来的整塔盘数 $n\ge1$。唯一地写成
$$
 n=s_p(\ell)+e,\qquad \ell\ge1,\quad 0\le e<w_p(\ell).
$$
取第 4 节的 $e_p=e$ 和全部 $e_q=0$（$q<p$），保持偏移量不变，把总盘数提升到
$$
 N=s_p(\ell+1)+e=n+w_p(\ell).
$$
由于 $w_p(\ell+1)\ge w_p(\ell)$，在 (13) 可以取 $t=\ell-1,\ E=e$。这也包括 $p=3$ 的情形，那时只有 $q=3$ 一组，$N=n+1$。把 (13) 用于 (8) 的实际路径，得到
$$
 \Phi_p(N)+2p-1\le4m
 \le \Phi_p(N)+2p-1-2\sum_{q=3}^p d_q.
$$
各 $d_q$ 非负，故均为零，尤其
$$
 H_p(n)=\Phi_p(n).
$$
空塔无须移动，$H_p(0)=\Phi_p(0)=0$。这就证明了任意盘数、任意不同柱对的整塔最优性。整个下界论证无需假设最短路径遵循某个分割，也没有要求最大盘仅动一次。

**源码中的首两级。** 上面把各级统一写成 (13)。源码单列 $1\le n\le p-1$ 和 $p-1<n\le\binom p2$，分别取 $\ell=1,2$，即用 $t=0,1$。当 $t=0$，(12) 是每盘至少一步。当 $t=1$，$K_1(p)=\binom p2$，只走一步的盘至多有 $\binom p2$ 枚。事实上若两盘都只走一步且使用同一无序柱对，则较大盘动作时较小盘始终在这对柱之一，矛盾。其余盘至少走两步，故 $m\ge2N-\binom p2$。这解释了为何首两级也可直接处理。

**取整。** 源码对 $t\ge1$ 将 (13) 的下界写成自然数除法
$$
 m\ge \left\lfloor\frac{C_p(t+2,E)+2i+8}{4}\right\rfloor
    =\left\lceil\frac{C_p(t+2,E)+2p-1}{4}\right\rceil,\qquad i=p-3.
$$
分子多出的三正是上取整转下取整。由 (10)，加上 $2p-1$ 后的构造值在这些分段内已能被四整除。

**源码定位。** [前两级](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L387-L432)、[选取指定组的偏移量](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L434-L449)、[optimal_through_pairs](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L473-L506)、[一般支持线、cell_bound 及 tower](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L209-L245)、[全动权重翻倍的实现](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean#L88-L105)、[整塔精确值](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean#L82-L96)。

## 7. 全动路径的精确值

若 $n<p-1$，先把 $n$ 枚盘分别单独置于 $n$ 根柱上，至少有一根空柱。每次将一枚尚未移动的盘移至当前空柱，并以刚腾空的起柱作为新的空柱。这条路径长 $n$，与每盘至少动一次的下界相合。起始空柱可以指定，且每枚盘的起终柱不同。

若 $n\ge p-1$，写 $n=s_p(\ell+1)+E$，$\ell\ge1,\ 0\le E<w_p(\ell+1)$。把 $E$ 分给全部 $q=3,\ldots,p$，使 $0\le e_q\le w_q(\ell)$。第 4 节已证明一定可以分完。由 (8) 构造实际全动路径、由 (13) 对所有全动路径给出下界，于是
$$
 4\Gamma_p(n)=\Phi_p(n)+2p-1.
$$
这里要允许分给多个组。第 6 节集中给最后一组的做法只保证覆盖下一段中宽度为 $w_p(\ell)$ 的部分。

例如 $p-1\le n\le\binom p2$ 时，(3) 给 $\Phi_p(n)=4n-2p+1$，代回即 $\Gamma_p(n)=n$，与小盘数公式衔接。

**源码定位。** [small 和 gamma](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L247-L292)、[grosu_exact](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllExact.lean#L98-L108)。源码在 `gamma` 中还调用了下一节的 `same_cell`，把构造值换成真实整塔距离。上面的写法直接用 (13)，无需先做同盘数截取。

## 8. 在同一盘数上截取整塔路径

这节还原 [HanoiTowerClip.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L15-L279) 的推导。它给出
$$
 4\Gamma_p(n)\le H_p(n)+2p-1,\qquad n\ge0. \tag{14}
$$
结合 (13)，当 $n\ge p-1$ 时也能在同一盘数上推出整塔最优性。这里单独证明 (14)，不引用第 6、7 节的最优性结论。

### 8.1 截取命题

一串动作对应一列无序柱对，依时间排列，称为动作词。一个子序列保留原顺序但允许间隔。若词 $W$ 含有某条从整塔出发、每盘都动过的 $n$ 盘路径的动作词作为子序列，则有一条自由起终点的 $n$ 盘全动路径，动作词 $V$ 也是 $W$ 的子序列，并且
$$
 4|V|+H_p(n)\le 4|W|+2p-3. \tag{15}
$$
对两柱的归纳起点，临时把 $H_2(n)$ 换成常数 $1$，右端常数取 $1$。直接使用给定路径即可。两柱上若从整塔出发且每盘都动过，则 $n\le1$，因为较大盘移动时任何较小盘都不可能避开两根柱。

对 $p\ge3$，若 $n\le1$，给定路径亦已足够。设 $n\ge2$，已知少一柱情形。把给定的真实路径截到最大盘首次从 $P$ 移往 $X$ 的那一步且包含该步，称所得路径为 $U$。每个较小盘都须离开 $P$，所以 $U$ 仍全动。它的动作词是 $W$ 的子序列，证明 (15) 时可先用 $|U|$ 代替 $|W|$。

### 8.2 找一根大盘避开的柱

在最大盘首动之前那一刻，被小盘占据的柱组成一个非空集合，且该集合不含 $P,X$。对其中每根柱，考察从初态至该时刻曾在它上面出现过的最大盘号。在这些最大盘号中选最小者 $d$，相应柱记为 $L$。记 $r=d+1,\ k=n-r>0$。于是有两件事成立。

1. 大盘组 $d+1,\ldots,n-1$ 在整条 $U$ 上都不使用 $L$。在末步之前由 $L$ 的选法得出，末步又只用 $P,X$。
2. 令 $A$ 为盘 $d$ 首动前的严格前缀，写 $U=AB$。则 $A$ 中没有编号至少为 $d$ 的盘移动，因为 $d$ 一直在起柱。所有小盘 $0,\ldots,d$ 都在 $B$ 内移动。盘 $d$ 本身按切分即知。对任意 $j<d$，取最大盘首动前 $j$ 所在的柱 $Y$。按 $d$ 的定义，在末步以前曾有编号至少为 $d$ 的盘到过 $Y$。$Y\ne P$，所以该盘到达 $Y$ 一定发生在 $B$ 中。它到达时盘 $j$ 不能在 $Y$，而最后盘 $j$ 在 $Y$，故 $j$ 在 $B$ 中至少移动一次。

盘 $d$ 首动时，其上方诸盘已避开这一步的两端。保留小盘组，照做 $A$，移动盘 $d$，交换该步两端的柱名后倒放 $A$。由于交换时上方诸盘都不在两端，接点一致，得到一条 $r$ 盘整塔转移，故
$$
 H_p(r)\le 2|A|+1. \tag{16}
$$

**源码定位。** [visitor_cut](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L37-L68)、[start_low](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L96-L113)、[找出切口后的两组盘](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L135-L184)。

### 8.3 删柱、重新插入与计费

把 $U$ 投影到大盘组，记路径为 $D$。每枚大盘都动过，且均从 $P$ 出发，整个投影不用 $L$。因此可删去 $L$，用少一柱的归纳假设得到全动路径，其词 $V'$ 是 $D$ 的词的子序列，满足
$$
 4|V'|+g(k)\le4|D|+2p-5,
$$
其中 $p\ge4$ 时 $g(k)=H_{p-1}(k)$，$p=3$ 时 $k=1$ 且 $g(k)=1$。在 $p=3$ 的情形，$k=1$ 来自两柱上不能从整塔启动第二枚盘。

接着把 $V'$ 对应的全动路径按其子序列的位置插入 $B$。具体地，保留 $B$ 的全部小盘动作，删去原大盘动作，在选中的大盘时刻改用新大盘路径的相应一步。新大盘路径的起点可独立选取，所有小盘仍按 $B$ 的初态开始。小盘的合法性只涉及更小的盘，所以不受改动影响。每个保留的大盘时刻，新旧动作的无序柱对相同，小盘仍避开这一对柱。大盘之间又按新路径合法移动。故合成合法，所有盘都动过。大盘动作全在 $B$ 内，因此新词 $V$ 满足
$$
 |V|=|U|-|A|-|D|+|V'|.
$$
这一操作只保留了柱对的次序，无须保留大盘组的原始终态。

由暂存 $r$ 枚、转移 $k$ 枚、再放回的合法构造，
$$
 H_p(n)\le2H_p(r)+g(k).
$$
当 $p=3$ 时中间只有一枚大盘需要一步。综合这些式子及 (16)，
$$
 \begin{aligned}
 4|V|+H_p(n)
 &\le4|U|-4|A|-4|D|+4|V'|+2H_p(r)+g(k)\\
 &\le4|U|+2+(2p-5)\le4|W|+2p-3.
 \end{aligned}
$$
这证明 (15)。

最后取 (5) 的疏散并接上最大盘的首动，得到从整塔出发、全盘启动的路径 $W$，且 $2|W|\le H_p(n)+1$。空塔直接取空路径。由 (15) 得
$$
 4\Gamma_p(n)+H_p(n)\le 4|W|+2p-3\le2H_p(n)+2p-1.
$$
减去 $H_p(n)$ 即得 (14)。

**源码定位。** [动作词与无序柱对](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplay.lean#L14-L49)、[Tower 允许子序列](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplayTower.lean#L14-L19)、[大盘投影与重新插入](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplay.lean#L289-L310)、[clip_upper 与 clip_join](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L70-L133)、[归纳和同盘数比较](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiTowerClip.lean#L186-L279)。

## 9. 对照正式题面

固定的 [Formal Conjectures 定义](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Arxiv/2505.12941/FrameStewart.lean#L38-L58)与 [Solution 的三项定义](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L31-L51)逐行相同。[上游定理声明](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Arxiv/2505.12941/FrameStewart.lean#L112-L113)与 [Solution 中同名定理的声明](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L243-L244)也相同。这里比较的是定义块和定理头，分类属性与辅助例子不在其中。

题面以 $m+1$ 个盘面编码长度 $m$ 的路径，内部用 $m$ 个“盘号、目的柱”编码。相邻盘面只有一个盘换柱时，读出该盘及新柱即可得到一步内部动作。反过来，执行一次内部动作只改变指定盘的位置，合法条件正是更小盘避开两端。对 $m$ 归纳，$m=0$ 时两端相同，非零时拆出第一步并转换剩余路径，即在两种编码间双向保持端点、合法性与**精确**步数，见 [move_iff、path_iff 和 lengths_iff](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L67-L136)。

递推值的差别仅在是否允许暂存零枚，已在第 2 节处理。因此内部的“存在同长度路径，任意路径长度皆不小于它”恰好给出题面的 `IsLeast`，即该值属于可达长度集合且小于等于集合中的所有值。见 [Bridge.least 与两个导出定理](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L229-L255)。题面保留 $n\ge1$ 的条件，而内部结论也适用于零盘。[Challenge](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Challenge.lean#L74-L80) 保留待证题面占位符，Solution 的[导入列表](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Solution.lean#L17-L25)无此题面文件。仅靠占位符的存在或缺失不能代替对依赖和公理的核验。

## 10. 五柱实例与独立有限复算

五柱 $122$ 盘是 $s_5(8)+2=120+2$。第 6 节给出的分组为
$$
 N=1+8+36+122=167,\qquad
 \Phi_5(167)=1+2(255+1793+7935)=19967.
$$
当 $t=7$ 时，$K_7(5)=16382$，故 (12) 要求 $m\ge128\cdot167-16382=4994$。如果 $122$ 盘整塔省下一步，(8) 将给出 $4m\le19967+9-2=19974$，与 $4m\ge19976$ 冲突。

| 五柱原盘数 $n$ | $\ell$ | 偏移量 $e$ | $\Phi_5(n)$ | 增加后 $N$ | $\Phi_5(N)$ | $\Gamma_5(N)$ | $\Gamma_5(n)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 27 | 4 | 7 | 223 | 42 | 575 | 146 | 58 |
| 120 | 8 | 0 | 7423 | 165 | 18943 | 4738 | 1858 |
| 121 | 8 | 1 | 7679 | 166 | 19455 | 4866 | 1922 |
| 122 | 8 | 2 | 7935 | 167 | 19967 | 4994 | 1986 |
| 165 | 9 | 0 | 18943 | 220 | 47103 | 11778 | 4738 |

第一行对应原项目的 [27 盘与 42 盘](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiPropagation.lean#L508-L523)。其余行和附带的[检查程序](check_towers.py)是本次复算。本文对不同分段的统一处理和样例计算是我的推断，不是文献里的原话。

在仓库根目录运行以下命令，仅需 Python 3.10 或更新版本的标准库。

~~~sh
python -B research/2026-12-20/check_towers.py
~~~

程序执行了以下检查。

- 对 $0\le p\le14,\ 0\le t\le13$ 对照 (9) 与二项式和式，在 $p\ge3$ 时检验 (10) 及分组的三个基础恒等式。对 $3\le p\le12,\ 0\le n\le220$ 另按正分割的定义求最小值，与 (3) 对照。
- 对 $3\le p\le7,\ 1\le\ell\le4$ 的每个允许偏移量，分别优先分给低柱数、高柱数，实际生成每组的小盘疏散、最大盘移动和旧路径，检查每一步是否合法、每枚盘是否换柱以及长度是否合式。还对表中五行逐步核验。
- 按第 8 节对选定的整塔路径截取，包含特意让最大盘返回再离开的较长路径。程序保留了原动作的方向，核对了实际新初态与各步。源码中的重新插入只需无序柱对相同。
- 对 $p=3,4,5$ 及 $0\le n\le6$ 做独立广度优先搜索。整塔从单一起点出发。全动距离把所有盘面设为起点，给状态额外记录哪些盘已动，第一次所有盘都动过时的深度就是 $\Gamma_p(n)$。邻边完全由移动规则生成，不用构造公式剪枝。

本次检查通过。有限计算只检查公式、构造与小图极小量，任意盘数的证明仍依赖 (12) 及其区间归纳。
