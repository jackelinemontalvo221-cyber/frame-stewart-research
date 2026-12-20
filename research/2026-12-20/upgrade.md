# 全动路径下界的归纳与依赖核对

本章还原 agolkjaoi 在 [HanoiIntervalUpgrade.lean](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean) 中完成的最后一步，使用[窗口引理](window.md)和[区间链引理](chain.md)。[从全动路径回到整塔](towers.md)的前五节给出所需的基本构造，后半部分再用本章的结论。原证明与本项目此前按五柱盘数逐段推进的证明稿相互独立。

## 1. 归纳命题

柱数 $p$ 和盘数 $n$ 都可为零。全动路径允许任意起终局面，但每枚盘必须至少移动一次。设长度为 $m$。定义
$$
 K_0(p)=K_t(0)=0,\qquad
 K_{t+1}(a+1)=K_{t+1}(a)+2K_t(a+1)+a.
$$

**命题。** 对每个整数 $t\ge0$，所有柱数、盘数及所有全动路径同时满足
$$
 2^t n\le m+K_t(p). \tag{1}
$$

当 $t=0$，每步只移动一枚盘，覆盖所有盘至少需 $n$ 步。现假定第 $t$ 层对每种柱数都成立，置 $v=2^t$。固定 $p$。因后文取柱子集，所以须能对每个 $s\le p$ 调用第 $t$ 层。这就是[上一层假设](chain.md#old)。证明中不会对严格较小的柱数直接假设第 $t+1$ 层。

## 2. 对闭链加强命题

按时间顺序记下每步的两端柱，得到词 $W$。由一条真实的 $n$ 盘全动路径产生时，$|W|=m$。闭链指[区间链](chain.md)的左右外接口均为空集。对任意具有此词的闭链，记其总秩为 $k$、总费用为 $c$。证明下列更强的断言
$$
 2vn\le |W|+c. \tag{2}
$$

这里 $c$ 取整数，不能预先假定它非负。对 $(n,k)$ 按字典序归纳，先比较盘数，再比较秩。两者都是自然数。特别地，减少盘数以后可以使用任何秩的断言。

若 $n=0$，没有可执行的动作，词为空。[空词引理](chain.md#empty)给出 $c\ge K_{t+1}(0)=0$，故 (2) 成立。

若 $n>0$，删除最小盘及其所有动作，得到词 $U$。保留的每一步只减少了阻挡物，其他盘的位置仍由原路径确定，故 $U$ 来自 $n-1$ 盘的一条全动路径。最小盘原来至少动过一次，故 $|U|<|W|$。从最小盘的角度看，保留的每个字母都避开它当时所在柱，删除的每个字母则恰把它从一端移到另一端。于是它的轨迹是[单盘投影](window.md)中的 $\operatorname{Walk}(x,W,U,y)$，其中 $x,y$ 为这枚盘的首末柱，允许相同。

应用[链的单步引理](chain.md#step)，有两种可行的归纳方向。

1. 同一词 $W$ 有另一闭链，秩 $k'<k$ 且费用 $c'\le c$。两侧外部链均可缺省，因为当前是闭链。对 $(n,k')$ 用归纳假设，有 $2vn\le |W|+c'\le |W|+c$。
2. 词 $U$ 有闭链，费用为 $b$。由于两个外接口都空，接口费用均为零，又确实删了动作，所以 $2v\le |W|-|U|+c-b$。对 $n-1$ 盘用归纳假设，有 $2v(n-1)\le |U|+b$。两式相加即 (2)。

两种方向都足够。按盘数和秩归纳到此结束。源码依次为 [peel、zero_emits](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean#L16-L32) 和 [Reduce.closed、chain_bound](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean#L33-L66)。

## 3. 取得初始闭链

若 $n=0$，(1) 由常数非负得到。以下假定 $n>0$，初始局面至少给最小盘分配了一根柱，故 $p>0$。

取全部柱组成 $S$，两侧接口都取空集。用第 $t$ 层和局部起始界，$W$ 及其倒序各有局部上限 $K_t(p)$。这也适用于任意保序子序列能实现的全动路径。取两侧的预算和 $u=2K_t(p)$，中间窗口为整个 $W$，两端的外侧词都为空。两端可各任选 $S$ 中一柱作为未出现的见证，允许选择同一柱。任一切口两侧所需的界由上述两条局部界限制到相应子词获得，即使两边共享一个字母也成立。故[起始窗口](window.md)条件满足。单柱时所需的 $u\ge0$ 也成立。

这一个区间已构成闭链，秩为 $3^p$，费用为
$$
 c=K_{t+1}(p)-2K_t(p)+u=K_{t+1}(p).
$$
代入 (2) 得 $2^{t+1}n\le m+K_{t+1}(p)$，完成外层归纳。见 [first_chain、upgrade](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean#L66-L105) 和 [lines](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L209-L219)。$\square$

## 4. 排查可能的循环依赖

- [供给引理](towers.md#supply)要求存在一条特定全动路径。用 Frame–Stewart **构造上界**即可造出它，无须知道整塔最小距离。
- 局部界和窗口只调用第 $t$ 层。只有链的记账常数中出现了 $K_{t+1}$，它在证明开始前由整数递推独立给出。
- 得到 (1) 后，在[增盘论证](towers.md)中把假定更短的整塔路径嵌入盘数更大的全动路径。新盘数上的 (1) 排除这一假设。原整塔最优性至此才被使用为后续结论。

因此这条路线不需要预先验证一段很长的五柱初值，也没有把本仓库原来尚未完成的条件归约当作定理前提。
