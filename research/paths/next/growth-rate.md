# 用最短步数刻画路径数的增长

2026 年 12 月 21 日。**这是我的推断，不是文献里的原话。** 沿用[多柱渐近](growth.md)和[五柱渐近](growth-five.md)的记号。这里始终固定 $p\ge4$，令 $N$ 趋于无穷，整塔最少步数记为 $H=\Phi_p(N)$，最短整路总数为 $G_p(N)$。所有柱带标号，起终柱已指定。

## 1. 尖锐的上下极限

令
$$
 B_p(N)=\frac{(\log_2 G_p(N))(\log_2 H)}{H}.
$$
则
$$
 \boxed{
 \liminf_{N\to\infty} B_p(N)=(p-3)L_0,\qquad
 \limsup_{N\to\infty} B_p(N)=(p-3)m.}
$$
对于 $p\ge5$，全部子列极限恰为 $[(p-3)L_0,(p-3)m]$。四柱时全部子列极限恰为
$$
 [m/2,m]\ \cup\ \{L_j:j\ge0\}\ \cup\ \{R_j/2:j\ge0\}.
$$
其中 $L_0$ 约为 $0.948108$，$m$ 约为 $2.301503$。四柱的极限集合确有间隙。例如 $L_1>1.92$，$R_1/2>1.10$，且 $m/2>1.15$，故 $(L_0,1.10)$ 内没有子列极限。

**推论。** 对固定 $p\ge4$，
$$
 G_p(N)=2^{\,\Theta_p(H/\log_2 H)},\qquad G_p(N)^{1/H}\longrightarrow1 .
$$
当 $p,N,S,T$ 已知时，给全部最短路编号即可用 $\lceil\log_2 G_p(N)\rceil$ 个二进位区分每条路径。任何等长编码也至少需要这么多位。因此每步平均所需位数为 $\Theta_p(1/\log H)$，趋于零。这里只讨论编码所需的最少位数，未给出高效的编解码算法。

## 2. 证明

令 $N=s_p(t)+x$，$0\le x\le w_p(t)$，$\beta=x/w_p(t)$。由[分段费用公式](../../2026-12-20/towers.md)，
$$
 H=\sum_{r=0}^{t-1}2^r w_p(r)+2^t x,\qquad
 w_p(t)=\binom{t+p-3}{p-3}.
$$
因为 $w_p$ 是次数 $p-3$、首项系数 $1/(p-3)!$ 的多项式，
$$
 \sum_{k=1}^{t}2^{-k}w_p(t-k)
 =w_p(t)+O_p(t^{p-4}).
$$
确实 $0\le w_p(t)-w_p(t-k)\le C_p k t^{p-4}$，而 $\sum_{k\ge1} k2^{-k}=2$。由此一致地得到
$$
 H=\frac{2^t t^{p-3}}{(p-3)!}\left(1+\beta+O_p(1/t)\right),
 \qquad \log_2 H=t+O_p(\log t). \tag{1}
$$

当 $p\ge5$ 时，令 $D=\binom{t+p-4}{p-4}$，$d=\min(x,w_p(t)-x)$。按较近的端点选择 $U=L$ 或 $R$。由[多柱渐近定理](growth.md)和 (1)，
$$
 B_p(N)=(p-3)\frac{F_U(d/D)}{1+\beta}+o(1). \tag{2}
$$
任意收敛子列都可再取子列使 $\beta$ 收敛。

- 若 $\beta\to0$，则 $L_0\le F_L\le m$。
- 若 $\beta\to1$，则 $2L_0=R_0\le F_R\le m$，分母趋于 $2$。
- 若 $\beta\to b\in(0,1)$，则由 $w_p(t)/D=(t+p-3)/(p-3)$ 知 $d/D\to\infty$。两侧凹上界均趋于 $m$，比值趋于 $m/(1+b)$。

因为 $m\ge R_0=2L_0$，三种情形的极限均在所称区间内。反过来，$F_L$ 为有限凹函数，在 $(0,\infty)$ 连续。在零点也连续，因为均值不超过 $z$ 的分布在正整数上的总权至多为 $z$，故
$$
 L_0\le F_L(z)\le L_0+z(m-L_0).
$$
对每个固定 $z\ge0$，取 $x=\lfloor zD\rfloor$，则 $\beta\to0$，且 $d/D\to z$。这里用到 $D\to\infty$，故要求 $p\ge5$。由 (2) 达到 $(p-3)F_L(z)$。最后取 $x=\lfloor D\sqrt t\rfloor$，则 $\beta\to0$ 而 $d/D\to\infty$，达到 $(p-3)m$。这就填满了整个闭区间。

当 $p=4$ 时，(1) 给出
$$
 B_4(N)=\frac{a_{4,t}(x)}{1+\beta}+o(1).
$$
若 $x=j$ 固定，极限为 $L_j$。若 $t+1-x=j$ 固定，极限为 $R_j/2$。若两种端距均趋于无穷，则由[四柱极限估计](growth-five.md)的 (8)、(9)，分子趋于 $m$。此时 $\beta$ 的任意极限 $b\in[0,1]$ 均可达到，内部取 $x=\lfloor b(t+1)\rfloor$，端点取 $x=\lfloor\sqrt t\rfloor$ 或 $t+1-\lfloor\sqrt t\rfloor$。对任一收敛子列，均可再取子列落入上述一种情形。四柱的极限集合及上下极限遂得证。$\square$
