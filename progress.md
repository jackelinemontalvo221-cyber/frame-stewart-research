# Frame–Stewart optimality for five or more pegs

**最优路径结构研究 · 2026 年 12 月 21 日**　[任意柱数统一证明](research/paths/next/all.md)及[研究总览](research/paths/README.md)。对 $p\ge3$，每条最短整塔路径在 $N\ge\binom p2$ 时均按连续盘号成塔，在 $N\ge\binom{p+1}3$ 时每组均在下一组底盘首动前停稳。五柱 98 盘有 96 个带标号中点，120 盘有 6 个。见[复审记录](research/paths/next/review.md)及 A151–A169、B19–B20。[中点、其计数、时序及交织判据已通过 Lean 核验](research/paths/formal/README.md)。[五柱 10 至 120 盘整路数](research/paths/next/count120.md)另用整数递推。研究稿尚未经同行评审。

**论文初稿**　[《多柱汉诺塔整塔最短路径的中点结构与停稳时刻》](output/pdf/shortest-paths-zh.pdf) · [源稿及复现步骤](research/paths/paper/README.md)。

**Research checkpoint · 2026-12-13** · First log assembled from the surviving files and a literature search. There was no earlier progress log in this directory. All original files have been preserved.

**2026 年 12 月 20 日核验**　[agolkjaoi 的外部 Lean 证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)已在本机重编译，并通过导出证明重放与独立题面检查。对于普通全连通汉诺塔，任意 $p\ge3$、任意盘数 $N$ 均有 $d_p(N)=\Phi_p(N)$，其中 $\Phi$ 是 Frame–Stewart 构造费用。参见[核验报告和复现步骤](research/2026-12-20/README.md)、[中文数学证明](research/2026-12-20/towers.md)和[独立 Lean 题面](research/2026-12-20/CheckStatement.lean)。本仓库贡献的是复核、数学重述和交叉检查。 见 A121、B11、C15、D31。以下保留各日期的历史状态。

**历史进度 · 2026-12-16。** 设 $N_p=\binom{p+1}3$，$N$ 为整塔盘数，$n=N-1$ 为疏散盘数。A14、A17、A18、A22、A24 给出至 $N_p+5$ 的推导。A25 将 $p\ge5$ 的候选证明范围推进到 $N_p+6$，其中六柱 39、40、41 盘分别为 273、289、305 步。A19–A20 给出五柱至 35 盘的计算机辅助证明稿。A23 提供该证明中有限计算的纸笔替代。A36 给出五柱整塔至 56 盘的合并稿。A37 至 A57 把五柱候选证明推进到 84 盘。A58–A60 记录复审。A61 至 A112 推进到整塔 120 盘。A116 给出一般情形的条件归约，A120 推进到整塔 121 盘。A21 对更一般的分组给出条件性下界。新增推导尚未形式化或经同行评审，未核实优先权。

**历史稿阅读顺序。** 从[原有 Lean 证明的中文还原](Frame-Stewart-Lean-2026-12-08/Frame-Stewart-H1-完整中文证明.md)开始，再看[五柱至 35 盘的完整研究稿](research/五柱汉诺塔-至35盘的最优性证明.md)及 A23。要继续研究一般柱数，先读 A15 和[各组用柱齐全的证明](research/general/所有组用柱齐全的斜率八.md)，再读[第四个相邻盘数](research/general/第四个相邻盘数.md)、[第五个相邻盘数](research/general/第五个相邻盘数-候选.md)和[第六个相邻盘数](research/general/第六个相邻盘数-候选.md)。五柱方向续读 A26–A120 和 D30。

**Scope.** Ordinary unrestricted Hanoi moves on the complete graph of pegs. A move transfers one top disk onto an empty peg or a larger disk. The search covered the algorithm, exact ranges, lower bounds, critical configurations, computational verification and closely related claimed proofs. It used the supplied documents, journal and author pages, arXiv and public formalizations. This is a dated search record, with no claim of exhaustive coverage or priority.

**Provenance.** “Notes” refers to the local feasibility report (推广到n柱汉诺塔-可行性分析, PDF and DOCX, not distributed). The [original four-peg paper](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/) takes precedence over the local partial translation. The report is chronological. Read its opening summary and §15 before the obsolete status table on PDF p. 23. The label **project deduction** means “这是我的推断，不是文献里的原话”. Proofs, external reports and proposed directions are distinguished below.

## (a) 已严格证明 · Established results

### A1. Notation and the algorithmic upper bound

Let $p\ge3$, and write $[n]=\{0,\ldots,n-1\}$, smallest disk first. Let $d_p(N)$ be the true distance between two distinct perfect $N$-disk towers. The Frame–Stewart algorithm gives $d_p(N)\le\Phi_p(N)$, where $\Phi_p(0)=0$, $\Phi_p(1)=1$, $\Phi_3(N)=2^N-1$ and, for $p\ge4$, $N\ge2$,

$$
\Phi_p(N)=\min_{1\le k<N}\bigl(2\Phi_p(k)+\Phi_{p-1}(N-k)\bigr).
$$

For each split, park the $k$ smallest disks on a spare peg, move the remaining stack without using that peg, then restore the parked stack on the destination. This realizes the displayed cost by induction. For three pegs the first and last moves of the largest disk force two transfers of the smaller tower, and a single move of the largest disk suffices between those transfers.

For $j\ge0$ define $S_p(j)=\binom{j+p-3}{p-2}$, $\nu_p(i)=\max\{j:S_p(j)\le i\}$ and $w(i)=2^{\nu_p(i)}$. We use the convention $\binom ab=0$ for $0\le a<b$. The known solution of the **algorithmic recurrence** is

$$
\Phi_p(N)=\sum_{i=0}^{N-1}w(i),\qquad
S_p(j+1)-S_p(j)=\binom{j+p-3}{p-3}.
$$

The original problem is Stewart (1939), Problem 3918. The solutions of Frame and Stewart and Dunkel's editorial note appeared in the American Mathematical Monthly 48 (1941), 216–219, as documented in [Hinz, Dudeney and Frame-Stewart Numbers, references 6–7](https://www.mathematik.uni-muenchen.de/~hinz/dudeney_frame_stewart.pdf). For the recurrence and its solution see [Klavžar, Milutinović & Petr (2002), Theorems 4.6 and 5.1](https://users.fmf.uni-lj.si/klavzar/preprints/Frame-Stewart-scan.pdf) and [Grosu, §2, equation (2)](https://arxiv.org/pdf/1508.04272). Equivalence of the seven algorithmic formulations in the 2002 paper leaves optimality among arbitrary paths a separate question.

### A2. Exact evacuation identity

For a configuration $u$ let $V_p^B(u)$ be its minimum distance to a configuration in which every peg of $B$ is empty. During the path all pegs are available. Write $a^n$ for the perfect tower on $a$, and for distinct $a,b$ put

$$
V_p(n)=V_p^{\{a,b\}}(a^n),\qquad T_p(n)=\frac{\Phi_p(n+1)-1}{2}.
$$

**Statement.** For all $n\ge0$, $d_p(n+1)=2V_p(n)+1$. Hence $V_p(n)\le T_p(n)$, and the Frame–Stewart conjecture at $N=n+1$ is equivalent to $V_p(n)\ge T_p(n)$.

**Proof.** In a transfer from $a$ to $b$, consider the first move $a\to c$ and last move $e\to b$ of the largest disk. Before the first, the smaller disks have vacated $a,c$. After the last, read the path backwards from $b$ to see an evacuation of $b,e$. Peg permutations preserve legality and length, so each exterior segment costs at least $V_p(n)$. The two segments are disjoint and at least one move separates them. Conversely, follow an optimal evacuation of $a,b$ while leaving the largest disk underneath the stack. Move it directly from $a$ to $b$. Reverse the evacuation with $a$ and $b$ interchanged. The evacuation endpoint is fixed by the interchange since both pegs are empty of smaller disks. The reversed path is legal above the largest disk and finishes the transfer. Combining the two bounds proves the identity. The remaining assertions follow from A1.

This completes the reverse direction of Notes §2. It also forces **exactly one** move of the largest disk on every shortest corner-to-corner path, since two would exceed the identity. It says less about arbitrary intermediate endpoints. See [Korf & Felner (2007), §2](https://ijcai.org/proceedings/2007/0374.pdf), [Jörgensen (2012), pp. 3–4](https://arxiv.org/pdf/1204.4411v2), [Hinz & Parisse (2026), Lemma 2](https://doi.org/10.1080/00150517.2026.2671204) and [the public Lean reduction, lines 305–340](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-frame-stewart-conjecture.R1.lean#L305-L340).

### A3. Projection, checkpoints and boundary cases

**Deletion.** Project a path onto any subset of disks, compressing their labels in increasing order. The resulting path is legal after removing repeated states. Its length equals the number of moves of the retained disks. Indeed, absence of smaller disks from the source and target of each retained move persists after deletion. Every required empty peg at every checkpoint stays empty. Thus ordinary distances, evacuation costs and costs with prescribed intermediate empty pegs cannot increase. For disjoint subsets one may **sum** projected lower bounds when each is charged solely to moves of that subset. The same statement for different projections counting the same moves would require an extra argument. See Bousch §5 and Notes §7.1.

**Largest disk.** For target $B$ and smaller-disk restriction $u'$, if the largest disk starts outside $B$, then $V_p^B(u)=V_p^B(u')$. Projection gives one inequality. For the other, leave the disk at the bottom and play an optimal path of the smaller disks above it. If it starts on $a\in B$, its first move to $c$ instead gives

$$
V_p^B(u)\ge 1+\min_{c\ne a}V_p^{\{a,c\}}(u').
$$

The prefix must vacate $a,c$ before the move. For a cut at its **last** move $e\to c$, one has $c\notin B$ and the smaller-disk state $x$ there avoids $e,c$. The path costs at least $d(u',x)+q+V_p^B(x)$, where $d$ is smaller-disk distance and $q$ counts moves of the largest disk. This follows by projecting the prefix and suffix separately. With $q=1$ one must require $e=a$. With $q\ge2$ retain at least two moves. These are the structural bounds of Notes §8, independent of the proposed induction.

**Two stages.** For $B=\{a,b\}$ let $W^a(u)$ minimize the cost of first vacating $a$ and some $c\notin B$, then ending with $B$ vacant. It satisfies

$$
W^a(u)\ge V_p^B(u),\qquad
W^a(u)\ge\min_{c\notin B}\min\{V_p^{\{a,c\}}(u)+1,\;V_p^{\{a,b,c\}}(u)\}.
$$

Every admissible path reaches the final target. If $b$ is occupied at the checkpoint, at least one more move is necessary. Otherwise the checkpoint already avoids three pegs. This proves both assertions (Notes §10.2).

**One-move disks and the tower case of H.** Every disk of an initial tower moves at least once in an evacuation. A disk moving only once must land on a peg empty of all disks at that moment. Larger disks have yet to leave the source, and smaller disks cannot support it. Its final peg is then unavailable for any later one-move disk. Thus at most $p-2$ disks move once and $V_p(n)\ge\max\{n,2n-p+2\}$. This matches A1–A2 through $N\le\binom p2$ by summing the first three levels of $w$. For $p\ge4$, $n=p-2$, moving each disk to its own allowed peg gives $V_p(n)=n$. With three prescribed empty pegs including $a,b$, there are only $p-3$ possible final pegs, so at least $n+1$ moves are needed. This proves exactly the tower base case of Notes §14.3.

### A4. What the set potential really certifies

Write $w_L(i)=2^{\min(\nu_p(i),L)}$, $A_L(n)=\sum_{i<n}w_L(i)$ and

$$
c_p(L)=\frac{\Phi_p(S_p(L+1))+1}{2}-2^L,\qquad
\Psi_p(E)=\max_{L\ge0}\left(\sum_{i\in E} w_L(i)-c_p(L)\right).
$$

**Calibration against the target** (Notes §3, algebra checked here). For $L\ge0$, $c_p(L)=\max_{n\ge0}(A_L(n)-T_p(n))$, and $\Psi_p([n])=T_p(n)$ for every $n$. This includes $c_p(0)=0$.

**Proof.** The forward difference of $A_L-T_p$ at $n$ is $w_L(n)-2^{\nu_p(n+1)-1}$. The level can increase by at most one. The difference is nonnegative before $n=S_p(L+1)-1$, zero from there through $S_p(L+2)-2$, and negative thereafter. At the first indicated maximizer $s=S_p(L+1)-1$, one has $A_L(s)=\Phi_p(s+1)-2^L$. Subtraction yields the displayed $c_p(L)$. The maximizing intervals $[S_p(L+1)-1,S_p(L+2)-1]$ cover all nonnegative integers. Hence at every $n$ one level is tight and no level exceeds $T_p(n)$. For a finite set $E$, large $L$ leave the weights unchanged and the constants are nondecreasing by their maximum formula, so the maximum is attained.

For four pegs, [Bousch (2014)](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/) proves $V_4^{\{a,b\}}(u)\ge\Psi_4(u^{-1}(a))$ in Theorem 2.9, derives optimality in Corollary 4.1, and identifies the monotone envelope in Lemma 5.1. The proof above gives only the tower calibration for other peg counts. The missing comparison with actual evacuation costs is B1.

### A5. Relevant external results and their scope

| Source | What is available for this project |
|---|---|
| [Majumdar (1996), §2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/694840EC7758F88854744576A287118E/S033427000000059Xa.pdf/div-class-title-generalized-multi-peg-tower-of-hanoi-problem-div.pdf) and [Klavžar & Milutinović, Simple explicit formulas](https://users.fmf.uni-lj.si/klavzar/preprints/gth-formulas.pdf) | Dynamic programming, formulas and minimizing splits. A lower bound on arbitrary legal paths requires a separate argument. |
| [Szegedy (1999)](https://doi.org/10.1007/3-540-49116-3_33) and [Chen & Shen (2004), Corollary 1 and Theorem 3](https://userweb.cs.txstate.edu/~xc10/papers/frame.pdf) | An essential path moves every disk at least once, with start and end free. For fixed $p$, $\log_2 d_p(N)\sim((p-2)!\,N)^{1/(p-2)}$. The asymptotic statement loses the exact constants at a level transition. Szegedy's method was checked through Chen–Shen and Grosu. |
| [Grosu (2016), Theorems 3, 5 and §3](https://doi.org/10.37236/5503) · [text](https://arxiv.org/pdf/1508.04272) | An application of Bousch's ideas to general lower bounds. For $p\ge4$, $N-1=S_p(m)+S_{p-1}(t)+r$, $m\ge t\ge0$, $0\le r<\binom{t+p-4}{p-4}$, the bound is $d_p(N)\ge(m+t)2^{m-2(p-2)}$. For four pegs and $N\ge3$ the minimum essential length is $3+(\Phi_4(N)-5)/4$. Its endpoint restrictions differ from those of $V_p$. |
| [Aumann, Götz, Hinz & Petr (2014)](https://doi.org/10.37236/4252) | Largest-disk moves for general endpoints. Relevant to cutting paths between intermediate configurations. The corner identity A2 needs no hypothesis about such paths. |
| [Korf & Felner (IJCAI 2007)](https://ijcai.org/proceedings/2007/0374.pdf) | Four pegs through 30 disks by heuristic search, with complete breadth-first searches at 21 and 22. The paper credits Bode & Hinz (1999) for middle-state symmetry. This corrects the authors and search method in Notes §12.5. |
| [Hinz & Petr (2016), Proposition 1](https://doi.org/10.1016/j.endm.2016.05.038) · [independent citation in Hinz & Parisse (2026)](https://doi.org/10.1080/00150517.2026.2671204) | Published computational solution of Dudeney's five-peg **20-disk transfer**, $d_5(20)=111$. Thus $V_5(19)=55$ by A2. The publisher abstract and later citation were checked. The original computation was not rerun. |
| [Hinz, Klavžar & Petr (2018), second edition](https://link.springer.com/book/10.1007/978-3-319-73779-9) and [Théry (ITP 2021), §4](https://doi.org/10.4230/LIPIcs.ITP.2021.31) | The book's Chapter 5 is the standard reference, checked here through its public description and published citations. Théry treats the four-peg argument in Coq. |
| [Hinz & Parisse (2026), §§2–3](https://www.tandfonline.com/doi/full/10.1080/00150517.2026.2671204) | Confirms the general open status in the journal literature reviewed, the one-move largest disk and the elementary lower bound $4N-2p+1$ for $N\ge p$. The December formal work below is later. |

### A6. A finite range backed by a public Lean proof

**External formal result, December 2026.** The [problem statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-frame-stewart-conjecture.lean) encodes the usual legal moves, minimum path length and FS recurrence. The [R1 reduction, merged 5 December](https://github.com/lefttosolve2/open-math-agents/pull/176021) handles $N\le\binom p2$ and the algorithmic upper bound. The [H1 proof, merged 8 December](https://github.com/lefttosolve2/open-math-agents/pull/224338) gives

$$
p\ge5,\qquad \binom p2<N\le\binom{p+1}3
\quad\Longrightarrow\quad d_p(N)=\Phi_p(N)=8N-2p^2+1 .
$$

**Verification level.** The statement, reduction, key definitions and concluding proof were inspected, as was the [successful compile and axiom audit](https://github.com/lefttosolve2/open-math-agents/actions/runs/47898039896/job/146905811891). No local Lean rebuild or peer review is claimed. The master statement has a placeholder for the open problem. The separate H1 declaration proves only the indicated interval. The [tracker](https://lefttosolve.com/p/wpc-frame-stewart-conjecture) lists H2, above that interval, as open. The label H1 in this repository is unrelated to the local Lemma H.

**How the bound works.** For any evacuation of a tower let $m_i$ count the moves of disk $i$ and $a_j$ count the disks with $m_i=j$. The R1/H1 argument uses

$$
a_1\le p-2,\qquad a_2\le\binom{p-1}{2},\qquad
a_1+a_2+a_3\le\binom p2-1 .
$$

The first bound is A3. For the second, each two-move disk visits two distinct nonsource pegs, first temporarily and then finally. Two disks cannot use the same unordered pair. The smaller disk departs the source first. If both visit the pair in the same order, the smaller disk must vacate the temporary peg first and then blocks the common destination. With opposite orders, if the smaller disk moves to its final peg before the larger disk starts, it blocks the larger disk's first move. Otherwise the smaller disk is still on the larger disk's destination at the latter's first move. The larger disk cannot finish first, and if the smaller disk finishes first, it traps the larger disk beneath it.

The key input for the third bound is the [three-move capacity theorem](https://github.com/lefttosolve2/open-math-agents/blob/19288afdf9bc42d01f4541c143004640aef9d855/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2530-L2565). Starting with a tower and ending off the source, if each disk moves at most three times, there are at most $\binom p2$ disks. Project onto the disks with $m_i\le3$, insert an extra largest disk beneath the initial tower and append its one move to the other forbidden peg. This gives the third bound. Therefore

$$
\begin{aligned}
4n-\sum_i m_i
&\le 3a_1+2a_2+a_3\\
&=2a_1+a_2+(a_1+a_2+a_3)\le p^2-4 .
\end{aligned}
$$

This supplies $V_p(n)\ge 4n-p^2+4$ for **all** $n$. Only agreement with the FS target is restricted to the indicated linear regime and its boundary. See the [final derivation](https://github.com/lefttosolve2/open-math-agents/blob/19288afdf9bc42d01f4541c143004640aef9d855/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2657-L2858).

**Feature worth reusing.** The Lean proof tracks both positions and moves already spent. For paths capped at three moves per disk, it considers sets of nonempty nonsource pegs that include those holding a disk that has exhausted its moves. Its score rewards empty pegs and usable peg pairs and subtracts penalties for stack heights and returns to the source. The maximized, truncated score plus twice the number of disks already started never increases from $p(p-1)$. See [the definitions](https://github.com/lefttosolve2/open-math-agents/blob/19288afdf9bc42d01f4541c143004640aef9d855/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L659-L743) and [the step inequality](https://github.com/lefttosolve2/open-math-agents/blob/19288afdf9bc42d01f4541c143004640aef9d855/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2402-L2436). This explains how two paths reaching the same configuration can leave different possibilities for the remaining moves.

### A7. 五柱 20 盘，$\delta=0$ 时三枚一步盘的位置限制

**项目推导，2026-12-14（UTC）。** 以下以 1 为最小盘编号，盘号比 A1 的下标大 1。假定存在长度不超过 62 的疏散路径，且 $a_1=3,a_2=6,a_3=0$。设一步盘依次为 $X<Y<Z$，最终落在 $x,y,z$，另一根需空出的柱为 $b$。则 $X\ge11,\ Y\ge17,\ Z=20$。

**证明。** 一步盘永久占据落柱底部，三根允许柱各一枚。由 A6，每一无序工作柱对恰有一个两步盘。每个两步盘首次离开源柱必须落在空柱上，最终落在对应一步盘上方。因而从一根允许柱移向另一根时，前者的永久底盘必须晚于后者到位。六条方向为 $y,z,b\to x$，$z,b\to y$ 和 $b\to z$。三枚终点为 $x$ 的两步盘都比 $X$ 小，且在 $X$ 离开源柱时分别占住 $y,z,b$。同一临时柱上的两个两步盘的停留区间不能重叠，先落入的盘必须更早完成。若 $b$ 或 $z$ 上终点为 $y$ 的盘先于终点为 $x$ 的盘出发，就必须在 $X$ 出发前落到已有 $Y$ 的 $y$ 上，与 $Y>X$ 矛盾。对 $b$ 上终点为 $z$ 的盘同理。于是三批盘分别在 $X$ 前、$X,Y$ 之间、$Y,Z$ 之间首次出发。$Z$ 到位后已无允许柱能容纳更大盘，故 $Z=20$。

$X$ 到位后，更大的盘尚未启动且不能再用 $x$。将路径投影到这 $s=20-X$ 枚盘，得到四柱疏散。它们包含两枚一步盘、三枚两步盘和 $s-5$ 枚至少四步盘。全程各盘超过四步的总量 $E\le3$，故 $V_4(s)\le 2+6+4(s-5)+3=4s-9$。由 Bousch 的四柱定理和 A2，$V_4(10)=32>31$，此后每增一盘的增量至少为 8。因此 $s\le9$。对 $Y$ 之后的 $t=20-Y$ 枚盘，$x,y$ 都不能用，三柱疏散要求 $2^t-1$ 步，而可用至多 $1+2+4(t-2)+3=4t-2$ 步。$t=4$ 时 $15>14$，此后左侧增量至少为 16，故 $t\le3$。这仅缩小了 D2 的候选范围。

### A8. H1 的完整中文数学证明

已将 R1 与 H1 逐段还原为[中文证明](Frame-Stewart-Lean-2026-12-08/Frame-Stewart-H1-完整中文证明.md)，含 §5–7 的三步容量定理全分支及源文件行号。正文把有序活跃柱对和势函数同时除以 2，重排了内部移动中“落柱为空且原柱不空”一支。等价变形见正文式 (6) 和 §7.3。这是对已存源码的数学重述，不是新增的上游形式化结果。

### A9. D2 已证明，排除 $\delta=0$

独立完整推导已放在 [D2.md](research/delta/D2.md)，包括下述反向投影的时间顺序核查。**命题。** 五柱 20 盘疏散若有三枚一步盘、六枚两步盘、零枚三步盘，长度至少 63。特别地，在每盘至多七步时 $E\ge4$。

**证明。** 假设总长度至多 62，沿用 A7 的记号。$X$ 移动时，$y,z,b$ 三柱的底盘分别是第一批三个终归 $x$ 的两步盘，按大小记为 $t_1<t_2<t_3$，所在柱为 $P_1,P_2,P_3$。它们必须按 $t_3,t_2,t_1$ 的顺序转入 $x$，且均在 $Y$ 移动前完成，因为 $y$ 必须腾空给 $Y$，$z,b$ 必须腾空给第二批。第二批两枚终归 $y$ 的两步盘也都在 $Z$ 前转入 $y$，记最后一个转入时刻为 $T$。

在 $X$ 前有 $k=X-4\ge7$ 个其余盘。对每个这样的盘 $d$，记在 $X$ 移动前后的步数为 $u_d,v_d$。它在 $X$ 移动时处于某枚 $t_i$ 上方，故 $u_d\ge2$。它必须在 $t_i$ 转出前离开，不能直接永久落在 $x$ 挡住 $t_i$，而 $y,z$ 的永久底盘还未到位，故 $v_d\ge2$。前段是 $k+3$ 盘的疏散，$3+\sum u_d\ge4k-9$。以十一枚高计数盘每枚四步为基准，全程仅有三步额外预算，故 $2k-12+\sum(v_d-2)\le3$，即 $k=7,\sum v_d\le15$。

若 $v_d=2$，其末次移动必须到 $x$ 且至迟在 $T$ 时已完成。否则，终归 $y,z$ 需等到 $T$ 之后，但 $Y$ 移动时它已离开 $P_i$，且不能一直待在 $x$ 挡住 $t_i$，只可能压住 $z,b$ 上一枚需在 $T$ 前后转入 $y$ 的第二批盘，必须在该盘转入之前再动。若终归 $x$ 而在 $Y$ 时尚未到位，同一约束要求它在 $T$ 之前到位。

$X$ 之前十盘在 $X$ 之后至多共动 18 次。若曾齐聚 $x$，倒放这十盘从 $X$ 到齐聚时刻的移动就是一次至多 18 步的疏散，违反 $V_5(10)=19$。因此必有唯一的 $e$ 满足 $v_e=3$ 且终点在 $y,z$，其末次移动在 $T$ 之后。$Y$ 移动时 $e$ 若在 $x$，已经至少动两次，否则阻碍自己原来压住的 $t_i$，它将留到 $T$，又导致十盘齐聚。故 $Y$ 移动时 $e$ 必压着第二批盘，恰动一次，落在某柱 $P_j$，之后尚需让路和最终落位。$t_j$ 已在 $e$ 抵达之前转走，$t_i$ 在 $e$ 离开之后才转走，所以 $j>i$。

倒放另九盘在 $X$ 之后的路径，它们从 $x$ 上整塔出发，以原起柱与 $x$ 为空结束。三枚一步盘为 $t_1,t_2,t_3$，六个柱对全部用尽。A7 的方向规则强制有一盘 $d$ 在正向后段走 $P_i\to P_j\to x$。由于 $d<t_i$，它在 $t_i$ 转走前离开 $P_i$ 且在其后才能落到 $x$。在 $t_i$ 转走时，$e,d$ 均从同一柱 $P_i$ 各动一次到达同一柱 $P_j$ 并尚未离开。小者在原柱必先出发，大者在目标柱却不能压住小者，矛盾。

### A10. 三枚一次盘时无需假设 $\delta=0$

这是我的推断，不是文献里的原话。**命题。** 五柱 20 盘疏散若有三枚一次盘，则总长 $M\ge63$。以下给出证明，另见[逐步推导和有限表](research/weighted/三枚一次盘.md)。

若 $M\le62$，由 A6 删除一盘知每盘至多动七次。设一次盘 $h<l<20$ 分别落在 $x,y,z$，时刻为 $H,L,R$。最大一次盘必为 20，否则三个柱底均无法接纳最大盘。源柱、另一禁柱记 $A,B$。将其余盘按大小分为 $I=[1,h-1]$、$J=[h+1,l-1]$、$K=[l+1,20]$，大小为 $a,s,t$，这里 $K$ 包含 20。$I$ 在 $H$ 前后的步数为 $P,Q$，$J$ 在 $L$ 前后为 $U,W$，$K$ 总步数为 $D$。所以 $M=P+Q+U+W+D+2$。$K$ 只能在三柱上整塔转移，故 $D\ge2^t-1$，最小盘至少动 $2^{t-1}$ 次（在最大盘首动前、末动后各要转移一次其余整塔，归纳），故 $1\le t\le3$。

由 A6 与 A3，$P\ge f(a)=\max(a,2a-3,4a-21)$。在 $H$ 时 $I$ 只在 $y,z,B$ 上，后面都要让路。后段只动一次的盘同一原柱不能去同一终柱，否则小盘先到会挡住大盘。从 $y,z,B$ 出发最多分别有 $1,2,3$ 个可用终柱，因为 $l,20$ 必须先后落底。故 $Q\ge2a-6$。大于 $h$ 的盘全程不用 $x$，所以 $M\ge F+V_4(20-h)$，其中 $F=f(a)+2a-5$。代入 A2 和 Bousch 四柱定理，$h=1,\ldots,18$ 的下界依次为 $139,126,113,100,88,76,72,68,64,60,58,60,62,64,66,70,74,78$。仅需 $h=10,11,12,13$。

在 $L$ 时，$J$ 只在 $z,B$，$U\ge V_4(s)$，若只占一柱则 $U\ge\Phi_4(s)$。$t=1$ 时由原柱与终柱对计数 $W\ge2s-3$；$t\ge2$ 时 $R$ 前必须把更大的 $K$ 中除 20 外的盘放在 $B$，因此 $z,B$ 都要在 $R$ 前清空，后段一次者只能去 $y$，故 $W\ge2s-2$，只占一柱时 $W\ge2s-1$。将这些界代入 $M\ge F+U+W+2^t$，取 $s=19-h-t$。四个候选 $h$ 下，$t=1$ 时下界均为 63，$t=2,3$ 且只占一柱时分别至少 66、64。因此 $t\ge2$ 且 $J$ 占两柱。$I$ 原来的三柱在 $L$ 前都已腾出，后段只动一次者只能去 $x$，$Q\ge2a-3$。将初始下界加三，只剩 $h=11$。若 $t=2$ 则 $M\ge19+17+1+12+10+4=63$，只剩 $l=17,s=5,t=3$。

现在 $P,Q,U,W,D$ 分别至少为 $19,17,8,8,7$，总余量至多 1。$H$ 以后十枚 $I$ 盘从未齐聚 $x$，否则逆转至 $H$ 是至多 18 步的十盘疏散，违反 A6。每枚 $I$ 在 $H,L$ 间已动至少一次。$Q\le18$ 说明它们后段各至多动两次，唯一可能的例外是一枚动三次的 $e$，此时恰有三枚各动一次，分从三柱转入 $x$，且 $U=8$。只要 $U=8$，五枚 $J$ 盘在 $L$ 前恰有两枚一次、三枚二次。由 A6 三对用尽，两枚一次盘中的第一枚落底之前，另外两根工作柱已各有一枚比它小且等着去它那里的二次盘。故原来三柱上的 $I$ 均已动过。若 $L$ 时某枚 $I$ 在 $z,B$，它到达该处还要在相应 $J$ 柱底落下后再动一次。若例外 $e$ 在 $L$ 时位于 $x$，它也至少已动两次，否则它与原柱那枚后段一次盘直接去 $x$ 时互相阻碍。故 $L$ 时各 $I$ 盘至多还动一次。

若 $W=8$，五枚 $J$ 盘后段有两枚分别从 $z,B$ 直达 $y$。设较晚到达时刻为 $T<R$。在 $L$ 时压在它们上方的所有 $I$ 盘都要在 $T$ 前离开，且只能永久去 $x$，否则阻挡 $T$ 或 $R$。当时已在 $x$ 的 $I$ 盘也不能在 $T$ 前永久去别处，遂在 $T$ 齐聚。若 $W=9$，则 $U=8,Q=17$。$L$ 时在 $z,B$ 的 $I$ 盘至少已在后段动过两次，没有余步让路，故 $L$ 时已齐聚。两种情形均矛盾。

### A11. 最短路径的两枚一次盘分支及五柱 21 盘

这是我的推断，不是文献里的原话。详见[两枚一次盘证明](research/delta/a1-two.md)。**结论。** $V_5(20)=63$，故 $d_5(21)=127$。这是纸笔论证，未在 Lean 中形式化，也未确认文献优先权。

**证明。** 从所有疏散中取一条最短路，假设长度至多 62。D1 与 A6 给出 $\delta+E\le3$，从而一次盘至少两枚，至多三枚。A10 排除了三枚。最大盘若首次去允许柱，后续移动均可删去，因为不影响小盘。若首次去 $B$，则删去这一步，并把其后的 $A,B$ 对调，因当时两柱都无小盘且终点仍须空出两柱，得到更短路径。因此两枚一次盘为 $X<Y=20$，落在 $x,y$，余下允许柱记 $z$。预算只允许 $(a_2,a_3)=(6,1),(6,0),(5,2)$，第三种每盘至多四次。

在非源柱之间，把一柱上唯一的盘移至空柱可由交换整个前缀的两柱省去。因此两次盘的第二次移动必落在较大盘上。定义一根柱的固定时刻为末态底盘的最终落位时刻，末态空柱取无穷。每枚两次盘从晚固定的临时柱去早固定的终柱，它首次落在空柱，去终柱时该处底盘已固定。共用一根临时柱的两次盘按终柱固定时刻先后抵达，因为前一个终柱的两次盘小于其底盘，必须在该柱固定之前出发，而后一个终柱的两次盘要到较晚固定后才能离开。另有一条限制，盘 $d$ 首动后直到 $d+1$ 首动前不会再移动。回源可删往返，换非源柱可交换前缀消步。于是若 $z$ 非空，其底盘 $D$ 至少移动三次，$D,D+1$ 须在 $D$ 最终固定前先后首动到两根不同非源柱。

若六对全用，$z$ 在 $y$ 后固定会要求 $B\to z$ 的两次盘在 $Y$ 首动后才出发，不可能。若 $z$ 最先固定，去 $z$ 的三枚两次盘在 $D$ 首动前至固定后一直占住 $x,y,B$。若 $z$ 第二个固定，则 $y,B$ 两根临时柱要先释放去 $x$ 的盘，故 $D>X$，同一时段 $x$ 有 $X$，$y,B$ 有等着去 $z$ 的两次盘。都不够两根非源柱。故只剩五对。

先给一条可复用的估计。若 $x$ 最先固定，有三枚两次盘去 $x$ 且均在下一柱固定前释放，在 $X$ 首动时它们各为一柱的底盘。其余 $k=X-4$ 枚小盘已至少动两次，之后至少还动两次，因为离开原柱必须早于其底盘释放，若直接永久去 $x$ 就挡住它，而别的终柱尚未固定。每盘至多四次，故前后各两次。由 A6，$3+2k\ge4(k+3)-21$，即 $k\le6$。大于 $X$ 的盘不用 $x$，由 Bousch 定理和 A2，$V_4(g)\ge32+8(g-10)$ 对 $g\ge10$ 成立。故 $M\ge7+4k+V_4(16-k)\ge87-4k\ge63$。

- 若 $z$ 首先固定，只能有两枚两次盘去 $z$，否则 $D,D+1$ 缺落点。其余三对为 $y\to x,B\to x,B\to y$。去 $z$ 的盘中至少一枚与去 $x$ 的盘共用临时柱，故 $D<X$。余下三枚两次盘均大于 $D$，否则其一也会在 $D,D+1$ 首动时占柱。投影到 $g=20-D$ 枚较大盘。取一枚去 $z$ 的两次盘的临时柱 $u$，在 $D$ 固定前该投影从未用 $u$，固定后不用 $z$，固定瞬间两柱同时空。将前段 $u,z$ 对调，得到一条四柱疏散，终点未变。因有两枚一次盘和三枚两次盘，$V_4(g)\le4g-12$，故 $g\le9$。在 $D$ 首动时，除等着去 $z$ 的两枚盘外尚有 $k=17-g\ge8$ 枚小盘。压着两枚等待盘的小盘必须先离开，又不能永久去 $z$ 堵路，另两根柱尚未固定，因为等待盘须在 $X$ 首动前给 $X$ 或去 $x$ 的两次盘让位。剩下一柱的小盘须在 $D+1$ 首动前离开，此时连 $D$ 都未固定。故这 $k$ 盘均至少还动两次，前段各至多两次。由 A6，$2+2k\ge4(k+2)-21$，即 $k\le7$，矛盾。
- 若依次固定 $x,z,y$，去 $z$ 的两对不能全有。否则至少一对的源柱也要发送去 $x$ 的盘，故 $D>X$，与六对情形一样缺落点。故恰缺这两对之一，$x$ 三对俱全。唯一去 $z$ 的盘在 $X$ 后首动，所以 $D>X$。它与 $D,D+1$ 的首动用尽其余三柱，都早于 $z$ 固定，迫使去 $x$ 的三枚盘都先释放，适用上段估计。
- 若先固定 $x,y$，$z$ 更晚固定或终态为空，$B\to y,B\to z$ 不能同时存在，否则后一盘的首动晚于最大盘首动。因此恰缺这两对之一，去 $x$ 的三枚盘必须分别为 $Y$、$z\to y$ 的盘和 $B$ 上余下的两次盘让位，都在 $Y$ 首动前释放，再用上段估计。

因此 $V_5(20)\ge63$。把最小十盘用五柱 31 步移到一旁，余下十盘用四柱 32 步疏散即可达到，A2 给出整塔结果。

### A12. 从单个盘数向上平移

**项目推导。** 若 $n\ge k\ge\binom p2-1$，则 $V_p(n)\ge V_p(k)+4(n-k)$。由 A6 至多 $\binom p2-1$ 枚盘移动不足四次。取包含它们的任意 $k$ 枚盘，投影后至少要 $V_p(k)$ 步，被删掉的每盘至少四步。特别地，A11 给出对所有 $n\ge20$ 的 $V_5(n)\ge4n-17$，即 $N\ge21$ 时 $d_5(N)\ge8N-41$。

### A13. 一次盘占满允许柱时的一般分组法

这是我的推断，不是文献里的原话。见[详细推导](research/general/满额一次盘.md)。记 $R_q=\binom q2$，$N_p=\binom{p+1}3$。对恰有 $p-2$ 枚一次盘的任意疏散路径，令 $G=M-(4n-p^2+4)$。则 $G\ge2(n-N_p+1)$，且 $n=N_p$ 时 $G\ge4$。

**证明。** 一次盘按大小记 $h_p<\cdots<h_3=n$，分别在时刻 $H_q$ 落在 $x_q$。取 $h_{p+1}=0$。夹在 $h_{q+1},h_q$ 间的组有 $k_q$ 枚盘，只能使用 $A,B,x_q,\ldots,x_3$。在 $H_q$ 时它们都在 $S_q=\{B,x_{q-1},\ldots,x_3\}$ 上，此前和此后各至少动一次，因各柱都将腾空。分别记前后段总步数为 $P_q,Q_q$，只动一步的枚数为 $u_q,v_q$，超过两步的总量为 $E_q,F_q$。减去共同基准 $2k_q-q+2$，前后段余量为 $\alpha_q=q-2-u_q+E_q\ge0,\ \beta_q=q-2-v_q+F_q$。

所有后段只动一次者的起终点无序对跨组也互异。按 $x_p,\ldots,x_3,B$ 排序，只能从晚柱移向早柱，因为起柱尚待腾出，终柱一次盘须先落下。同组重对时小盘先到，挡住大盘。跨组重对时，较晚一组只能去不早于本组一次盘落定的柱，故较早一组的小盘在较晚一组的切分时刻仍占着共同起柱，较晚一组的大盘无法上去。因此 $\sum v_q\le\binom{p-1}2$，$\sum\beta_q\ge0$。加上一次盘本身，$G=\sum(\alpha_q+\beta_q)$。由 A6，$\alpha_q\ge 2\varepsilon_q$，其中 $\varepsilon_q=k_q-R_q+1$。由 $\sum_{q=3}^p R_q=N_p-1$，$\sum\varepsilon_q=n-N_p+1$，第一式得证。

取 $n=N_p,G\le3$。因 $2\sum(\varepsilon_q)_+\le3$，恰一组 $r$ 有 $\varepsilon_r=1$，其余为零。若 $H_q$ 时 $S_q$ 有一柱未被本组占用，则前段 $u_q\le q-3$，两次盘至多 $\binom{q-1}2-1$（两个终空的非源柱不能配对），故 $E_q\ge2+\varepsilon_q$，$\alpha_q\ge3+\varepsilon_q$。异常组允许至多 3，普通组至多 1，均不可能。因此各组占满。每组的原柱在下一个切分前都须为更大的盘腾空，后段一步者只去本组的 $x_q$，三柱末组也只有这一个终点。所以 $v_q\le q-2$，每个 $\beta_q\ge0$，除 $\alpha_r\ge2$ 外总共至多再有一步余量。

异常组 $I$ 的 $Q_r\le2R_r-r+3<4R_r-r^2+4$，所以 $H_r$ 后不能齐聚 $x_r$，否则倒放违反 A6。$r=3$ 时终态已齐聚。若 $r\ge4$，看下一组 $J$ 的时刻 $L=H_{r-1}$。此时 $I$ 已各动过一次，要么在 $x_r$，要么压在 $S_{r-1}$ 的 $J$ 盘上。若 $\alpha_{r-1}=0$，则 $J$ 前段恰有 $r-3$ 个一步柱底，其余均动两次并用尽所有无序对。最早的柱底落定前每根其他非源柱都在等着往它那里发送一枚更小的两次盘，方向由柱底次序确定。故在该柱底落下前所有 $I$ 已至少动一次，$L$ 时压在 $J$ 上者至少已动两次。

在 $L$ 时每枚 $I$ 至多还动一次。事实上仅当 $F_r=1$ 才须另查一枚后段动三次的盘，此时 $v_r=r-2,\alpha_{r-1}=\beta_{r-1}=0$。它若在 $S_{r-1}$ 已动两次，若在 $x_r$ 也不能只动一步到达，否则与同原柱的后段一步盘两者都直接抵达并留在 $x_r$，原柱先走小者，目标柱先收大者，矛盾。若 $\beta_{r-1}=1$，则 $\alpha_{r-1}=0,\beta_r=0$，$I$ 在 $S_{r-1}$ 者已不能让路，故 $L$ 时全在 $x_r$。若 $\beta_{r-1}=0$，则每根 $S_{r-1}$ 的柱上都有一枚 $J$ 盘一步去 $x_{r-1}$。到最后一次这样的移动时，$I$ 中压着它们的均须早已移开，且此前唯一可供永久停留的柱是 $x_r$，因为其余允许柱仍有更大的盘待落。两种情况都迫使齐聚，矛盾。

### A14. 所有柱数跨过 H1 的第一个盘数

这是我的推断，不是文献里的原话。**定理。** 令 $p\ge3$，$N_p=\binom{p+1}3$。当 $n\ge N_p$ 时
$$
V_p(n)\ge4n-p^2+8.
$$
在 $n=N_p$ 精确取等，因此
$$
d_p(N_p+1)=\Phi_p(N_p+1)=8N_p-2p^2+17.
$$
以下用 A13 及[恰缺一枚一次盘的详细证明](research/delta/a1-p-3.md)。无需调用四柱最优性定理。

**证明。** 按柱数归纳。三柱 $V_3(4)=15$，由 A12 足以推出尾界。设已知少一柱时的尾界，对 $p\ge4,n\ge N_p$ 取全局最短路径并反设 $M\le4n-p^2+7$。记 $C=\binom{p-1}2$。由 A6，
$$
2(p-2-a_1)+(C-a_2)+(R_p-1-a_1-a_2-a_3)+\sum_d(m_d-4)_+\le3.
$$
每项非负，A13 排除 $a_1=p-2$，因此 $a_1=p-3,\ a_2\ge C-1$。由 A11 的删步论证（不使用柱数），最大盘只动一次，非源柱上的独盘不能移至空的非源柱，$D,D+1$ 的首次落点不同且在后者首动前前者不会再动。记一次盘 $X_1<\cdots<X_{p-3}=n$ 依次落在 $x_1,\ldots,x_{p-3}$，记 $x=x_1,X=X_1$，另一个允许柱为 $z$。若 $z$ 非空，底盘 $D$ 至少动三次。按末态底盘固定时刻给柱排序，空的 $z$ 排在所有允许柱最后，$B$ 垫底。两次盘方向和同柱发送顺序如 A11。

若 $z$ 晚于最大盘固定，则 $B$ 去最大盘落柱及去 $z$ 两对不能同有，否则后一盘首动晚于最大盘；$z$ 为空时也缺后一对。若 $z$ 早于最大盘固定，晚于它的柱至少两根。若这些柱都有去 $z$ 的两次盘，每个更早固定的一次盘至少与它们共用一个发送柱，故在 $D$ 首动前已就位。于是 $D,D+1$ 首动时仅剩 $z$，矛盾。故这种次序必缺去 $z$ 的一对。两类均有 $a_2=C-1$，余量耗尽，每盘最多四次。

若 $z$ 最先固定，去 $z$ 的 $p-3$ 枚两次盘在 $X$ 首动前都要为 $X$ 或同柱去 $x$ 的盘让位，故 $D<X$。另外的两次盘都大于 $D$，否则在 $D,D+1$ 首动前还会多占一柱。取一根发送至 $z$ 的临时柱 $u$，大于 $D$ 的 $g=n-D$ 枚盘在 $D$ 固定前不用 $u$，之后不用 $z$，在该时刻两柱都空。交换投影前缀的 $u,z$ 得少一柱的疏散，保留终点。这些大盘包含 $p-3$ 枚一次盘及 $\binom{p-2}2$ 枚两次盘，故 $V_{p-1}(g)\le4g-(p-1)^2+4$。由归纳假设 $g<N_{p-1}$。除去 $p-3$ 枚等着去 $z$ 的盘，小于 $D$ 的盘还有 $k=D-1-(p-3)\ge C+2$ 枚。它们若压着等待盘，要先离开，不能直接永久去 $z$ 堵路，且其余允许柱尚未固定。若在另一个可用柱上，要在 $D+1$ 首动前移开，当时连 $z$ 也未固定。因此每枚在 $D$ 首动后还要至少两步，前段至多两步。由 A6，$4(k+p-3)-p^2+4\le p-3+2k$，得 $k\le C+1$，矛盾。

若 $x$ 最先固定，$p=4$ 时 $X=n$，其余 $n-1$ 枚此后都要移动，因为 $z,B$ 都尚须腾空。A6 给出 $M\ge V_4(n-1)+n\ge5n-16\ge4n-8$。对 $p\ge5$，去 $x$ 的 $p-2$ 对齐全。若下一根固定柱是 $z$，则它有 $p-4$ 枚两次盘等候，和 $D,D+1$ 的首动落点合起来用尽 $x$ 以外的非源柱，且 $X<D$，所以去 $x$ 的两次盘均先于 $z$ 固定而释放。若下一根为 $x_2$，它要为 $X_2$ 腾空，其他柱均须发送两次盘至 $x_2$，唯一例外是 $p=5$、$X_2=n$ 且缺 $B\to x_2$，此时仍有 $B\to z$ 要在最大盘首动前出发。故去 $x$ 的两次盘全在下一柱固定之前释放。小于 $X$ 的其余 $k=X-1-(p-2)$ 枚盘在 $X$ 首动时压着这些底盘，前后各需至少两步，故恰各两步。由 A6，$4(k+p-2)-p^2+4\le p-2+2k$，得 $k\le C$，$X\le R_p$。于是 $g=n-X\ge N_{p-1}$，对较大盘用少一柱归纳界，
$$
M\ge1+2(p-2)+4k+4g-(p-1)^2+8=4n-p^2+8.
$$
至此下界得证。

在 $n=N_p$，将最小的 $R_p$ 枚盘用 $4R_p-2p+1$ 步移到一根允许柱（A1、A3），其余 $N_{p-1}$ 枚在少一柱下按归纳构造疏散，费用之和为 $4N_p-p^2+8$。整塔使用相同分割，即两次该小塔转移夹一次低一柱整塔转移，A2 保证其最优。

### A15. 用最终柱底的到位时刻切分，得到无条件斜率六

这是我的推断，不是文献里的原话。**定理。** 对 $p\ge3$ 及所有 $n$，不限制一次盘数或单盘步数，
$$
V_p(n)\ge4n-p^2+4+2(n-N_p+1)=6n-p^2-2N_p+6.
$$

**证明。** 非空的每根允许柱，在其末态底盘最后一次移到该柱时称为固定。按固定时刻依次记作 $x_p,x_{p-1},\ldots$，时刻为 $T_p,T_{p-1},\ldots$，对末态空的允许柱在路径末尾补虚时刻，排满到 $x_3$。取 $T_{p+1}$ 为起点。盘首次离源有严格大小次序。将首次移动发生在 $(T_{q+1},T_q]$ 的盘归入第 $q$ 组，记数目为 $k_q$。这些盘首次移动时不能用已经固定的柱，之后也不能用，因为先固定的底盘都更小。所有盘首次移动均不迟于最大盘最终落底，故 $\sum k_q=n$。

对这组自身计步。$k_q>0$ 时，至最后一枚首次离源的那个动作（含）至少要 $1+V_q(k_q-1)\ge4k_q-q^2+1$ 步，因为其余盘已清空源柱和该动作落柱。$k_q=0$ 时零步也满足该界。在 $T_q$ 时已回到源柱 $A$ 的本组盘，每枚都在上述动作之后额外消耗了至少一步，因为那一动作刚结束时本组没有盘在 $A$ 上。记它们为 $r_q$ 枚。

在 $T_q$ 刚结束时，本组至多一枚盘在新固定柱 $x_q$ 上，且若有就是底盘。其余每枚都要再动，因为所有未固定的柱在以后都要腾空，而 $A,B$ 在终点须空。若其后仅动一次，起柱是 $A$ 的至多 $r_q$ 枚，其余有 $v_q$ 枚。因此这一组后段至少 $2(k_q-1)-r_q-v_q$ 步。

将柱按 $x_p,\ldots,x_3,B$ 排序。所有计入 $v_q$ 的盘只能由晚柱移往早柱，因它离开原柱时原柱尚未固定，永久抵达终柱时终柱已固定或恰被它固定。同组同起终点对只能有一盘，小盘先走会挡住大盘。若不同组重对，较早组的盘必须至少等到较晚组的切分动作才可移到终柱，因为较晚组不能用在其开始前已固定的柱。于是它一直占着共同起柱，较晚组的大盘在较早组切分时尚未出发，此后无法上去。即使较早组的盘恰在较晚组切分动作中移走，该步也不能同时将较晚组的盘移到此柱。故 $\sum_qv_q\le\binom{p-1}2$。

前后相加，$r_q$ 抵消，得
$$
M\ge\sum_{q=3}^p(6k_q-q^2-1)-\binom{p-1}2=6n-p^2-2N_p+6.
$$
最后等式用 $\sum_{q=3}^p\binom q2=N_p-1$。特别地 $V_5(n)\ge6n-59$，$V_6(n)\ge6n-100$。

### A16. 一次盘占满时再提高四步

这是我的推断，不是文献里的原话。见[完整稿](research/general/满额一次盘-第二个新点.md)。若 $a_1=p-2,\ n\ge N_p+1$，则 $M\ge 6n-p^2-2N_p+10$。

**证明。** 沿用 A13，记 $K_q=\binom q2-1$，$\varepsilon_q=k_q-K_q$，$S=\sum\varepsilon_q=n-N_p+1\ge2$，$\lambda_q=\alpha_q-2\varepsilon_q=P_q-(4k_q-q^2+4)\ge0$。若 A15 之上的余量 $\Gamma=\sum(\lambda_q+\beta_q)\le3$，则每个 $\lambda_q\le3$，$\varepsilon_q\ge-1$。前段必曾使用 $S_q$ 的每根柱，否则 $q\ge4$ 时少一柱应用 A6 得 $\lambda_q\ge2q-1$，$q=3$ 时 $k_3\ge1$ 且必须落在 $B$。因此旧盘要在下一切分时刻前让路，后段一步者只能去 $x_q$。记 $d_q=q-2-v_q\ge0$，则 $\beta_q=d_q+F_q\ge0$。若 $H_q$ 时本组未占满 $S_q$，在投影中追加最大盘去 $x_q$，另一空柱仍空，由 A6，$\lambda_q\ge3$，且 $d_q\ge1$，不可能。

对 $q>3$，记 $j=q-1,H=H_q,L=H_j$。本组从 $H$ 至 $L$ 只动一次而在 $L$ 还不在 $x_q$ 的盘，至多有 $\lambda_j$ 枚。事实上，若它由 $w$ 去 $u$，下一组前段的两次盘不能用这对柱。若从 $w$ 去 $u$，须等它离开 $w$ 后才到 $w$，此时 $u$ 已被它挡住。反方向若先到了 $u$，去 $w$ 之前会被它压住。不同旧盘的这种单次跨柱移动也不能同向重对或彼此交换，因小者在同柱先走将挡住大者，互换时先走者又会压住另一盘。A6 分解中缺失的柱对数不超过 $\lambda_j$。

设本组后段至多两步的盘集为 $U$。其中在某个时刻齐聚 $x_q$ 的子集，倒放至 $H$ 是每盘至多两步的疏散，故大小至多 $K_q$。若取等则反向一次盘和两次盘均满额，最小盘必为反向两次盘，因为每根底盘柱都接收了一枚从反向禁柱 $A$ 来的更小两次盘。最小盘此后已无余步，故整个子集不能再动，反向一步盘正向亦只动一次，得 $d_q=0$。在 $L$ 时 $U$ 中不在 $x_q$ 者还要为下一组让路，故此前只走一步。于是 $|U|\le K_q+\lambda_j$，用 $F_q\ge k_q-|U|$ 得
$$
\beta_q+\lambda_j\ge\varepsilon_q+d_q .
$$

若 $d_j=0$，取下一组后段各原柱直达 $x_j$ 的盘中最晚到达的时刻 $T$。由 A13 的让路论证，在 $L$ 至多余一步的本组盘在 $T$ 都在 $x_q$，故 $U$ 也都在。若 $d_q>0$，取等不可能，$|U|\le K_q-1$，于是 $\beta_q\ge\varepsilon_q+2$。若 $d_q=0$，则在 $T$ 不在 $x_q$ 而后段总步数至多三的盘，必恰动三次且在 $L$ 时仅动了一次。它在 $L$ 不能位于 $x_q$，否则与同原柱后段一步者直接抵达同一终点。所以这类盘至多 $\lambda_j$ 枚。对在 $T$ 齐聚者逆投影用 A6，其余逐个计步，即得 $\beta_q+\lambda_j\ge2\varepsilon_q$。$q=3$ 时约定 $\lambda_2=d_2=0$，在终点反投即可得到这三项估计。

若所有 $d_q=0$，求和得 $\Gamma\ge2S$。否则取最小的 $i$ 使 $d_i>0$，对它用 $\beta_i\ge\varepsilon_i+2$，其余用第一项估计，得到 $\Gamma\ge S+2$。二者均至少 4，矛盾。

### A17. 任意柱数再增一盘

这是我的推断，不是文献里的原话。见[非满额证明](research/delta/非满额一次盘的斜率六改进.md)。结合 A16，对所有 $p\ge3,n\ge N_p+1$，
$$
V_p(n)\ge6n-p^2-2N_p+10.
$$
对 $p\ge4$ 在 $n=N_p+1$ 取等，故 $d_p(N_p+2)=\Phi_p(N_p+2)=8N_p-2p^2+33$。

**证明。** 只须排除全局最短路径中 $a_1<p-2$ 且 A15 以上的余量 $R\le3$ 的情形。沿用 A15 的时间分组，非空组末盘 $h_j$ 的首动时刻为 $S_j\le T_j$。截至 $S_j$ 本组付出 $4k_j-j^2+1+\alpha_j$ 步，至 $T_j$ 又付出 $r_j+\beta_j$ 步，其中 $r_j$ 枚在 $T_j$ 位于 $A$。$b_j$ 表示新固定底盘是否属于本组，取 0 或 1。其余盘在 $T_j$ 后恰动一次者，起柱为 $A$ 的有 $u_j$ 枚，非源柱有 $v_j$ 枚，另记全组后段超过两次的总量为 $F_j$。空组置 $\alpha_j=j^2-1$，其余全零。A15 逐项相加得
$$
R=\sum_j[\alpha_j+\beta_j+2(1-b_j)+r_j-u_j+F_j]+\binom{p-1}2-\sum_jv_j .
$$
各项非负，包括最后的柱对总差。故无空组。最大盘只走一步且末组非空，$S_3=T_3$。若各组均有 $S_j=T_j$ 则有 $p-2$ 枚一次盘，矛盾。取最小 $q$ 使 $S_q<T_q$，则 $q\ge4$，$s=q-1$ 满足 $S_s=T_s$。若 $b_q=0$ 已付 2，若 $b_q=1$，新底盘落位不是回源步，故 $\beta_q\ge1$。因此所有 $\alpha_j\le2$。

在 $S_j$ 刚结束时，所有可用的非源柱均有本组盘。否则在 $h_j$ 首动前已有两根非源柱对其余本组盘为空，A6 中一次盘和两次盘分别少一，迫使 $\alpha_j\ge3$。故所有 $T_j$ 后只动一次者都要在 $S_{j-1}$ 前让路，只能去 $x_j$，对末组也只有这一终点。记 $d_j=j-2-v_j\ge0$，最后的柱对总差等于 $\sum d_j$。

在 $T_q$ 固定的底盘 $D$ 小于 $h=h_q$，因为由 A11 的删步法，$h$ 至下一大盘首动时仍在其首次落柱 $\ell$，而 $D$ 在这之间移动。故 $h$ 以后不能去 $x_q$。若 $b_q=1,\beta_q=1$，本组在 $S_q,T_q$ 间除 $D$ 固定外只做了回到 $A$ 并留在该处的移动，故 $\ell$ 上没有其他本组盘，$d_q\ge1$。于是 $\beta_q+2(1-b_q)+d_q\ge2$。

在 $S_s=T_s$ 时，$h$ 只能压在下一组盘上。它从 $T_q$ 至此动过 $a\ge1$ 步，此后须再动 $b\ge1$ 步。若 $\alpha_s=0$，A6 分解取等，前段一步底盘齐全且两次盘用尽柱对。由 A13 的最早底盘论证，$h$ 在最早底盘落位前就须先移开，又要在相应底盘到位之后压上去，所以 $a\ge2$。若 $d_s=0$，在 $h$ 下有一枚下一组盘要直达 $x_s$。$h$ 先行时不能永久留在 $x_s$ 挡路，也不能永久到其他允许柱，因为较早的底盘都小于它，而较晚的尚未固定，故 $b\ge2$。于是 $\alpha_s+d_s+F_q\ge\alpha_s+d_s+a+b-2\ge2$。两组费用互不重叠，$R\ge4$，矛盾。

等号构造对 $p\ge4$ 成立。四柱按 A1 的递推，先将七盘以 25 步移开，再将四盘用三柱 15 步疏散，故 $V_4(11)\le40$。当 $p\ge5$，先转移 $R_p$ 枚最小盘，再以少一柱疏散 $N_{p-1}+1$ 枚大盘，得到 $4R_p-2p+1+4N_{p-1}-(p-1)^2+16=4N_p-p^2+16$。按 A2 转回整塔。三柱仅有上述下界，$V_3(5)=31$。

### A18. 第三个相邻盘数

这是我的推断，不是文献里的原话。详见[满额分支](research/general/满额一次盘-第三个新点.md)与[非满额分支](research/delta/非满额一次盘的第三个新点.md)。当 $n\ge N_p+2$，
$$
V_p(n)\ge6n-p^2-2N_p+12 .
$$
对 $p\ge4$ 和 $n=N_p+2$，这给出 $4N_p-p^2+24$，即 $d_p(N_p+3)=\Phi_p(N_p+3)=8N_p-2p^2+49$。

**一次盘占满的证明。** 按 A16 记号，$S\ge3$，反设 $\Gamma\le5$。对于 $q\ge4$，不用一柱会使 $\lambda_q\ge2q-1>5$，所以每个前段都曾用过所有外柱。若 $k_3>0$，末组也如此，各 $d_q\ge0$。A16 的柱对单射和齐聚容量仍适用，因在下一切分时位于外柱的盘以后必须再动，即使柱下没有下一组盘，该柱也须腾空。令 $A_q=\beta_q+\lambda_{q-1}-\varepsilon_q\ge d_q$。所有 $d_q=0$ 时 A16 给出 $\Gamma\ge2S$。否则取最小 $i$ 使 $d_i>0$，A16 给出 $A_i\ge1+d_i+\lambda_{i-1}$。因 $\lambda_p+\sum A_q=\Gamma-S\le2$，必有 $S=3,A_i=2,d_i=1,\lambda_{i-1}=0$，其他 $A_q=d_q=0$。除 $i,i+1$ 外，A16 的相邻双零估计给出 $\varepsilon_q\le0$。

在 $i$ 组内，按 A16 的记号，$F_i=m=\varepsilon_i+1$，所有后段至多三步。若 $i=3$，终点齐聚，三步容量给出 $\varepsilon_i\le0$。否则在下一组的最后一步直达时刻 $T$，凡未齐聚者，在下一切分 $L$ 时只动一次。因 $\lambda_{i-1}=0$，它在 $L$ 时只能位于 $x_i$，且其原柱不能另有一步者直达 $x_i$。仅一根柱缺这样的直达盘，故至多一枚未齐聚，得 $\varepsilon_i\le1$。若 $q=i+1\le p$，则 $A_q=0$，在 $L=H_i$ 时恰有 $K_q$ 枚后段至多两步者在 $x_q$，另一批 $\lambda_i$ 枚后段至多两步者在外面，余下各恰动三次。这是 $A_q\ge d_q$ 取等时 $F_q=m=\varepsilon_q-\lambda_i$ 的直接计数。齐聚的 $K_q$ 枚由 A16 永久不动，故其余盘永不能再去 $x_q$，否则违反三步容量。单次跨柱者的名额已用尽，故在外三步者也已动至少两次。这些盘都只余一步，须在下一次固定前离开原柱，只能去 $x_i$。凡原柱有第 $i$ 组直达盘就不能这样做，否则挡路。仅剩唯一缺直达盘的原柱，且仅能送一盘，所以 $\varepsilon_{i+1}\le1$。合计与 $S=3$ 矛盾。

若 $k_3=0$，则 $\lambda_3=5,\beta_3=1$，$d_4\ge-1$（只有三对可能），其余各 $d_q\ge0$。于是 $\Gamma\le5$ 迫使 $\lambda_4=0$ 且所有 $q\ge5$ 的 $\lambda_q,\beta_q$ 为零。A16 的柱对单射对 $q\ge5$ 仍给出 $\varepsilon_q\le0$。故 $\varepsilon_4\ge5,k_4\ge10$。A14 使 $P_4\ge4k_4-8$，与 $\lambda_4=0$ 矛盾。

**一次盘未满的证明。** 按 A17 取全局最短路径，反设 $R\le5$，沿用最后异常组 $q$、正常组 $s=q-1$、$D<h=h_q$ 及 $\ell$。无空组。记 $B_q=\beta_q+2(1-b_q)\ge1$。$j\ge4$ 时至 $S_j$ 所有可用非源柱均曾用过，因少一柱会使 $\alpha_j\ge2j-1$。若 $k_3=1$，则 $\alpha_3=1-(4-9+1)=5$，再加 $B_q\ge1$ 已超过预算。于是 $k_3\ge2$，每组后段一步者均直达本组固定柱，$d_j\ge0$，$B_q+d_q\ge2$。

取 $t=\min(2,\#\{d\in G_q:d>D\})$ 枚这样的盘，均不能去 $x_q$。若下一组切分未占满可用外柱，则 $\alpha_s\ge3,d_s\ge1$。否则每枚所选盘在 $T_q$ 至 $S_s$ 和 $S_s$ 后均至少动一次。前段只动一次者至多 $\alpha_s$ 枚，因从 $A$ 直接去外柱会在下一组首动前阻塞该柱，从其余柱出发则适用 A16 缺失柱对单射。后段只动一次者也只能永久去 $x_s$，只能来自缺少下一组直达盘的柱，每柱至多一枚。故 $\alpha_s+d_s+F_q\ge2t$。若 $t=2$，已得 $R\ge6$。

余下 $D=h-1$（$k_q=1$ 会有 $\alpha_q=q^2-4$）。记 $D$ 的首次落柱为 $u$。在 $S_q$ 刚结束时它仍在 $u$，更大的盘直到 $T_q$ 只有 $h$ 移动到 $\ell\ne u$。若 $x_q=u$ 可删去 $D$ 的所有后续步，若它从 $u$ 一步去 $x_q$ 可交换前缀删去此步。因此 $D$ 至少贡献两步给 $\beta_q$。$T_q$ 时 $u$ 不能为空，否则令 $D$ 在 $u$ 留到 $T_q$ 再直达 $x_q$ 就缩短一步。$u$ 上留到 $T_q$ 的盘必须在 $D$ 离开后进入，若属本组则另付 $\beta_q$ 一步，若属较早的 $G_i$，它已在 $S_{i-1}\le S_q$ 前让过路、之后进入 $u$、此后还须再动，故另付 $F_i$ 一步。若 $d_q=0$，$\ell$ 上还有一枚本组盘须在 $S_q$ 后到达，另付 $\beta_q$ 一步。故 $\beta_q+d_q+\sum_{i>q}F_i\ge4$。加上 $2t=2$ 得 $R\ge6$。

**构造。** 四柱先转移八盘 33 步，再用三柱疏散四盘 15 步，得到 $V_4(12)\le48$。对 $p\ge5$，用 A17 的分割，先转移 $R_p$ 盘，再在少一柱下疏散 $N_{p-1}+2$ 盘，费用 $4R_p-2p+1+4N_{p-1}-(p-1)^2+24=4N_p-p^2+24$。用 A2 即得整塔的结论。

### A19. 五柱斜率八的覆盖情形，含有限计算

这是我的推断，不是文献里的原话。[详细证明](research/covers/五柱斜率八-覆盖情形.md)内含[程序](research/covers/phase_bound.py)及[计算记录](research/covers/phase_bound.txt)。要证 $V_5(n)\ge8n-97$，若有反例，取盘数最少的反例中的最短路径。由删盘每盘至多七步，最大盘仅一步。按 A15 的第一次固定 $u\to x$ 记时刻 $H$，底盘 $D$，已启动的 $k+1$ 盘除 $D$ 外称旧盘，未启动 $r=n-k-1$ 枚称新盘。$A,B$ 是起柱及另一禁柱。至 $H$ 的费用 $P\ge1+V_5(k)+a$，其中 $a$ 为 $H$ 时在 $A$ 的旧盘数。$H$ 后旧盘步数为 $Q$。新盘只用 $A,B,y,z$，费用 $L\ge V_4(r)\ge8r-48$，记 $\delta=L-8r+48$。只需 $Q+a\ge4k-21-\delta$。若 $g$ 枚旧盘后来齐聚 $x$，则它们都小于 $D$，在 $H$ 必避开 $u,x$。反向投影给出截至齐聚它们已付至少 $4g-21$ 步。

在新盘动作中令 $T$ 为 $y,z$ 末次使用的较早者，换名使它是 $y$，未使用取 $H$。扫描至 $T$，每当累计用齐四柱便完成一个覆盖段，下段共用该末动作。记覆盖段个数为 $b$。每个覆盖段开头在 $x$ 外的旧盘都要在段内至少动一次。在不迟于 $T$ 的新盘动作时刻还在外面的旧盘，此后还要再动。

**有限引理。** $b\le1$ 时 $\delta\ge14$，$b\le2$ 时 $\delta\ge4$，若后者且 $T$ 后只用至多两柱则 $\delta\ge8$。证明如下。每次完成覆盖的动作之前切开，得到至多 $b+1$ 块各用至多三柱的前段，另有只用 $A,B,z$ 的尾段。任一三柱块内不可能有六枚盘移动。投影到六枚，最大盘移动时其余五盘齐在第三柱，从这时走向最近的第二大盘动作必须先把最小四盘整塔转移，迫使最小盘动八次。首块从整塔出发、尾块去掉 $y$ 上的盘后倒放也从整塔出发，各至多动四枚。故 $r\le18$。

把状态补大盘至 18 枚，从全在 $A$ 的向量开始。每块遍历被排除的一柱。首块对可用最小四盘做三柱图广度优先搜索，中间块允许可用最小五盘。若中间块中移动的最大可用编号 $j>5$，盘 $j$ 移动时所有较小盘都在另一柱 $w$，其中第 5 至 $j-1$ 盘全程不动，否则从该时刻正放或倒放须先转移四盘塔。故 $w$ 就是第 5 盘所在柱，$j$ 是其后第一枚不在 $w$ 的盘。它若改变位置，前四盘付出到 $w$ 上整塔及从该塔到指定终点的距离，另加它的一步。位置不变时仅计较小盘的最短路即可。每个终态保留最小代价，舍去盘的已用次数只会放宽约束。最后逐一尝试 $0\le r\le18$，补盘需在 $A$，删去 $y$ 上的盘后除最小四盘外都必须已在 $z$，余者计到 $z$ 的三柱距离。尾段只用两柱时该距离至多一步。以上转移包含每条合法路径的逐块下界。前段用 1、2、3 块的表项分别为 196、9652、257548，算得 $8r-L$ 上界分别为 34、34、44，三块且尾段只用至多两柱时为 40。故引理成立。

**反投影。** 只保留后段至多动三次的旧盘，其余每盘四步足够。若 $b\ge2$，在第二段结束 $C$ 时留在外面的保留盘已经各动至少两次，曾在 $x$ 者一进一出，否则两段各一步。因此它们随后只能再动一步。若 $b\ge3$，第三段末 $F$ 前它们都必须永久去 $x$，同原柱至多一枚，共至多两枚。若在 $F$ 全齐聚则已得结论。否则一枚 $C$ 时在 $x$ 的盘在 $F$ 时已离开且还须再动，故在 $C$ 反投 $x$ 内者并另计此后两步，正好补偿外面最多两枚各缺一步的盘。若 $b=2$，$C$ 时外面至多两根柱，各可送到 $x,y,z$ 三种终点，故总缺至多六步。若 $T$ 后用过 $A,B,z$ 三柱，外面的盘在最后一次新盘动作前均须离开，而最后一次必落在 $z$，因此只能去 $x,y$，总缺至多四步。均由有限引理补偿。

若 $b=1$，在第一段末反投。外面的盘前后都至少各动一次，缺口不超过此前只动一次与此后只动一次的两个指标之和。后者至多六枚，前者起终点无序对互异（同向重对或互换均会被较小盘挡住），且不在两根被该动作占用的柱之间，故至多五枚。由 $\delta\ge14$ 得证。至此只余 $b=0$。

### A20. 五柱的零覆盖情形与整个下一段

这是我的推断，不是文献里的原话。[零覆盖的逐步证明](research/weighted/零覆盖.md)接续 A19。合在一起得到计算机辅助论证
$$
V_5(n)\ge8n-97\quad(n\ge0),\qquad
d_5(N)=16N-209\quad(20\le N\le35).
$$
这里使用了 A19 的有限枚举，尚未在 Lean 中形式化，也未核实优先权。

**证明。** 沿用 A19。设 $b=0$。$H$ 至 $T$ 的新盘动作不用 $B,z$ 中某柱 $w$，另一柱记 $v$。在终点 $y,z$ 上分别有 $s,e$ 枚新盘。第一批投影仅用 $A,v,y$ 三柱。第二批在 $T$ 时既不在 $y$ 也不在 $w$，对其前段换名 $y\leftrightarrow w$ 就得到只用 $A,B,z$ 的另一三柱转移。因此 $s,e\le3$，$L\ge2^s+2^e-2$。若 $r\le4$，则 $\delta\ge24$，仅 $(2,2)$ 可降至 22。$Q+a\ge2k-6$，因为 $H$ 后每盘都要动，除从 $A$ 出发者已补一步，其他只动一次者按固定时刻从晚柱去早柱，只有六对。$(2,2)$ 时 $y,v$ 在 $T$ 前或当步都被用过，从这里直达者只能去 $x$，另有 $w$ 上至多三枚，故 $Q+a\ge2k-5$。对于 $k\le19$ 代入即够，$k>19$ 用最小反例性 $V_5(k)\ge8k-97$，只需 $Q+a\ge55-\delta$ 也成立。

以下 $r=5,6$ 时 $\delta$ 分别至少 18、14。记旧盘的后段步数加上在 $H$ 时位于 $A$ 的指标为 $m$，取 $S=\{m\le3\}$，对其子集定义 $D(U)=\sum_{d\in U}(4-m_d)$。目标是 $D(S)\le39,35$。至 $T$ 只有三柱可用，因每盘至多七步，至多四枚新盘首动。故最大盘在 $T$ 之后某时刻 $R$ 一步从 $A$ 去 $z$，此时第二批其余 $e-1$ 盘均在 $B$。第一批三柱投影中，将连续使用同一无序柱对的动作合为一段。每段是同一盘往返，故至少有 $2^s-1$ 段。依次取各段首步 $C_i$，在 $A,v,y$ 中未被该步占用的柱 $p_i$ 与相邻者不同。在 $C_i$ 时，$S$ 分为 $x,w,p_i$ 上的 $X_i,W_i,F_i$。

对 $2\le i\le2^s-2$，$F_i$ 在 $C_i$ 前后都要动，因为相邻动作排除该柱。后面只动一次者须永久去 $x$，至多一枚。此前只动一次者只能来自 $w,p_{i-1}$，$i\ge3$ 时 $p_{i-1}$ 在 $C_{i-2}$ 也不可用，只能来自 $w$。故 $D(F_2)\le3$，$i\ge3$ 时 $D(F_i)\le2$。

$W_i$ 到 $R$ 时均已动过，因 $z$ 要接纳最大盘，$B$ 要接纳新盘。由 A6，$|W_i|\le9$（$w=z$ 取至 $R$，$w=B$ 取至终点）。从 $C_i$ 以后计，至多一步者数量 $N_1\le2$，因只能去 $x,y$。至多两步者 $N_2$ 在 $R$ 时若在 $x,y$，按 A6 至多两枚一步及五枚两步（剩下两根非源柱不能互配）。在 $B$ 上至多另有一枚，须从 $z$ 直达并等到 $R$。若 $r=6$，第二批的中间盘在 $T$ 后才首次离源，若去 $z$，以后须去 $B$，若去 $B$，其下方要腾空，较小的同批盘已在 $z$。所以必有一次新盘先使用 $z$，后使用 $B$，不能有上述直达盘。故 $N_2\le8,7$，$D(W_i)\le |W_i|+N_1+N_2\le19,18$。

若 $S$ 中有一枚 $f$ 从 $H$ 到 $C_i$ 静止在 $w$ 而在 $R$ 前到达过 $x$，记 $X_i$ 中小于 $f$ 的盘有 $l$ 枚，大于 $f$ 的盘以后共动 $g$ 步。较小者在 $f$ 到达之前都要离开，若只动一次只能去 $y$，故共须至少 $2l-1$ 步。在 $C_i$ 反投，得到 $D(X_i)\le22-2l-g$。较大者此前不能用 $w$，且 $D$ 的来柱不等于 $w$，因为 $f$ 小于底盘 $D$。所以只反投较大者可用四柱界，其缺口至多 $12-g$，较小者此前各已动过一次，缺口至多 $l+1$。合并得 $D(X_i)\le\min(22-2l,13+l)-g\le16-g$。

若无这样的 $f$，把 $W_i$ 中一直静止者单列，至 $R$ 它们都不能用 $x$。在 $w=z$ 时取到 $R$，在 $w=B$ 时取到新盘首次进入 $B$，四柱三步容量给出至多五枚。其后段至多两步者在 $R$ 时去 $y$ 的至多三枚（一步直达或两种借柱），去 $B$ 的至多一枚，$r=6$ 时没有。静止者的缺口至多 $9,8$ 加上其中的后段一步者数。其余 $W_i$ 在 $C_i$ 前后均付出至少一步，此前只付一步者只能来自 $y,v$ 各一枚。两部分此后一步者共至多两枚，故 $D(W_i)\le13,12$。此时 $D(X_i)\le21$ 即够。

$r=5$ 取 $i=2$，有 $f$ 时 $D(S)\le16+19+3=38$，无 $f$ 时至多 $21+13+3=37$。$r=6$ 取 $i=5$，无 $f$ 时至多 $21+12+2=35$。若有 $f$ 且 $D(S)\ge36$，用同一个 $f$ 观察 $i=3,4$。$36\le16-g+18+2$ 迫使两时刻 $g=0$ 且 $D(F_4)=2$。因此有一枚 $F_4$ 盘此后一步直达 $x$，必大于 $f$，否则阻碍 $f$。它在 $C_3$ 时不在 $x$（否则 $g>0$），也不能在 $w$（被 $f$ 压住）。若在 $p_3$，到 $C_3$ 前仅能动一次，须来自 $w$，故小于 $f$，仍矛盾。零覆盖已排除。

最后 $19\le n\le34$ 可取 $n=k'+r'$，$10\le k'\le20,\ 9\le r'\le14$。五柱先转移 $k'$ 盘，四柱再疏散 $r'$ 盘，费用为 $(8k'-49)+(8r'-48)=8n-97$，配合 A2 得整塔公式。

### A21. 一般柱数的条件性斜率八估计

这是我的推断，不是文献里的原话。见[一般分组的逐步证明](research/general/所有组用柱齐全的斜率八.md)及[占满一次盘时的特例](research/delta/满额一次盘且各组用柱齐全的斜率八.md)。沿用 A15 的组 $G_q$ 与固定时间 $T_q$，及 A17 的组末盘首动 $S_q$。**假设每组非空，且每组从开始至 $S_q$（含）使用过该组所有可用非源柱**，不要求同时占有。则
$$
M\ge8n-p^2-4N_p+8 .
$$

**证明。** 记 $P_q,L_q,Q_q$ 为本组截至 $S_q$、从此至 $T_q$、固定之后的费用。写 $k_q=|G_q|$，$\lambda_q=P_q-4k_q+q^2-1\ge0$，$r_q$ 为 $T_q$ 后一刻在 $A$ 的本组盘数，则 $L_q\ge r_q$。底盘 $D_q$ 的固定动作 $u_q\to x_q$，若来自更早的组记 $e_q=1$，否则为零。取 $I_q=G_q\setminus\{D_q\}$，大小为 $k_q-1+e_q$。各盘后段步数 $c\ge1$，全都要在 $S_{q-1}$ 之前先动过，因为下一组比它们大且会用过所有柱。后段一步者必去 $x_q$，记有 $v_q$ 枚，包括从 $A$ 去的。若 $e_q=0$ 则这些盘都小于 $D_q$，在 $T_q$ 避开 $x_q,u_q$，每原柱至多一枚。若 $e_q=1$ 则本组根本不能去 $x_q$。故 $d_q=q-2-v_q\ge0$。

对 $q>3$ 记 $j=q-1,H=T_q,L=T_j$，设 $T$ 为下一组后段一步者最晚到达 $x_j$ 的时刻，无此盘时取 $T=L$。对所有 $c\le3$ 且 $T$ 时在 $x_q$ 的本组盘组成的集合 $U$ 倒放，逆向一步者包括 $v_q$ 枚，以及另有 $z_q$ 枚日后还会离开的盘。路径到 $H$ 清空 $x_q,u_q$，A6 中一次盘缺额给 $2(d_q-z_q)$，另计 $z_q$ 枚盘以后的步数，得 $\sum_U c\ge4|U|-q^2+4+2d_q-z_q$。若 $e_q=1$ 右端非正，仍成立。

对 $I_q\setminus U$ 中 $c\le3$ 的盘，按 $L$ 时的位置计算缺口 $4-c$。其一，在 $x_q$ 者要在 $T$ 前离开且不能永久去别处，故只能到 $L$ 动一步，此后两步。其数记 $D_q^*$。其二，在 $x_j$ 者只能是新底盘，且在 $S_j$ 前已先动过，至多损失 $2e_j$。其三，在其他柱者，前后均至少动一次，缺口至多为两段各自恰动一步的指标之和。前段一步者由 A16 的缺对单射至多 $r_q+\lambda_j$ 枚，从 $A$ 出发者计在 $r_q$ 内，其余不能去 $A$ 留到 $L$，否则阻碍 $S_j$。后段一步者只能在 $T$ 之后永久去 $x_q$ 或 $x_j$。它们在 $L$ 时的原柱缺少下一组直达盘，且 $e_j=0$ 时还要避开 $u_j$，故至多 $d_j+e_j$ 根。每原柱每个落点至多一枚。记去 $x_j$ 的这部分占用的原柱数为 $B_j$，约定 $B_p=0$。这样总缺口至多 $D_q^*+3e_j+r_q+\lambda_j+d_j+B_j$。

在 $T_q$ 时刻，$v_q,z_q,D_q^*$ 三类都从原位直达 $x_q$ 并留至 $L$，不能同柱出发。$B_q$ 对应的上一组小盘占据的原柱也不能供给这三类，因为它先去 $x_q$ 后便永久阻挡大盘。$e_q=0$ 时这四类都避开 $u_q$，故 $z_q+D_q^*+B_q\le d_q+e_q$。将缺口与倒放不等式合并，令 $C_q=\lambda_q+d_q+B_q+3e_q$，得
$$
P_q+L_q+Q_q\ge 8k_q-2q^2+1+C_q-C_{q-1}.
$$
$q=3$ 时本组非空迫使 $e_3=0$，直接取终点倒放，$B_3\le d_3$，上式亦成立，$C_2=0$。相加利用 $C_p\ge0$ 即得结论。此处未解除每组非空且用柱齐全的假设。

### A22. 排除最先出现的两类缺柱，六柱 39 盘

这是我的推断，不是文献里的原话。完整纸笔证明见[第四个相邻盘数](research/general/第四个相邻盘数.md)，不依赖五柱的有限计算。对 $p\ge4,n\ge N_p+3$，
$$
V_p(n)\ge6n-p^2-2N_p+14.
$$
在 $n=N_p+3$ 取等，故 $d_p(N_p+4)=8N_p-2p^2+65$，特别地 $d_6(39)=273$。

**证明。** 采用 A15、A17 的时间分组。令 $C_j=\binom j2$，$\varepsilon_j=k_j-C_j$，$S=\sum\varepsilon_j=n-N_p+1\ge4$，$\lambda_j=\alpha_j$ 为截至 $S_j$ 的超额步数，$e_j=1-b_j$ 指固定盘不属于本组。反设 A17 的 $R\le7$。无空组。若第 $j\ge4$ 组在本组最大盘首动时仍未用过某根非源柱，则 $\lambda_j\ge2j-1$，故只能是 $j=4$ 并用尽余量。第 3 组漏柱等价于 $k_3=1$，此时 $\lambda_3=5$。若无漏柱，A21 直接给出 $R\ge2S$。

若 $j=q-1$ 用齐，便有 $\varepsilon_q+e_q\le F_q+\lambda_j+e_j$。第 $q$ 组除本组固定底盘外的盘，在 $S_j$ 前均须让路。后段至多动两次者在 $T_j$ 时分三类。在 $x_q$ 上者倒放至 $T_q$ 是至多两步的疏散，至多 $C_q-1$ 枚。在 $x_j$ 上者至多 $e_j$ 枚。其他盘只动过一次且还要再动，不能从 $A$ 出发（否则先于下一组首动到达，随后必被逼走），也不能留在 $A$。它们用过的无序柱对互异且排除下一组前段的两次盘使用同一对，故至多 $\lambda_j$ 枚。另有至多 $F_q$ 枚动三次以上，相加即得。

若 $k_3=1$，则 $k_4\le10$，否则 A14 迫使 $\lambda_4\ge4$。因而
$$
2\le\sum_{q=5}^p\varepsilon_q
\le\sum_{q=5}^p F_q+\sum_{j=4}^{p-1}\lambda_j+e_4-e_p
\le R-5\le2.
$$
取等迫使每组都由本组末盘首动固定，后段一步者用尽全部非源柱对。对于 $q\ge5$，在 $T_{q-1}$ 恰有 $C_q-1$ 枚后段至多两步盘聚在 $x_q$，依 A16 的逆向满额论证永久不动。其余都至多走三步，不能再去 $x_q$，否则同时齐聚违反三步容量。这时外面的两步盘已占满 $\lambda_{q-1}$ 个单次跨柱名额，故外面的所有盘只余一步。$q\ge6$ 时须在再下一组固定前离开，但去 $x_{q-1}$ 会挡住同原柱下一组的直达盘。$q=5$ 时第 4 组必有 $x_3\to x_4,B\to x_4,B\to x_3$ 三枚直达盘，外盘也无处永久落位。因此 $\sum_{q=5}^p\varepsilon_q=0$，矛盾。

若第 4 组漏用 $w\in\{B,x_3\}$，记另一根为 $o$。此时 $\lambda_4=7$，其余余量全零，每组均正常，后段各盘至多两步，全部柱对用尽。对 $q\ge6$ 有 $\varepsilon_q\le0$，三柱末组倒放给 $k_3\le3$，而 $2^{k_4-1}\le P_4=4k_4-8$ 给 $k_4\le4$。于是 $k_5\ge16$，若 $p=4$ 已矛盾。记 $x=x_5,y=x_4,z=x_3$。第 5 组必有 $y,w,o$ 分别直达 $x$ 以及 $w$ 直达 $y$ 的盘，第 4 组有 $o\to y$。第 5 组除底盘外终归 $x$ 者逆放至多九枚。其他盘在 $T_4$ 若在 $o$ 只能先去 $y$ 而挡路，若在 $x$ 则此前只动一次且只能来自 $w$，故至多一枚。若在 $w$，终归 $y$ 的有至多一枚直达及三种中转，共四枚。终归 $z$ 者须从 $T_5$ 到 $T_4$ 一直停在 $w$，至 $T_3$ 只移开一次，去 $x,y$ 与同起终点的直达盘冲突，去 $B$ 与第 3 组的满额柱对冲突。因此 $k_5-1\le9+1+4$，矛盾。

四柱先转移九盘 41 步，再用三柱疏散四盘 15 步。以后每增一柱，先用 $4C_p-2p+1$ 步转移最小的 $C_p$ 盘，再用少一柱疏散 $N_{p-1}+3$ 盘，得到费用 $4N_p-p^2+32$，用 A2 得整塔结论。

### A23. 五柱证明中有限计算的纸笔替代

这是我的推断，不是文献里的原话。见[三柱分段容量的纸笔推导](research/covers/三柱分段容量的纸笔推导.md)。本节沿用[五柱合并稿](research/五柱汉诺塔-至35盘的最优性证明.md)第一部分的分段，只替换其中第 4 节对一次和两次覆盖所需的界。零覆盖仍使用合并稿第二部分的证明。下文在最少盘数反例的七步限制下推导，保留原有限计算用于独立对照。

#### 1. 命题

四根柱为 $A,B,y,z$。盘从小到大编号为 $1,\ldots,r$，初态为 $A$ 上整塔，终态只用 $y,z$。不要求最短，不预设最大盘只动一次。每盘至多移动七次。一次移动使用它的出发柱和落柱。

按最后使用时刻排序，使 $y$ 不晚于 $z$，未使用者取初始时刻。记 $y$ 的最后使用时刻为 $T$。从第一步扫描到 $T$（含），每次累计用齐四柱时完成一个覆盖段，下一段的首步就是这个完成覆盖的动作。设覆盖段数为 $b$。将每个完成覆盖的动作归入下一块，即在这个动作**之前**切开，此前各块均至多使用三根柱。这样到 $T$ 有 $b+1$ 块，$T$ 以后还有只用 $A,B,z$ 的尾块。

**容量界**

| 条件 | 盘数上界 | $8r-L$ 上界，$L$ 为总步数 |
|---|---:|---:|
| $b\le1$ | 6 | 36 |
| $b=2$ | 8 | 44 |
| $b=2$ 且尾块至多用两柱 | 7 | 40 |

记四柱疏散最小代价为 $V_4$。由 Bousch 的定理及整塔与疏散的恒等式，$V_4(0),\ldots,V_4(8)$ 依次为 $0,1,2,4,6,8,12,16,20$。所以 $8r-V_4(r)$ 在此范围递增，容量界立即推出表中的总步数界。第一行的 36 比已有计算结论 34 弱两步，但合并稿第一部分第 3.3 节中 $f+g\le11$，这里只需要 $48-(8r-L)\ge11$，故 36 已够。下文只证明盘数界。

#### 2. 基本计数

删盘投影保留剩余动作的合法性和每枚保留盘的移动次数。一个三柱块中，未用的第四柱上的盘全程不动，可以删去。所有动作数及首动次数都在所指的投影中计数。删盘后拼接各块时，每枚保留盘的各步仍逐一保留，七步的限制按原时间段累计。

**三柱整塔转移。** $l\ge1$ 枚盘从一根柱整塔移到另一柱至少需要 $2^l-1$ 步，最小盘至少动 $2^{l-1}$ 次。最大盘首动前与末动后各必须完成一次其余 $l-1$ 枚的整塔转移，由一盘起归纳即可。因此，在每盘至多七步的限制下，任一三柱区间内从整塔出发至多能启动四枚盘。若启动第五枚，须先转移上面四盘的整塔，最小盘已动八次。在这一限制下，三柱整塔转移至多涉及三枚盘。

**按柱对压缩。** 某些盘的三柱投影中，把相同无序柱对的连续极大段称为一段。该段内只可能移动这两柱合起来最小的那一枚盘。将每段换成零步或一步仍得到合法路径，故 $l$ 盘整塔转移至少有 $2^l-1$ 段。从整塔出发到第 $l$ 枚首次移动为止至少有 $2^{l-1}$ 段。后一断言中，最末动作之前的 $l-1$ 盘完成了整塔转移，且最末动作用的是另外两柱，不能同前面最后那个动作合段。

若另有 $j\ge1$ 枚较小盘一直在这三根柱内，则在上述大盘的每次动作时它们必齐聚在第三柱。相邻段的第三柱不同。因此若大盘投影有 $d$ 段，这 $j$ 枚小盘在相邻段之间至少完成 $d-1$ 次整塔转移。若最后还须落到大盘转移的目标柱，则还得再转移一次，因为最后一个动作使用了目标柱。这些估计允许两组动作任意穿插。

**首动时的先后。** 从整个问题的初态算起，两枚盘若后来同时在同一非源柱上，较小者至少已动两次。它首次离开 $A$ 时比它更大的盘仍在 $A$，若它一直留在首次落柱，后者无法插入其下方。在下文使用此结论时，所指第三柱是一次从 $A$ 出发的移动所留下的第三柱，故不是 $A$。

#### 3. 尾块的统一限制

设 $h$ 枚盘在尾块才首次离开 $A$，它们是最大的 $h$ 枚，且都要去 $z$。设另有 $j$ 枚在 $T$ 之前或当步已经启动、最终也去 $z$ 的盘。其余 $s$ 枚盘在 $T$ 时已在 $y$，此后不动。于是 $r=s+j+h$。

当 $h>0$ 时，最大的 $h$ 枚在尾块完成三柱整塔转移，故 $h\le3$。若 $j>0$，从这 $h$ 枚的第一步起，另外 $j$ 枚至少完成 $2^h-1$ 次三柱整塔转移，含末次到 $z$ 的转移。它们中最小的一枚在此以前已动至少一次，若 $j\ge2$ 则至少两次。故
$$
\begin{array}{c|ccc}
h&3&2&1\\ \hline
j\text{ 的上界}&0&1&3
\end{array}
$$
分别因为 $1+7>7$，$2+3\cdot2>7$，$1+8>7$。

若尾块只用至多两根柱，则合起来最小的盘以外都不能在尾块移动。特别地，若 $h>0$ 就有 $h=1,j=0$。确实，最大盘必须从 $A$ 到 $z$，而 $j$ 枚先动盘在尾块也须到 $z$，既不能挡住最大盘，又没有机会在最大盘落位后再移动。

#### 4. 前两块及接口上的三枚盘

在 $b\ge1$ 时，把截至 $T$ 的第一、二块分别记为块 1、块 2，任选未使用的柱 $a,p$。有 $a\ne A$，且 $a\ne p$，因为第二块首步完成第一次覆盖，必使用第一块所缺的每一柱。记至块 2 结束时已经首动的盘数为 $m$。按首动顺序为 $1,\ldots,m$。

若 $p=A$，所有这些首动都在块 1 中，故 $m\le4$。若 $p\ne A$，记块 2 全程静止在 $p$ 的盘集为 $P$，$t=|P|$。这些盘在块 1 中单独投影是从 $A$ 到 $p$ 的三柱整塔转移，所以 $t\le3$。删去 $P$ 后，块 1 和块 2 的接口处，$a,p$ 都空。交换块 1 中的 $a,p$，初态 $A$ 不变，和块 2 拼成不使用 $p$ 的三柱路径。因此 $m-t\le4$，总有 $m\le7$。

若 $p\ne A$ 且 $m=7$，则 $t=3$。$P$ 全都在 $1,\ldots,4$ 之中，因为第一块只可启动至多四枚。记这四枚中不属于 $P$ 的一枚为 $f$。以下两条限制会反复使用。

1. 在紧接块 2 的那个三柱块中，$P$ 不能全部齐聚到另一柱。因为它们已经在块 1 从 $A$ 整塔转移到 $p$ 一次，最小者若再随整塔转移一次便共需八步。
2. 若块 2 结束时 $5,6,7$ 三枚已在同一非源柱，则 $f$ 此后不能再动。事实上，删去 $P$ 并拼接前两块，$5,6,7$ 在这条三柱路径里完成整塔转移，且 $f$ 比三者都小。在第一步大盘动作前 $f$ 至少已动一次，之后相邻柱对段间又至少动六次。

#### 5. 至多一次覆盖

若 $b=0$，截至 $T$ 不用 $B,z$ 中某根柱 $w$，即使没有动作也可任选一根。终落 $y$ 的盘已完成三柱转移。终落 $z$ 的盘在 $T$ 时避开 $y,w$，把它们截至 $T$ 的投影交换 $y,w$ 后与尾块拼接，得到另一趟三柱整塔转移。故两批各至多三枚。

若 $b=1$，块 2 正好截至 $T$，$p\ne y$，且 $m=s+j$。先看 $p=A$。有 $m\le4$。若 $r\ge7$，必须 $m=4,h=3$，由第 3 节 $j=0$，故四枚全在 $y$。仅投影到这四枚。由于块 2 不用 $A$，它们在块 1 结束时都已离开 $A$。若 $a\ne y$，将块 1 中 $A,a$ 对换，拼成从 $a$ 到 $y$ 的三柱四盘整塔转移，矛盾。若 $a=y$，块 1 正放与块 2 倒放各须从四盘整塔启动全部四枚，最小盘各至少走四步，矛盾。

以下 $p=B$ 或 $p=z$。$P$ 中的盘不可能终落 $y$。故由第 4 节的换柱拼接，仅保留终落 $y$ 的盘，得三柱整塔转移，$s\le3$。

**若 $h=0$。** 假定 $r\ge7$，则 $m=7,t=3$。若 $p=B$，则 $P$ 在尾块还须整塔去 $z$，违反第 4 节限制 1。若 $p=z$，则 $5,6,7$ 每一枚都必须最终在 $y$。否则某一枚在尾块进入 $z$ 时，三枚更小的 $P$ 盘都必须在另一个柱上，违反限制 1。于是 $f$ 在块 2 后不能再动，但此时它不在 $z$（因 $P$ 恰为块 2 时在 $z$ 上的全部盘），也不在 $y$（因 $s\le3$），矛盾。

**若 $h>0$。** 由第 3 节和 $s\le3$，只有 $h=1,j=3,s=3$ 才可能 $r\ge7$。此时 $m=6$，故 $t\ge2$。最大盘在尾块的全部动作只能使用同一无序柱对 $\{A,z\}$。若有两个不同的相邻段，三枚先动而终落 $z$ 的盘须在段间及最后分别整塔转移，最小盘会动至少八步。因此最大盘首步从 $A$ 去 $z$，此时那三枚都在 $B$，随后移至 $z$ 至少使最小者再动四次。若 $t=3$，这枚最小盘在块 1 已付出四步，矛盾。

余下 $t=2$。记三枚先动且终落 $z$ 的盘为 $P$ 中两枚与另一枚 $g$。它们中最小的一枚在最大盘首步前至多能动三次。分两类。
- 若最小者属于 $P$，块 1 的两盘转移使它已动至少两次。当 $p=z$，$P$ 从 $z$ 至 $B$ 的两盘转移还要两次。当 $p=B$，$g$ 在 $T$ 时不在 $B$，在最大盘首步前必须到 $B$，这枚更小的盘须先离开 $B$，再回到 $B$。两者都至少要求四次。
- 若最小者是 $g$，它在块 1 中随 $P$ 的两盘整塔转移至少付出三步，即首次让路及两次段间变柱。若 $p=B$，它在 $T$ 时不在 $B$，必须再移到 $B$。若 $p=z$，它不能在 $B$ 上静止等待 $P$ 的两盘插入下方，也至少再动一次。

两类都矛盾，故 $b\le1$ 时有 $r\le6$。

#### 6. 两次覆盖的第三块

设 $b=2$。第三块以 $T$ 结束，记其未用柱为 $c$。相邻块的排除柱不同，故 $c\ne p$，且 $c\ne y$。设在第三块首次移动的盘数为 $d$，故 $m+d=s+j$，$r=m+d+h$。

**终落 $y$ 的盘数。** 只保留最终去 $y$ 的盘。
- 若 $p=A$，则截至第二块最多四枚盘已首动。若第三块才首动的盘数为零，已得 $s\le4$。若有 $u>0$ 枚到第三块才首动，第三块从 $A$ 到 $y$ 完成这 $u$ 枚的三柱整塔转移。其余较小盘也都必须在此三柱内，因为被排除的 $c$ 上的盘不能到达 $y$。与第 3 节相同，$u=3,2,1$ 时较小盘至多分别有 $0,1,3$ 枚。因此 $s\le4$。
- 若 $p=y$，将这 $s$ 枚盘截至 $T$ 的路径倒放，成为从 $y$ 到 $A$ 的三块路径，第二块不用起柱。按上一条得 $s\le4$。
- 若 $p\notin\{A,y\}$，令 $t_y$ 为 $P$ 中最终去 $y$ 的盘数。它们在块 1 和块 3 中各完成一次三柱整塔转移，故 $t_y\le2$。对其余去 $y$ 的盘，首块换 $a,p$，第三块换 $c,p$，两个接口处相应的两柱均空，拼成一条三柱整塔转移。故 $s-t_y\le3$。

综上 $s\le5$，取等要求 $p\notin\{A,y\}$。

**第三块的首动数。** 若 $d>0$，有 $c\ne A$。令 $t_c$ 为块 3 全程停在 $c$ 的盘数。若 $p\ne A$，则 $t_c\le3$。事实上 $c\ne p$，故在第 4 节删去 $P$ 并拼接块 1、2 的三柱路径中，只取这些盘便是从 $A$ 到 $c$ 的三柱整塔转移。另有 $k=m-t_c$ 枚在前两块已启动且在块 3 中不在 $c$ 的盘，它们均比新启动的 $d$ 枚小。

从这 $d$ 枚盘开始移动直到其中最大者首动，它们的三柱投影至少有 $2^{d-1}$ 个柱对段。故 $d\le4$，并且
$$
\begin{array}{c|ccc}
d &4&3&2\\ \hline
k\text{ 的上界}&0&1&3
\end{array}
$$
因为若 $k>0$，则 $k$ 枚盘的最小者除开始前已花的至少一步外，还要付出 $(2^{d-1}-1)2^{k-1}$ 步。若 $k\ge2$，开始前至少花了两步。超出表中上界将分别至少要求 $1+7,2+6,2+8$ 步。

**不可能同时有 $m=7,d>0$。** 若有，则 $p\ne A$，第 4 节的三枚盘 $P$ 在块 2 结束时全在 $p$，且 $c\ne A,p$。在第八盘的首次动作时，所有前七盘中不在 $c$ 的盘均聚在第三块所用三柱中的剩余一柱。此柱必为 $p$，否则 $P$ 在块 3 已整塔转到另一柱，违反第 4 节限制 1。

若 $5,6,7$ 中有一枚不在 $c$，它必须在第八盘首动前于块 3 中进入 $p$，因为块 2 结束时 $p$ 上仅有 $P$ 中的三枚盘。在它进入 $p$ 的动作时，$P$ 中更小的三枚盘又必须全在另一柱，仍违反限制 1。故 $5,6,7$ 必都在 $c$。因 $t_c\le3$，第 4 节的 $f$ 不在 $c$，也不在 $p$。限制 2 说明它在块 3 已不能再动，无法在第八盘首动时位于 $p$，矛盾。

#### 7. 两次覆盖的容量上界

若 $h\ge2$，第 3 节给出 $h+j\le3$，结合 $s\le5$ 即有 $r\le8$。若 $h=1$，则 $r\le1+3+5=9$。若 $h=0$ 且 $r\ge9$，则 $m+d\ge9$，其中 $m\le7,d\le4$。

先排除 $h=0,r\ge9$。这时 $d\ge2$ 且 $m\ge5$，故 $p\ne A$。由 $t_c\le3$ 与第 6 节 $k$ 的上界，得到
$$
m+d=k+t_c+d\le
\begin{cases}
7,&d=4,\\
7,&d=3,\\
8,&d=2,
\end{cases}
$$
矛盾。

再排除 $h=1,r=9$。此时 $s=5$，因而 $p\ne A$，且 $m+d=8$。$m\le7$ 迫使 $d>0$，$d=1$ 时违反第 6 节的 $m=7$ 限制。若 $d\ge2$，由上表仅余 $d=2,k=t_c=3$。第三块静止在 $c$ 的三枚盘在前两块的拼接投影中已经完成一次三柱整塔转移。若 $c=B$，它们还要在尾块从 $B$ 整塔转到 $z$。若 $c=z$，在尾块里最大盘首次到达 $z$ 之前，这三枚盘必须聚在第三柱，同样要转移整塔。两者都迫使最小者至少走八次，矛盾。

故 $r\le8$。最后假定尾块至多用两柱，反设 $r=8$。若 $h>0$，第 3 节给出 $h=1,j=0$，于是 $r\le6$，不可能。因此 $h=0,m+d=8$，同样排除 $d=0,1$。

- 若 $p=A$，则 $m=d=4$，从而 $k=0,t_c=4$。这四枚盘在 $T$ 时仍在 $c$。尾块最多动一枚盘，所以 $c\ne B$，必有 $c=z$。第三块新启动的四枚更大盘无法在尾块逐一落到这四枚较小盘下方，且第三块未用 $z$，因此都必须在第三块完成从 $A$ 到 $y$ 的三柱整塔转移，矛盾。
- 若 $p\ne A$，上表只余 $d=2,k=t_c=3$。同样，尾块最多动一枚盘，故 $c=z$，两枚更大的新启动盘必须在第三块完成从 $A$ 到 $y$ 的三柱整塔转移。其动作至少有三个柱对段。$k=3$ 枚更小的盘在相邻段之间至少完成两次三盘整塔转移，最小者至少移动八次，矛盾。

故短尾时 $r\le7$。这完成了表中所有容量界的推导。$\square$

### A24. 第五个相邻盘数的候选证明，六柱 40 盘

这是我的推断，不是文献里的原话。见[第五个相邻盘数候选稿](research/general/第五个相邻盘数-候选.md)。这里 $\Gamma$ 与 A22 的 $R$ 相同。用到 A2、A3、A6、A14、A17、A21 的结果。证明不依赖五柱计算，尚未形式化，待进一步审查。

#### 1. 目标与归纳构造

令 $N_p=\binom{p+1}3$，$V_p(n)$ 为从整塔出发清空起柱 $A$ 和另一指定柱 $B$ 的最少步数。欲证对所有 $p\ge4$ 和 $n\ge N_p+4$，

$$
V_p(n)\ge 6n-p^2-2N_p+16. \tag{1}
$$

在 $n=N_p+4$ 处，右侧为 $4N_p-p^2+40$。由整塔与疏散的恒等式，这将给出

$$
d_p(N_p+5)=\Phi_p(N_p+5)=8N_p-2p^2+81 .
$$

为说明匹配的上界，四柱将最小十盘整塔移到一旁，再以三柱疏散四盘。两段各需 49、15 步，合计 64，正好是 $4N_4-4^2+40$。若 $p\ge5$，先以 $p$ 柱整塔转移最小 $\binom p2$ 盘，再以少一柱疏散剩下的 $N_{p-1}+4$ 盘。按柱数归纳，费用为

$$
4\binom p2-2p+1+4N_{p-1}-(p-1)^2+40=4N_p-p^2+40 .
$$

整塔问题取相同分割，即为 Frame–Stewart 算法中的一种实现。接下来集中证明下界。

#### 2. 切分和余量

假设有反例，取一条全局最短疏散路径，长度为 $M$。盘从小到大编号。每盘首次离开 $A$ 必落在空柱上，因为比它大的盘仍在 $A$，比它小的盘不能承托它。各盘按从小到大的次序首次离源。

将非空允许柱的最终底盘最后移到该柱的时刻称为固定时刻。各允许柱按固定先后记为 $x_p,\ldots,x_3$，相应时刻为 $T_p,\ldots,T_3$。末态为空的允许柱以路径末尾的虚时刻补齐。置 $T_{p+1}$ 为起点。盘首次移动落在 $(T_{q+1},T_q]$ 内的组成 $G_q$，大小为 $k_q$。这些盘不能使用更早固定的柱，因为相应底盘均更小。故本组可用柱总计 $q$ 根，为

$$
\{A,x_q\}\cup R_q,\qquad R_q=\{B,x_{q-1},\ldots,x_3\},\qquad R_3=\{B\}.
$$

非空组的最大盘记为 $h_q$，其首次移动时刻为 $S_q\le T_q$，落柱为 $\ell_q$。若 $S_q=T_q$，称本组为正常组。记 $D_q$ 为 $T_q$ 固定的底盘，$e_q$ 为 $D_q$ 不属于 $G_q$ 的指示数，$I_q=G_q\setminus\{D_q\}$。因此 $|I_q|=k_q-1+e_q$。只计本组动作，分为三段。

- 截至 $S_q$ 含当步，费用 $P_q=4k_q-q^2+1+\lambda_q$。此前 $G_q\setminus\{h_q\}$ 已疏散并空出 $A,\ell_q$，故由 A6 有 $\lambda_q\ge0$。而且 $\lambda_q$ 至少是这条前段投影中恰走两步者没有用到的非源柱无序对数。
- 从 $S_q$ 后至 $T_q$ 含当步，费用为 $r_q+\beta_q$。这里 $r_q$ 是 $T_q$ 时在 $A$ 的本组盘数。因 $S_q$ 时本组全不在 $A$，故 $\beta_q\ge0$。
- 对 $d\in I_q$，记其 $T_q$ 后的步数为 $c_d$。各有 $c_d\ge1$，因为其余柱都还需腾空。记 $F_q=\sum_{d\in I_q}(c_d-2)_+$。对 $c_d=1$ 的盘，依 $T_q$ 时在 $A$ 或非源柱分别计入 $u_q,v_q$。故本段费用为 $2(k_q-1+e_q)-u_q-v_q+F_q$。

空组令 $\lambda_q=q^2-1$、$e_q=1$，余下各计数为零。记

$$
\delta=\binom{p-1}2-\sum_{q=3}^p v_q,\qquad
\varepsilon_q=k_q-\binom q2,\qquad
S=\sum_{q=3}^p\varepsilon_q=n-N_p+1\ge5 .
$$

这里 $\delta\ge0$。实际上，计入 $v_q$ 的盘永久落到固定更早的柱，约定 $B$ 排在最后。同一组若两盘从同一柱直接去同一终点，先走的较小盘会堵住较大盘。不同组也不能重复同一对。若后组盘可去那根终柱，该柱的固定时刻不早于后组的切分时刻。前组小盘必须一直留在共同原柱上，尚未首动的后组大盘不能赶在后组切分时刻占据原柱。即使前组盘恰在后组切分动作中离开，也不能同时将后组盘移上去。

三段精确相加，反例须满足

$$
\begin{aligned}
\Gamma&=M-(6n-p^2-2N_p+6)\\
&=\delta+\sum_{q=3}^p
  \bigl(\lambda_q+\beta_q+2e_q+(r_q-u_q)+F_q\bigr)\le9.
\end{aligned}\tag{2}
$$

所有项非负。空组单独贡献 $q^2+1\ge10$，故各组都非空，也没有虚时刻。

##### 2.1 最短性和缺失柱对

最大盘只能动一步。若它首次去允许柱，删掉后续该盘移动不影响小盘。若它首次去 $B$，删掉此步并交换此后两柱 $A,B$ 的名字，交接时两柱均无小盘，得到更短路径。故 $h_3=n$，$S_3=T_3$，否则最大盘在更早的固定时刻就已经首动，末组将为空。

每枚非最大盘初次离源后，在下一枚较大盘初次离源前不能再动。若它第二步回源，则删除往返不影响期间的小盘。若第二步去另一根非源柱，此时它从独盘柱移往空柱，交换整个前缀中的这两柱即可省一步。

令 $b_q=\beta_q+2e_q$。对不正常的组，$b_q\ge1$。若 $e_q=0$，这是因为固定动作不属于回源的 $r_q$ 步；若 $e_q=1$ 已有两步。若 $b_q=1$，则 $D_q$ 属于本组且 $D_q<h_q$。事实上 $h_q$ 到 $T_q$ 时仍在 $\ell_q$，尚未有更大盘首动，不能再动。$S_q$ 后至 $T_q$ 的本组动作除了 $D_q$ 的最后落位，其余均各把一枚盘送回 $A$ 并留到 $T_q$。因此 $\ell_q$ 上的本组盘只有 $h_q$。这就使柱对 $\ell_q\to x_q$ 缺失。本组的 $h_q$ 比 $D_q$ 大，后组不能用 $x_q$，而若前组有盘在它自己切分后一直等在 $\ell_q$ 上要去 $x_q$，就会挡住 $h_q$ 的首动。于是

$$
S_q<T_q\quad\Longrightarrow\quad b_q+\delta\ge2. \tag{3}
$$

##### 2.2 相邻组的局部估计

若截至 $S_j$，$G_j$ 已使用过本组每根可用非源柱，称该组用柱齐全。对 $q=j+1$，不论 $G_q$ 是否正常，都有

$$
\varepsilon_q+e_q\le F_q+\lambda_j+e_j . \tag{4}
$$

证明如下。$I_q$ 中各盘都在 $S_j$ 前至少动了一次。非源柱要给后组让路，源柱上的盘也要在后组首动之前离开。考察其中 $c_d\le2$ 的盘，在 $T_j$ 时分三类。

1. 位于 $x_q$ 的盘都比 $D_q$ 小。它们在 $T_q$ 避开 $x_q$ 和 $D_q$ 的来柱。若有这样的盘，则 $e_q=0$，来柱属于本组可用柱。因此反放至 $T_q$ 后，用一步、两步容量可知这类盘数至多 $K_q=\binom q2-1$。
2. 位于 $x_j$ 的只能是当步落定的底盘，至多 $e_j$ 枚。
3. 其余位置以后还要让路，故在 $T_q$ 至 $T_j$ 只走了一步。起点不可能为 $A$，否则它须在后组首动前移往一柱并留到 $T_j$，与后组用柱齐全冲突。终点也不可能为 $A$，因该步早于 $S_j$。若该步为 $w\to u$，则后组在 $S_j$ 以前的二步盘不能经 $w$ 去 $u$，也不能经 $u$ 去 $w$。前者要等旧盘离开 $w$，此后 $u$ 已被挡住。后者若先进入 $u$，则在 $w$ 腾空时会被旧盘压住。同向两枚旧盘不能先后直接从同一柱去同一柱并留到 $T_j$，反向时先动者会压住另一盘。因此各自占用互异的缺失柱对，数目至多 $\lambda_j$。

余下 $c_d\ge3$ 者至多 $F_q$ 枚。代入 $|I_q|=k_q-1+e_q$ 即得 (4)。

对正常组组成的相邻两组，若 (4) 取等，则 $c_d\le2$ 的盘中恰 $K_q$ 枚在 $T_j$ 时聚于 $x_q$，其余 $\lambda_j$ 枚在外面，后段超过两步的盘均恰为三步。这 $K_q$ 枚盘以后都不再移动。反放它们到 $T_q$，一步盘和二步盘同时满额，所有逆向允许柱都接收了一枚由逆向禁柱 $A$ 转来的二步盘，故其中最小盘是二步盘。它已无余步，并且挡住其余各盘。逆向三步容量不允许再来一枚本组盘到 $x_q$。所有外盘在 $T_j$ 以后恰余一步，因为只走过一步且在外面的名额都被 $c_d=2$ 的盘用尽。

#### 3. 只可能有一组缺柱

若 $j\ge4$ 缺柱，删去未用柱应用 A6，得 $\lambda_j\ge2j-1$。因此 $j\le5$。若 $G_3$ 缺柱，只可能是 $k_3=1$，此时 $\lambda_3=1-(4-9+1)=5$。两组同时缺柱会超过九步。若全部用柱齐全，条件性斜率八定理给出 $\Gamma\ge2S\ge10$，与 (2) 矛盾。只须考虑唯一缺柱组为 3、4 或 5。

#### 4. 末组只含最大盘

此时 $\lambda_3=5$，其他组都用柱齐全。$\lambda_4\le4$ 迫使 $k_4\le11$。若 $k_4\ge12$，由 A17 对 $k_4-1\ge11$ 有 $P_4\ge 1+6(k_4-1)-4^2-2N_4+10$，即 $\lambda_4\ge8$。若 $k_4=11$，A14 给出 $\lambda_4\ge4$。

令 $E=\sum_{q=5}^p\varepsilon_q$。由 (4) 求和，

$$
E\le \sum_{q=5}^pF_q+\sum_{j=4}^{p-1}\lambda_j+e_4-e_p .
\tag{5}
$$

若 $k_4=11$，则 $\lambda_4=4$，(2) 中其他项目除 $\lambda_3$ 外全零，故全组正常。若 $k_4\le10$，由 $S\ge5,\varepsilon_3=-2$ 得 $E\ge3$。若 $e_4=1$，没有 $G_4$ 的盘能去 $x_4$，而所有 $q\ge5$ 的盘在 $T_q$ 后只走一次者必须在 $S_{q-1}$ 前直达 $x_q$。两对去 $x_4$ 的柱对都缺失，所以 (2) 中 $\lambda_3+2e_4+\delta\ge9$，(5) 右侧至多 1，矛盾。故 $e_4=0$。若有异常组，(3) 与 (5) 右侧计费不重叠，于是 $\Gamma\ge5+2+3=10$，仍矛盾。因此两种盘数下均全组正常。

##### 4.1 末两组的直接落位

正常组有 $r_q=\beta_q=e_q=0$。对 $q\ge5$，令 $d_q=q-2-v_q\ge0$。这些后段一步盘均在 $T_{q-1}$ 前直达 $x_q$，每根原柱至多一枚。$v_3=0$。第 4 组可能有三种直接落位，分别为

$$
x_3\to x_4,\quad B\to x_4,\quad B\to x_3 .
$$

令 $d'_4=3-v_4$，故 $\delta=d'_4+\sum_{q=5}^p d_q$。

若 $v_4=3$，记第一种落位时刻为 $a$，另两种为 $b,c$，取

$$
U_4=\max(a,\min(b,c)).
$$

在 $U_4$ 前，第 5 组的小盘不可能永久落在 $x_4$ 或 $x_3$。对 $x_4$，因 $U_4\le \max(a,b)$；对 $x_3$，因 $a<T_3<c$，故 $U_4\le c$。而 $T_4$ 时在 $x_3,B$ 上的第 5 组盘必须在 $U_4$ 前离开，为下面的第 4 组直达盘让路。因此凡在 $T_4$ 至多余一步的 $I_5$ 盘，在 $U_4$ 时都在 $x_5$。已经在 $x_5$ 者也不能在 $U_4$ 前永久离开。

对 $q\ge6$，若 $d_{q-1}=0$，以 $U_{q-1}$ 表示 $G_{q-1}$ 后段直达盘中最晚的到达时刻。到该时刻为止，$T_{q-1}$ 时至多余一步的 $I_q$ 盘都已在 $x_q$。每一根外柱均有比它们大的直达盘要离开，且 $U_{q-1}<T_{q-2}$，永久停在 $x_{q-1}$ 或更晚固定的柱上都将挡路。

若 $k_4=11$，则所有 $F_q=0$，$v_4=3$，所有 $d_q=0$。对每个 $q\ge5$，本组 $I_q$ 在 $T_{q-1}$ 时至多各余一步，所以在 $U_{q-1}$ 齐聚，逆向两步容量给 $\varepsilon_q\le0$。于是 $S\le-2+5=3$，矛盾。

##### 4.2 高组至多再付一步

以下 $k_4\le10$，$E\ge3$。定义 $A_q=F_q+d_q+\lambda_{q-1}-\varepsilon_q$，$q\ge5$。由 (4) 得 $A_q\ge d_q$，由 (2) 得

$$
\lambda_p+\sum_{q=5}^p A_q+F_4+d'_4=\Gamma-5-E\le1 .
\tag{6}
$$

若 $v_4=2$，则各 $A_q=d_q=0$，(4) 处处取等。按第 2.2 节的等号结论，$T_{q-1}$ 时外面恰有 $\varepsilon_q$ 枚盘各只余一步，都不能去 $x_q$。对 $q\ge6$，在 $U_{q-1}$ 它们必须齐聚，故 $\varepsilon_q=0$。对 $q=5$，它们在 $T_4$ 时位于 $x_3$ 或 $B$，只能走第 4 组所缺的那一种直接落位，因为使用已有的一对会挡住较大盘。同一对只能有一枚盘，所以 $\varepsilon_5\le1$，与 $E\ge3$ 矛盾。

若 $v_4=3$，假设有 $d_i>0$，取最小的此类 $i\ge5$。时刻 $U_{i-1}$ 已定义，$I_i$ 中 $c_d\le2$ 者均已齐聚于 $x_i$。它们至多有 $K_i$ 枚。若等号成立，逆向两步容量取等，由最小盘已经走完两步可知其余盘也被冻结，逆向一步盘就是后段一步盘，与 $d_i>0$ 矛盾。故 $F_i\ge\varepsilon_i+1$，从而 $A_i\ge2$，不合 (6)。

于是所有 $d_q=0$。在 $U_{q-1}$ 未齐聚的 $I_q$ 盘中，$c_d\le3$ 者必恰走三步，并在 $T_{q-1}$ 只走过一步。它当时不能在 $x_q$，否则与同原柱的后段一步盘均直达 $x_q$ 且都留到 $T_{q-1}$，两盘互相阻碍。因此它当时位于外柱。由第 2.2 节的缺对单射，至多 $\lambda_{q-1}$ 枚。将 $U_{q-1}$ 时已齐聚且 $c_d\le3$ 的盘倒放至 $T_q$，对这部分用 A6。若把余盘也加进来，$c_d\ge4$ 者每枚至少提供四步，未齐聚的三步盘每枚只少一步，至多损失 $\lambda_{q-1}$ 步。由于 $v_q=q-2$，得到

$$
2(k_q-1)-(q-2)+F_q\ge4(k_q-1)-q^2+4-\lambda_{q-1}.
$$

即 $F_q+\lambda_{q-1}\ge2\varepsilon_q$，故 $A_q\ge\varepsilon_q$。求和与 (6) 及 $E\ge3$ 矛盾。

#### 5. 第四或第五组缺柱

令 $j\in\{4,5\}$ 为缺柱组下标，$m=j+1$。有 $\lambda_j\ge2j-1$。该组恰缺一柱。若 $j=5$ 缺两柱，则删去两柱按三柱应用 A6 得 $\lambda_5\ge25-9=16$。若 $j=4$ 缺两柱，则截至 $S_4$ 只可用源柱和一根非源柱，只能启动一盘。此时 $\lambda_4=12$。

##### 5.1 缺柱组必正常

若 $j=5$，则 $\lambda_5=9$，其余项目全零，所有组都正常。若 $j=4$ 且该组异常，由 (3) 及 $\lambda_4\ge7$，其余项目必须全零。特别地 $F_4=0,\lambda_3=0$。在 $T_4$ 时 $h_4>D_4$，此后 $h_4$ 永远不能到 $x_4$。在 $T_3$ 时它只能位于 $B$，且以后还须再动。但 $c_{h_4}\le2$。由第 2.2 节应用于 $q=4$，这枚盘从 $T_4$ 到 $T_3$ 只动一步而留在外柱，会造成 $\lambda_3\ge1$，矛盾。这就证明缺柱组正常。第 $j-1$ 组也正常，因 $j=4$ 时它是末组，$j=5$ 时已无其他余量。

记 $x=x_m,y=x_j$，$G_j$ 在截至 $S_j=T_j$ 的前段未用的柱为 $w\in R_j$。在 $T_j$ 时实际没有 $G_j$ 盘在 $w$ 上。

##### 5.2 缺柱对上一组的影响

若 $m\le p$，我们证明

$$
\varepsilon_m+e_m
\le j+\delta+\lambda_{j-1}+F_m+(r_m-u_m). \tag{7}
$$

令 $H=T_m,L=T_j,Z=T_{j-1}$。$G_{j-1}$ 用柱齐全且正常，故在 $L$ 时位于 $R_j$ 的 $I_m$ 盘都必须在 $Z$ 前离开原柱。$I_m$ 中 $c_d\ge3$ 者至多 $F_m$ 枚，$c_d\le2$ 且最终到 $x$ 的盘至多 $K_m$ 枚，后一条在 $e_m=0$ 时由从终点倒放至 $H$ 的两步容量得到。若 $e_m=1$，则 $x$ 上的固定底盘比本组所有盘都小，本组没有盘能终归 $x$，这一界也成立。只须估算其余盘，即 $c_d\le2$ 且最终不在 $x$ 的 $I_m$ 盘。下称这些盘为待计盘。

在 $H$ 时位于 $A$ 的待计盘至多 $r_m-u_m$ 枚。因为从 $A$ 一步到终点须早于下一组的首动，当时尚无 $x$ 以外可用的永久终柱。以下只考虑在 $H$ 时不在 $A$ 的待计盘。在 $L$ 时，$h_j$ 正从 $A$ 移到 $y$。较小的待计盘必须同时避开 $A,y$，故只能位于 $x$ 或 $R_j$。

**第一类，在 $L$ 时位于 $o\in R_j\setminus\{w\}$。** $G_j$ 用过 $o$，所以这枚盘在 $H$ 以后已移动至少一次。在 $Z$ 以前还要移开，故只能从 $o$ 一步永久去 $y$。同一柱至多一枚。它排除了全局直接落位 $o\to y$。因为 $G_j$ 若有此直达盘，则待计盘在其上方，须先行，抵达 $y$ 后却挡住它。$G_m$ 也不能提供这对，因为 $o$ 在 $y$ 固定前就要为 $G_j$ 腾空。所有更早的组仅余一步者只能去本组固定柱，所有更晚的组不能使用 $y$。故这一类逐枚对应到 $\delta$ 中互异的缺对。

**第二类，在 $L$ 时位于 $x$，且在 $H$ 时位于 $s\ne w$。** 它已有一步，另须离开，所以直接从 $s$ 到达 $x$ 并留到 $L$。同一原柱至多一枚。它排除全局直接落位 $s\to x$，因为只有 $G_m$ 能提供这对，而 $s$ 在 $L$ 前已被 $G_j$ 使用。若存在直达盘，则它也从 $s$ 直接到达 $x$ 并留到 $L$，较小者先到会挡住较大者。此处 $s$ 也可以是 $y$。这一类缺对与第一类的终点不同。

**第三类，在 $L$ 时位于 $w$，或者在 $H$ 时从 $w$ 直接到 $x$ 并在 $L$ 仍位于 $x$。** 再按永久落点划分。

- 终点为 $y$ 的至多 $j$ 枚。$L$ 时在 $w$ 而此后直接去 $y$ 的至多一枚。剩下的路径均从 $H$ 时的 $w$ 出发，恰走 $w\to t\to y$，中转柱 $t$ 至多有 $m-2=j-1$ 种。每种至多一枚。若两枚都这样走，较小者先从 $w$ 到 $t$，在较大者到 $t$ 前必须永久去 $y$，于是阻挡较大者到达 $y$。这同时计算了在 $L$ 时已从 $w$ 到 $x$ 的情形，不重复计入。
- 终点为比 $y$ 更晚固定的柱。因 $G_{j-1}$ 正常，待计盘不可能在 $Z$ 自己成为该时刻的底盘。它在 $Z$ 以后还须移动一次。若在 $L$ 时位于 $w$，它又须在 $Z$ 前先离开。因此这批盘在 $H$ 时均位于 $w$，在 $Z$ 时只走过一步，位置记为 $t$。同一 $t$ 至多一枚，因较小者从 $w$ 先走且留在 $t$ 到 $Z$，会阻止较大者到达。
- 若 $t\notin\{x,y\}$，则这一步发生在 $L$ 至 $Z$ 之间，且 $t$ 不是 $A$ 或 $x_{j-1}$。用第 2.2 节的缺对单射，至多 $\lambda_{j-1}$ 枚。此处待计盘来自再早一组，单射仍有效，因为它们在 $L$ 时已在 $w$，且均小于 $G_{j-1}$ 的盘。$w$ 是后组可用的非源柱。
- 若 $t=x$ 或 $y$，则对应的直接落位 $w\to t$ 必缺。若存在，它只能来自 $G_m$。更早组的直达盘必去本组固定柱，更晚的组不能用 $x$ 或 $y$，而 $G_j$ 在 $L$ 时没有盘在 $w$。该直达盘必须在 $Z$ 前移开，因为 $G_{j-1}$ 需要 $w$。它会和待计盘一起从 $H$ 时的 $w$ 直接去 $t$ 并留到 $Z$，矛盾。这些缺对的原柱是 $w$，与第一、二类不同。

以上各类穷尽了待计盘。合并得

$$
k_m-1+e_m\le K_m+F_m+(r_m-u_m)+j+\delta+\lambda_{j-1}.
$$

这就是 (7)。

##### 5.3 求和

若 $m\le p$，对 $q\ge m+1$ 使用 (4) 并相加，得到

$$
\sum_{q=m+1}^p\varepsilon_q
\le\sum_{q=m+1}^p F_q+\sum_{q=m}^{p-1}\lambda_q+e_m-e_p .
$$

与 (7) 相加，$e_m$ 抵消。右侧各项对应 (2) 中互不重复的费用，故

$$
\sum_{q=m}^p\varepsilon_q
\le j+9-\lambda_j-F_3. \tag{8}
$$

这里 $j-1\ge3$，$m\ge5$，$F_3$ 未被上述式子使用。若 $m>p$，左边为空和，式 (8) 仍由 (2) 成立。

若 $j=4$，前段至 $S_4$ 只用三柱，故 $P_4\ge 2^{k_4-1}$。由 $\lambda_4\le9$ 得 $2^{k_4-1}\le4k_4-6$，所以 $k_4\le4$。后者因为 $k_4=5$ 时左侧 16 大于右侧 14，此后左侧每步增量至少 16，而右侧每步增加 4。故 $\varepsilon_4\le-2$。末组在 $T_3$ 时其余 $k_3-1$ 盘全在 $B$ 上，至终点须三柱转移到 $x_3$，所以第 3 组在 $T_3$ 后的费用 $Q_3\ge2^{k_3-1}-1$。又 $Q_3=2(k_3-1)-v_3+F_3$，故 $F_3\ge\varepsilon_3=k_3-3$。当 $k_3\le3$ 这是非负性，当 $k_3=4$ 由 $7-6=1$，此后指数项每步增量至少 8。由 (8) 和 $\lambda_4\ge7$，

$$
S\le\varepsilon_3-2+4+9-7-F_3\le4 ,
$$

与 $S\ge5$ 矛盾。

若 $j=5$，则 $\lambda_5=9$ 且其他余量全零。第 3 组 $F_3=0$，故 $\varepsilon_3\le0$。第 4 组由 (4) 得 $\varepsilon_4\le0$。在 $T_4$ 时，第 5 组除其固定底盘外的所有盘都已聚在 $x_5$。这是因为每枚后段至多两步，$G_4$ 用柱齐全且正常，$\lambda_4=0$，所以第 2.2 节第三类的单次跨柱盘不能存在。将这些盘倒放至 $T_5$。当时 $A,x_5,w$ 三柱均无第 5 组的这些盘，故逆向一步盘最多两枚，二步盘最多五枚，因为除逆向源柱 $x_5$ 外的四柱中，$A,w$ 不能组成二步盘的柱对。因此 $k_5-1\le7$，即 $\varepsilon_5\le-2$。由 (8) 得 $S\le-2+5=3$，再次矛盾。

所有可能的缺柱位置都已排除，所以 (1) 成立。$\square$

代入 $p=6$ 得 $N_6=35$，$V_6(39)=144$，$d_6(40)=289$。代入 $p=5$ 得 $d_5(25)=191$，与 A20 一致。

### A25. 第六个相邻盘数的候选证明，六柱 41 盘

这是我的推断，不是文献里的原话。[独立稿件](research/general/第六个相邻盘数-候选.md)接续 A24，引用 A1、A2、A6、A14、A17 和 [A21 详细证明](research/general/所有组用柱齐全的斜率八.md)。当前为纸笔推导，尚待独立审查。[递推验算](research/check/verify_adjacent.py)检查 A22、A24、A25 在四至十二柱范围内适用的 26 个构造费用，全部与 A1 一致。它不检验任意路径下界。

#### 1. 目标与切分

设 $N_p=\binom{p+1}3$。拟证明对 $p\ge5$ 和 $n\ge N_p+5$ 有
$$
V_p(n)\ge 6n-p^2-2N_p+18. \tag{1}
$$
从而在 $n=N_p+5$ 处得到等号，且 $d_p(N_p+6)=8N_p-2p^2+97$。六柱时为 $V_6(40)=152$、$d_6(41)=305$。

采用 A24 第 2 节的全部记号。若 (1) 不成立，取最短反例路径（固定柱数、盘数后长度最短）。按最终底盘固定时刻 $T_p,\ldots,T_3$ 分组，$S_j$ 为第 $j$ 组最大盘 $h_j$ 的首动时刻。称 $S_j=T_j$ 为正常。缺柱指该组在截至 $S_j$ 的自身动作中漏用某根可用非源柱。记 $K_j=\binom j2-1,\ \varepsilon_j=k_j-\binom j2,\ b_j=\beta_j+2e_j$。由 A24 式 (2)，
$$
S=\sum_{j=3}^p\varepsilon_j=n-N_p+1\ge6,\qquad
\Gamma=\delta+\sum_{j=3}^p\left(\lambda_j+b_j+(r_j-u_j)+F_j\right)\le11. \tag{2}
$$
以下反复使用 A24 式 (4)。当 $G_{q-1}$ 用柱齐全时，
$$
\varepsilon_q+e_q\le F_q+\lambda_{q-1}+e_{q-1}. \tag{3}
$$
在 $T_{q-1}$，$I_q$ 中后段至多两步且不在 $x_q,x_{q-1}$ 的盘，每枚在 $(T_q,T_{q-1}]$ 只走了一步，给出一个 $G_{q-1}$ 前段二步盘没用的非源柱对。这是 (3) 中 $\lambda_{q-1}$ 的来源。

**不同组共用的缺对计数。** 在同一个区间 $(T_j,T_{j-1}]$ 内，无论盘来自哪一组，只要它们都比 $G_{j-1}$ 的盘小，且各自只动一次，起终点均为 $G_{j-1}$ 的可用非源柱，就能一起使用 A24 第 2.2 节的单射。沿同一方向的两盘先动者挡住后动者的终点，相反方向先动者压住后动者。若后组二步盘先用旧盘的起柱再去其终柱，起柱腾出时终柱已经被占。若反向走，它必须先离开旧盘的终柱以免被压住，当时起柱却未腾出。故这些旧盘总数不超过 $\lambda_{j-1}$。

**空组。** 空组单独耗费 $j^2+1$，只能是第 3 组。此时 $G_4,\ldots,G_p$ 全部用柱齐全，否则还需至少七步。$\lambda_4\le1$ 迫使 $k_4\le10$，因为 $k_4\ge11$ 时 A14 应用于 $k_4-1$ 盘给出 $\lambda_4\ge4$。对 $q\ge5$ 求和 (3)，得
$$
\sum_{q=5}^p\varepsilon_q\le \sum_{q=5}^p F_q+\sum_{j=4}^{p-1}\lambda_j+e_4-e_p\le1.
$$
故 $S\le-3+4+1=2$，矛盾。以下各组非空。若用柱全齐，A21 给 $\Gamma\ge2S$，不可能。缺柱至少耗费五步（第 3 组）或 $2j-1$ 步（$j\ge4$），故恰有一组缺柱，下标为 $3,4,5,6$ 之一。若 $j\ge4$，漏两根柱会使 $\lambda_j\ge j^2-(j-2)^2\ge12$（$j=4$ 时只能启动一盘），故只漏一柱。

#### 2. 第 5 或第 6 组缺柱

令缺柱组下标为 $j$，$m=j+1$。第 3 组正常，由三柱后段转移得 $\varepsilon_3\le F_3$，见 A24 第 5.3 节。

**正常性。** $j=6$ 时 $\lambda_j=11$ 已耗尽余量。$j=5$ 时 $\lambda_5\ge9$。若 $i=4$ 或 $5$ 异常，A24 式 (3) 给 $b_i+\delta\ge2$，故其他组均正常，且 $F_i=\lambda_{i-1}=0$。$G_{i-1}$ 用柱齐全。按最短性，$h_i$ 在 $T_i$ 仍停在首落柱，且 $h_i>D_i$。它不能去 $x_i$，在 $T_{i-1}$ 也不能处在 $x_{i-1}$。但它后段至多两步，按 (3) 必消耗一个 $\lambda_{i-1}$ 的缺对，矛盾。故 $G_j,G_{j-1}$ 都正常。

**两批盘合并计费。** 令 $L=T_j,Z=T_{j-1}$，漏柱为 $w$。若 $m\le p$，使用 A24 第 5.2 节。把其中在 $L$ 位于 $w$、在 $Z$ 位于 $x_m,x_j$ 之外且对应缺对的第三类盘数记为 $a$。沿用 A24 式 (7) 的证明，在用 $\lambda_{j-1}$ 估计第三类之前，按实际盘数 $a$ 计，得
$$
\varepsilon_m+e_m\le j+\delta+a+F_m+(r_m-u_m).
$$
A24 第 5.2 节的证明只用到缺柱组和紧随的组正常、后者用柱齐全、其余组无缺柱，对 $j=6$ 仍成立。与 $q\ge m+1$ 的 (3) 相加得
$$
\sum_{q=m}^p\varepsilon_q\le j+\delta+a+(r_m-u_m)+
\sum_{q=m}^p F_q+\sum_{q=m}^{p-1}\lambda_q. \tag{4}
$$
若 $m>p$，令 $a=r_m=u_m=0$，左侧为空和，仍可使用此界。

在 $Z$ 时，$I_j$ 的后段至多两步盘中，位于 $x_j$ 的盘倒放至 $L$ 时同时避开 $A,w,x_j$。逆向一步盘至多 $j-3$ 枚，二步盘至少缺 $\{A,w\}$ 一对，故总数至多 $K_j-2$。其余后段至多两步盘不可能在 $x_{j-1}$，设共有 $b$ 枚。由 (3) 的缺对论证，它们在 $(L,Z]$ 恰动一步，与前述 $a$ 枚盘合计满足 $a+b\le\lambda_{j-1}$。因此
$$
\varepsilon_j\le-2+F_j+b.
$$
对 $4\le q<j$ 使用 (3)，利用 $e_3=0$，再加 $\varepsilon_3\le F_3$、上式和 (4)。所得各费用只用一次，故
$$
S\le j-2+\Gamma-\lambda_j\le j-2+11-(2j-1)=10-j\le5.
$$
矛盾。

#### 3. 第 4 组缺柱

记 $x=x_5,y=x_4,z=x_3$，$H=T_5,L=T_4,Z=T_3$。有 $\lambda_4\ge7$，且三柱前段给出
$$
2^{k_4-1}\le P_4=4k_4-15+\lambda_4\le 4k_4-4.
$$
故 $2\le k_4\le5$。若 $k_4=5$，则 $\lambda_4=11$，其余费用全零，各组正常。用 A24 式 (7) 和 (3) 得 $\sum_{q=5}^p\varepsilon_q\le4$，因此 $S\le0-1+4=3$。以下 $k_4\le4$，故 $\varepsilon_4\le-2$。

##### 3.1 正常情形

若 $G_4$ 正常，漏柱 $w$ 是 $B,z$ 之一，另一根记为 $o$。如第 2 节，将 A24 式 (7) 中在 $(L,Z]$ 只动一步而占用缺对的盘数记为 $a$。由 (4) 的同一推导，
$$
\sum_{q=5}^p\varepsilon_q
\le4+\delta+a+(r_5-u_5)+\sum_{q=5}^p F_q+\sum_{q=5}^{p-1}\lambda_q.
\tag{5}
$$
结合 $\varepsilon_3\le F_3$、$a\le\lambda_3$ 得
$$
S\le -2+4+\Gamma-\lambda_4\le6 .
$$
要达到 6，必须 $k_4=4,\lambda_4=7,F_4=0,a=\lambda_3$，并且 (5) 中常数 4 必须取满。它来自 A24 第 5.2 节第三类终归 $y$ 的盘。其中经中转的至多三枚，故至少有一枚 $G_5$ 盘在 $L$ 位于 $w$，其后直接去 $y$ 并永久留下。

第 4 组除固定底盘外的三枚盘在 $L$ 时全在 $o$。它们后段至多两步。在 $Z$ 时若有一枚不在 $y$，因第 3 组正常而用柱齐全，该盘将按 (3) 占用一个缺对。但 $a=\lambda_3$，与第 1 节的合并计数矛盾。因此这三枚盘在 $Z$ 时全到了 $y$。直达至多一枚，经 $A$ 中转至多一枚，经 $w$ 中转也至多一枚。同一中转柱若用两次，先离开 $o$ 的较小盘必须先抵达并留在 $y$，阻止另一枚到达。故必有路线 $o\to w\to y$。然而上述 $G_5$ 小盘离开 $w$ 前挡住 $w$，离开后永久挡住 $y$，矛盾。

##### 3.2 异常情形

设 $S_4<L$。由最短性 $h_4$ 在 $L$ 时仍在首落柱，且 $h_4>D_4$。有 $b_4-e_4=\beta_4+e_4\ge1$。记
$$
J=\delta+(r_5-u_5)+\sum_{q=5}^p F_q+\sum_{q=5}^{p-1}\lambda_q.
$$
先从 $I_5$ 中去掉后段至少三步者（至多 $F_5$ 枚），以及后段至多两步且最终在 $x$ 者（倒放至 $H$，至多 $K_5$ 枚）。称余下者为待计盘。在 $H$ 位于 $A$ 的待计盘至多 $r_5-u_5$ 枚，因为从 $A$ 一步永久去别的终柱不可能。在 $L$ 位于 $y$ 的至多 $e_4$ 枚。

**若截至 $L$，$G_4$ 已用齐非源柱，或原漏柱就是 $y$。** 每枚待计盘在 $(H,L]$ 都已动过。即使 $G_4$ 从未使用 $y$，它在 $L$ 也要被腾空以接收底盘。在 $L$ 位于 $A,B,z$ 的待计盘，还必须在 $Z$ 前移开，故只能一步永久去 $y$，每根原柱至多一枚。位于 $x$ 者以后还要离开，故此前只走一步。已去掉 $H$ 时的源柱情形，故它从某非源柱 $s$ 直达 $x$ 并留到 $L$，排除全局直达对 $s\to x$。只有 $G_5$ 能提供此对，而其同向直达盘也必须在 $L$ 以前走，无法与待计盘共存。因而此类至多 $\delta$ 枚。对 $q\ge6$ 加 (3)，得
$$
\sum_{q=5}^p\varepsilon_q\le3+e_4+J,\qquad
S\le-2+3+e_4+\Gamma-\lambda_4-b_4\le4.
$$

**若漏柱 $w\ne y$ 直到 $L$ 仍未被 $G_4$ 使用。** 则 $w\in\{B,z\}$，$G_4$ 在 $S_4$ 前及当步用了 $y$ 和另一根 $o$。已剔除 $H$ 时在 $A$ 的待计盘，故剩下的盘中，凡在 $L$ 位于 $A$ 者，此前都已移动过，且必须在第 3 组首动前再动，故只能一步永久去 $y$，至多一枚。去掉这一枚及前述位于 $y$ 的例外，其余仍可用 A24 第 5.2 节的三类计数。具体地，在 $o$ 的只能直达 $y$，排除 $o\to y$。在 $x$ 且不来自 $w$ 的排除相应原柱直达 $x$ 的一对。在 $w$ 或从 $w$ 去 $x$ 者中，终归 $y$ 的至多四枚。终归 $z$ 者截至 $Z$ 从 $w$ 只走了一步，若停在 $x,y$ 则排除对应直达对，若停在其他柱则计入 $a$。这仍使用了 $G_4$ 在 $L$ 没有盘在 $w$、$G_3$ 正常且用柱齐全这两个事实。于是
$$
\sum_{q=5}^p\varepsilon_q\le 4+1+e_4+J+a.
$$
此时 $h_4$ 也要占用一项费用。它在 $L$ 时位于 $o$，比 $D_4$ 大，不能去 $y$，在 $Z$ 也不可能位于 $z$。若后段至少三步，计入 $F_4$。否则按 (3) 消耗一个与 $a$ 枚盘互异的缺对。因此 $a+1\le\lambda_3+F_4$。综上
$$
S\le -2+4+1+e_4+\Gamma-\lambda_4-b_4-1\le5.
$$
这排除了第 4 组缺柱。

#### 4. 末组只有最大盘

现在 $k_3=1$，$\lambda_3=5$。所有 $q\ge4$ 均用柱齐全。仍记 $x=x_5,y=x_4,z=x_3$，$H=T_5,L=T_4,Z=T_3$。设 $E=\sum_{q=5}^p\varepsilon_q$。由 (3) 得
$$
E\le\sum_{q=5}^p F_q+\sum_{q=4}^{p-1}\lambda_q+e_4-e_p
\le 6-\delta-\sum_{q=4}^p b_q+e_4. \tag{6}
$$
A24 第 4 节的估计给 $k_4\le11$，否则 $\lambda_4\ge8$。若 $k_4=11$，则 $\lambda_4\ge4$ 且 $E\ge3$。若 $k_4\le10$，则 $E\ge4$。

##### 4.1 在终点倒放第 5 组

后段至多两步且最终在 $x$ 的 $I_5$ 盘至多 $K_5$ 枚。考察后段至多两步而最终不在 $x$ 的盘。在 $S_4$ 之前每枚都已在 $H$ 后移动过，故在 $L$ 时不能位于 $A$。否则其后还须移开，此前仅一步回到 $A$ 却挡住 $h_4$ 的首动。

在 $L$ 位于 $y$ 者至多 $e_4$ 枚。位于 $x$ 者从 $H$ 只走一步，要么从 $A$ 出发，计入 $r_5-u_5$，要么排除同原柱直达 $x$ 的一对。在 $B,z$ 者至多余一步，必须直达 $y$ 或 $z$，分别排除 $B\to y,B\to z,z\to y$ 中的对应一对。后一断言用到第 3 组只有最大盘，第 4 组若有同向直达盘，则在该待计盘下方而无法到达，且更早组后段一步盘只能到本组固定柱。同一对至多一枚，故
$$
\varepsilon_5+e_5\le F_5+\delta+(r_5-u_5)+e_4 .
$$
与 $q\ge6$ 的 (3) 求和，得 $E\le\Gamma-5-\lambda_4$，其中 $e_4$ 可由 $b_4$ 支付。故 $k_4=11$ 时 $E\le2$，矛盾。以下 $E\ge4$。若 $e_4=1$，第 4 组没有盘能到 $y$，$B,z$ 直达 $y$ 的两对都缺，(6) 给 $E\le6-2-2+1=3$。故 $e_4=0$。

##### 4.2 若所有相邻组估计同时取等

以下证明在 $e_4=0$ 且 (3) 对 $q\ge5$ 全取等时，
$$
E\le\delta+\sum_{j=4}^{p-1} b_j . \tag{7}
$$
每个 $q\ge5$ 在 $T_{q-1}$ 都必须恰有 $K_q$ 枚后段至多两步盘聚在 $x_q$，否则 (3) 严格。因此 $e_q=0$。令 $j=q-1$。按 A24 第 2.2 节的倒放，$K_q$ 枚盘的逆向一步和二步容量都取满。即使 $G_q$ 异常，只须用 $D_q$ 在 $T_q$ 的来柱作为逆向禁柱，因为这些盘都比 $D_q$ 小，在 $T_q$ 避开该来柱。每根逆向允许柱都接收从禁柱转来的二步盘，最小者已经走完两步，挡住其余各盘，故这批盘此后不动。

取等还意味着后段至少三步者恰走三步。外盘以后不能到 $x_q$，否则连同上述 $K_q$ 枚盘倒放，违反 A6 三步容量。到 $T_j$ 只走一步、位于 $x_q,x_j$ 之外的盘数上限 $\lambda_j$ 已被两步盘用尽。这里即使后段共走三步，只要截至 $T_j$ 只走一步，同一单射仍适用，因为该步必早于 $S_j$，且若从 $A$ 出发必须早于第 $j$ 组首动，随后无法在原地等到 $T_j$。故外盘都只余一步，数目恰为 $\varepsilon_q$。

当 $j\ge5$ 时，它们要在第 $j-1$ 组用齐各柱之前让路，只能永久去 $x_j$。当 $j=4$ 时还允许 $B\to z$。每个非源柱出发的外盘都排除第 $j$ 组同方向的直达盘，且没有其他组能提供这一对。各对互异，故由 $\delta$ 支付。从 $A$ 出发者必须先于下一组首动去 $x_j$，每个 $j$ 至多一枚，且仅当 $G_j$ 异常才可能出现，计入 $b_j$。这就得到 (7)。

若有异常组，由 A24 式 (3) 有 $\sum b_j+\delta\ge2$。(6) 和 $E\ge4$ 迫使 $E=4,\sum b_j+\delta=2$，且 (3) 处处取等。由 (7) 得 $E\le2$，矛盾。

##### 4.3 正常组的最后两根柱

以下所有组正常。对 $q\ge5$ 令 $d_q=q-2-v_q$。第 4 组可能有三对后段直达盘 $z\to y,B\to y,B\to z$，依次记到达时刻为 $a,b,c$，缺失时取零。置 $d'_4=3-v_4$。有
$$
\delta=d'_4+\sum_{q=5}^p d_q,\qquad
T=\max\{L,\min(\max(a,b),\max(Z,c))\}.
$$
在 $(L,T]$ 内，第 5 组的盘不能永久到达 $y,z$。若 $T>L$，则 $\max(a,b)\ge T$，去 $y$ 会挡住第 4 组最后一枚直达 $y$ 的盘。去 $z$ 要等最大盘在 $Z$ 到达，并须让第 4 组若存在的 $B\to z$ 先到。这里 $T=L$ 时区间为空。

沿用 A21 第 4 至 6 节的 $U,W_q,z_q,D_q^*,B_q$，第 5 组的观察时刻改为上式的 $T$。为明确计数，$U$ 是 $I_5$ 中后段至多三步而在 $T$ 位于 $x$ 的盘，$z_5$ 是其中截至 $T$ 只走一步、以后还要动的盘数。其余后段至多三步的盘按 $4-c_d$ 加权求和为 $W_5$。令 $D_5^*$ 计其中在 $L$ 位于 $x$ 的盘数。我们证明
$$
W_5\le D_5^*+\lambda_4+2d'_4 . \tag{8}
$$

- 在 $L$ 位于 $x$ 而在 $T$ 已不在的盘，以后段的 $L$ 为界，此前至少一步，此后至少两步，因为不能在 $(L,T]$ 永久落在 $y,z$。故每枚贡献一，且从 $H$ 到 $L$ 恰动一步。
- 在 $L$ 不在 $x$ 的盘只能在 $z,B$，因为 $h_4$ 在 $L$ 从 $A$ 去 $y$。它们在 $H$ 至 $L$ 以及 $L$ 以后各至少一步，故权重至多为这两段各自只动一步的指示数之和。前段只动一步者由缺对单射至多 $\lambda_4$ 枚。
- 后段在 $L$ 以后只余一步者，若去 $y,z$，排除对应的第 4 组直达对，至多 $d'_4$ 枚。若去 $x$，则要等到 $T$ 以后才离开原柱。此时从 $z$ 出发者要求 $a=0$，因为 $a$ 若存在则 $a<Z$ 且 $a\le T$。从 $B$ 出发者要求 $b,c$ 至少缺一，因为两者若都存在则 $\min(b,c)\le T$。每根原柱至多一枚，这批也至多 $d'_4$ 枚。由此得 (8)。

令 $Q_q$ 为第 $q$ 组在 $T_q$ 后的步数。将 $U$ 从 $T$ 倒放至 $H$，恰有 $v_5+z_5$ 枚逆向一步盘。A6 的一步盘缺额贡献 $2(d_5-z_5)$，再计这 $z_5$ 枚盘各至少一步的后续动作，得
$$
Q_5\ge4(k_5-1)-25+4+2d_5-z_5-W_5 .
$$
A21 的 $B_5$ 是 $I_6$ 中在 $T_6$ 后总步数至多三步、在 $T_5$ 位于外柱且其后只余一步而永久去 $x_5$ 的那些原柱数（$p=5$ 取零）。它们与 $v_5,z_5,D_5^*$ 所用的原柱互斥。后三类均从 $H$ 直接到 $x$ 并至少留至 $L$，同一原柱至多一枚，而 $B_5$ 的较小盘先行会永久挡住 $x$。故 $z_5+D_5^*+B_5\le d_5$。

令 $C_q=\lambda_q+d_q+B_q$，$q\ge5$，$B_p=0$。结合 (8) 与 $P_5$ 的表达式，
$$
P_5+Q_5\ge 8k_5-2\cdot5^2+1+C_5-\lambda_4-2d'_4 .
$$
对 $q\ge6$，A21 第 6 节逐组不等式给 $P_q+Q_q\ge8k_q-2q^2+1+C_q-C_{q-1}$。其证明在 $q=6$ 只需第 5 组的直达盘在第 4 组末盘首动前全部去 $x_5$，不涉及第 3 组是否用齐。把各组相加，用 $C_p\ge0$ 以及
$$
P_q+Q_q=8k_q-2q^2+1-2\varepsilon_q+\lambda_q+d_q+F_q
$$
得到
$$
2E\le\sum_{q=5}^p(\lambda_q+d_q+F_q)+\lambda_4+2d'_4
\le\Gamma-5+d'_4\le6+d'_4 .
$$
又 (6) 给 $4\le E\le6-\delta\le6-d'_4$。故 $E=4,\delta=d'_4=2$，且 (3) 对 $q\ge5$ 全取等。式 (7) 再次给出 $E\le2$，矛盾。至此所有缺柱组均已排除，得到 (1)。

#### 5. 上界及六柱检验点

五柱时 $N_5+5=25$。先用五柱把最小 11 盘整塔移至一根允许柱，按 A1 费用为 39 步。剩余 14 盘按 A24 的四柱构造疏散，费用为 64 步，共 103 步。对 $p\ge6$，先移开最小 $\binom p2$ 盘，再用少一柱疏散 $N_{p-1}+5$ 盘，按归纳总费用为
$$
4\binom p2-2p+1+4N_{p-1}-(p-1)^2+48=4N_p-p^2+48.
$$
正好是 (1) 在 $n=N_p+5$ 的右端。由 A2 得 $d_p(N_p+6)=8N_p-2p^2+97$，使用上述分割和反向路径即为 Frame–Stewart 构造。六柱先用 49 步移开 15 盘，再以五柱疏散 25 盘用 103 步，整塔共 $2(49+103)+1=305$ 步。$\square$

### A26. 五柱 36 盘的分段下界与四柱引理（2026-12-16）

这是我的推断，不是文献里的原话。采用 A19–A20 的记号和其中的候选下界 $V_5(i)\ge8i-97$。令 $n=35$ 为疏散盘数。36 盘整塔的 Frame–Stewart 上界是 $383$，例如先移走最小 20 盘用 111 步，中间 16 盘用四柱 161 步，再复原最小 20 盘。由 A2 只需排除 $M=V_5(35)\le190$。删去任何一枚盘后，34 盘至少需要 175 步，故最短反例中每枚盘最多走 15 步。

第一根终柱 $x$ 的底盘固定时刻为 $H$。在 $H$ 及以前已首动的 $k+1$ 盘中，除该底盘外的 $k$ 盘称为旧盘，$r=34-k$ 枚未首动盘称为新盘。设 $P$ 为截至 $H$ 的步数，$Q$ 为旧盘在 $H$ 之后的步数，$L$ 为新盘步数。由 A19 的前段切分，$P\ge V_5(k)+1$。新盘只能在四柱上疏散，故 $L\ge V_4(r)=(\Phi_4(r+1)-1)/2$。取 $T$ 为两根其他允许柱在新盘动作中较早的末用时刻，按 A19 记录截至 $T$ 的覆盖数 $b$。

**完整覆盖段内始终在外的盘。** 取其中任一段，含首末两个新盘动作。任取 $s\ge1$ 枚旧盘，要求在这整段内从来没有放在 $x$ 上。它们在这段中的总步数至少为
$$
J(s)=\frac{\Phi_4(s+2)-1}{4}.
$$
事实上第一步和最后一步使用的无序柱对不同，因为末步至少补进一根未用柱。所有旧盘都小于新盘，在这两个时刻分别避开相应柱对。所取旧盘始终只用另外四柱，故起终两端的支撑分别包含在两个不同的二元柱集内。覆盖要求每一枚都动过，否则其所在柱不能被新盘使用。两集不交可用 [Grosu 预印本引理 12](https://arxiv.org/pdf/1508.04272#page=4)，相交一柱可用[引理 16](https://arxiv.org/pdf/1508.04272#page=7)，二者都给出所示下界。不同段只共享新盘动作，因而旧盘费用可以跨段相加。约定 $J(0)=0$。仅在两端避开 $x$ 的盘不能据此纳入四柱投影。

**至少三个覆盖段时只剩一个盘数。** A19 第一部分第 3.1 节的论证只将 $H$ 后至多走三步的旧盘放入集合，其余各计四步，无须七步上限。因此当 $b\ge3$ 时有 $Q\ge4k-21$，从而
$$
M\ge291-12r+V_4(r).
$$
四柱费用在 $9\le r\le14$ 时为 $8r-48$，在 $14\le r\le20$ 时为 $16r-160$，其前增量至多 8，其后增量至少 16。故右端在 $r=14$ 时最小为 187，左右相邻两点都为 191。反例只能有 $r=14,k=20$，并且
$$
(P-64)+(Q-59)+(L-64)\le3
$$
的三项均非负。这一步把有至少三段覆盖的反例限制到一个四柱 14 盘疏散问题。

### A27. 五柱 36、37 盘的纸笔候选证明（2026-12-16）

这是我的推断，不是文献里的原话。详见[低覆盖证明](research/next/new-old-small.md)和[多次覆盖证明](research/next/old-many.md)。依赖 A19–A20 的五柱下界，可用 A23 替代其中有限计算。取 $n=35,36$，沿用 A26 的记号，$k+r=n-1$。证明 $M\ge16n-369$。对所有 $n$ 都有 $P\ge8k-96$。

**插入小盘塔。** 在每个完成覆盖的动作之前切开，至 $T$ 得 $b+1$ 个最多用三柱的块。新盘投影中加 $d$ 枚最小盘，初态在 $A$，每块开始前用四柱把小盘整塔转到本块未用的一柱。大盘不动，且都可承托小盘。$T$ 后将小盘塔放在 $y$，尾段不再使用该柱。故
$$
L\ge V_4(r+d)-(b+2)\Phi_4(d). \tag{1}
$$
空块也可这样处理。

**低覆盖。** 在 $H$ 至 $T$ 的某个新盘动作 $C$，旧盘在 $x$ 与另外两根未用外柱，数量分别为 $g,i,j$。在 $x$ 的盘倒放至 $H$ 给 $V_5(g)$。外柱上的盘正放至新盘下次使用该柱，得到疏散，因新盘动作两端均须避开。若无下次使用，该柱只能是 $A,B$ 之一，正放至终点即可。若此前新盘也用过该柱，倒放至上次使用再给一次疏散。三批盘互异，同一批的前后段不重计。

当 $b=1$ 时取第一覆盖完成点，得 $Q\ge V_5(g)+2V_5(i)+2V_5(j)\ge4k-33$。当 $b=2$ 时取第二覆盖完成点，仍在外的旧盘若到过 $x$ 已一进一出，否则每段至少动一次，故 $Q\ge V_5(g)+2(i+j)+V_5(i)+V_5(j)\ge4k-27$。当 $b=0$ 且至 $T$ 用过三柱时，取 $C=T$，至少一根空闲外柱用过，故 $Q\ge V_5(g)+2V_5(i)+V_5(j)\ge4k-48$。这些式子只用 $V_5(t)\ge\max(2t-3,4t-21)$。将 (1) 与 $V_4(t)\ge\max(8t-48,16t-160)$ 结合，有

| 条件 | (1) 中的 $d$ | $L$ 的下界 | $M$ 的下界 |
|---|---|---|---|
| $b=0$ 且用三柱 | 3，6 | $\max(8r-34,16r-98)\ge12r-66$ | $12n-222$ |
| $b=1$ | 3，6 | $\max(8r-39,16r-115)\ge12r-75$ | $12n-216$ |
| $b=2$ | 1，3 | $\max(8r-44,16r-132)\ge12r-88$ | $12n-223$ |

在 $b=1$ 行，$r\le9$ 用第一项，$r\ge10$ 用第二项。若至 $T$ 至多用两柱，新盘最多启动一枚，余下 $r-1$ 枚用三柱转到 $z$，故 $L-10r\ge-35$（$r=0$ 单列，正整数上 $2^{r-1}-1-10r$ 在 5 取最小值）。按 A20 令 $a$ 为 $H$ 时在 $A$ 的旧盘数，则 $P\ge8k-96+a$。每枚旧盘还需动，后段只动一次且在 $H$ 不在 $A$ 的最多六枚，因从 $B,y,z$ 只能直达更早固定的终柱，$B$ 排在最后，同向一对至多一枚。故 $Q+a\ge2k-6$，推出 $M\ge10n-147$。以上均足够。

**多次覆盖。** 令 $t_i$ 为第 $i$ 次完成覆盖的时刻。若 $Q\ge8k-97$，结合 $L\ge16r-160$ 即得目标。否则每个 $t_i$ 都有旧盘在 $x$ 外面，因同时齐聚则可倒放至 $H$。设 $b\ge3$。在 $t_3$ 位于 $x$ 的旧盘为 $X$，其余为 $O$。$O$ 中在 $H$ 后至此只走两步者有 $h$ 枚，必直达 $x$ 再离开，且 $t_1$ 时仍在 $x$，否则不足以避开前两段的全部新盘动作。其余 $O$ 盘已走至少三步。$X$ 中只走一步者也在 $t_1$ 已直达 $x$。这两类在 $H$ 避开 $x$ 与固定盘来柱，且同一原柱至多一枚，故 $X$ 中一步盘至多 $3-h$ 枚。由 A6，倒放 $X$ 的二步盘至多六枚，三步以内至多九枚，故 $X$ 已花至少 $4|X|-21+2h$ 步。

令 $u_d$ 为旧盘 $d$ 在 $t_4,\ldots,t_b$ 位于外面的次数。每次在外都须在对应的覆盖段动过，最后一次在外以后还须再动一次，因为 $A,B$ 要清空，$y,z$ 尚须给新盘让路。因而 $t_3$ 以后 $O$ 中每盘至少再动 $u_d+1$ 次，$X$ 中至少 $u_d+\mathbf1_{u_d>0}$ 次。相加得
$$
Q\ge4k-21+h+\sum_d u_d+\#\{d\in X:u_d>0\}\ge4k-21+b-3.
$$
若 $b\ge4,k\ge21$，最后的下界还可增一。否则所有不等式取等，$h=0$，每个后续切点恰有一枚外盘且来自 $O$。若 $O$ 中某盘在 $t_4$ 位于 $x$，以后又在某切点位于外面，则进入 $x$ 的这一步既未计入在外的覆盖段，也非末次在外后的步数，不能取等。故所有后续切点的外盘均为同一枚，恰走 $b+1$ 步。其余 $k-1$ 枚在 $t_4$ 倒放，得 $Q\ge8(k-1)-97+b+1$，比假设的等号多 $4(k-20)$ 步，矛盾。

结合 (1) 的 $d=1$ 得 $M\ge12n-134+V_4(r+1)-12r\ge12n-226+4|r-13|$，因四柱疏散在 14 盘处增量由 8 变为 16。仅 $n=36,r=13,k=22$ 时还缺一步。$b\ge4$ 时用上述改进。$b=3$ 时 (1) 取 $d=2$ 得 $L\ge80-15=65$，加 $P\ge80,Q\ge67$ 亦足够。

**上界。** 小 20 盘先整塔转移用 111 步，四柱疏散其余 15 或 16 盘用 80 或 96 步。故 $V_5(35)=191,V_5(36)=207$，由 A2 得 $d_5(36)=383,d_5(37)=415$。这里的等号依赖此前的项目证明稿，尚未作形式化验证。

### A28. 十二个完整覆盖段与有序落位（2026-12-16）

这是我的推断，不是文献里的原话。详见[有序落位稿](research/next/ordered.md)及[必要条件的双重枚举](research/next/check_order.py)。证明依赖 A6、A19–A20 和四柱定理，可单独使用，不需假设候选反例的疏散盘数。以下给出推导。

#### 1. 定理与有序落位

用 $V_p(s)$ 表示把一座 $s$ 盘整塔移离起柱、同时清空另一根指定柱的最少步数。考虑从 $A$ 的 $n$ 盘整塔出发清空 $A,B$ 的五柱路径。在允许柱中，首个最终底盘 $D$ 于时刻 $H$ 从 $u$ 移到 $x$ 并永远留下。此前及当步已首动者除 $D$ 外共 $k$ 枚，称为旧盘。尚未首动的 $r=n-1-k$ 枚称为新盘，它们都比各旧盘和 $D$ 大，只使用 $A,B,y,z$。记 $H$ 后旧盘的步数为 $Q$。

按新盘动作将 $y,z$ 较早的最后使用时刻记为 $T$。未使用者取 $H$。从第一个新盘动作扫描至 $T$（含），累计用过全部四根外柱即完成一个覆盖段，完成动作兼作下一段首步。记各完成时刻为 $C_1,\ldots,C_b$。割点状态取该步刚完成时。

**定理。** 若 $b\ge12$，则 $Q\ge8k-97$。无须预设单盘步数上限，也无须路径最短。

只保留 $H$ 后走至多七步的旧盘，组成集合 $J$。其余每枚已贡献至少八步。每枚 $J$ 盘都比 $D$ 小。否则它不能去 $x$，每一段都要移动，超出七步。因而 $H$ 时 $J$ 盘均不在 $x,u$。用 $q_d$ 表示 $d\in J$ 在 $H$ 后的步数，用 $q(U)=\sum_{d\in U}q_d$ 表示子集总代价。

从大到小处理 $J$ 的盘。起初时刻为 $H$，每次选取该盘在上次选取时刻之后第一次落到 $x$ 的动作，并把时刻推进至此。若全部成功，删去每枚盘在其选定动作之后的所有移动。删改后仍合法，因为永久留下的盘都大于其后仍需移动的所有盘，不会阻碍它们。各盘的保留动作中没有一枚在原路径上受到已删去移动的盘的支撑要求，放到空柱同样合法。倒放保留路径，从 $x$ 的整塔清空 $x,u$，得到 $q(J)\ge V_5(|J|)\ge8|J|-97$。这也适用于任意成功选取的初段。

以下假设在某枚盘首次失败。在每次选取的动作前后，更小的所有盘都避开 $x$ 和来柱。对每一枚已经处理的盘，考察从上次选取时刻到本次选取时刻之间的时间区间。首区间从 $H$ 起，失败盘的区间到整条路径末尾。各盘在各自区间内到右端动作以前始终在外柱，失败盘一直在外柱。

#### 2. 只记录各区间含有的覆盖完成步

删去不含任何 $C_j$ 的区间，按原顺序将剩余区间所含 $C_j$ 的数目记作 $l_1,\ldots,l_p$，对应的旧盘记作 $d_1,\ldots,d_p$。这些数都是正整数，和为 $b$。覆盖完成步移动新盘，故不与任何选定动作重合。即使删去若干空区间，相邻两块之间仍有一次选定动作，其时所有后续盘都在 $x$ 外。

固定 $d_i$，只看前 $i$ 块中各 $C_j$ 的状态。称某块为内块，若该盘在该块至少一个 $C_j$ 时在 $x$。否则称为外块。第 $i$ 块一定是外块。以下是从 $H$ 到第 $i$ 块最后一个 $C_j$ 的步数下界。

1. 每个外块收取 $l_j$ 步。每个在外的覆盖完成步在其进入段内都要求该盘至少动一次。若始终静止，所在外柱一经新盘使用就会冲突。第一段从 $H$ 算起，共用边界只移动新盘。
2. 每个内块收取一步，若紧前一块也是内块，再多收一步。若第 1 块为内块，至少要进入 $x$ 一次，可以计到本块最后一个处在 $x$ 的覆盖完成步。紧前一块为外块时，从前块最后的覆盖完成步到本块第一次处在 $x$ 的覆盖完成步之间至少要进入一次。连续两个内块，从前块最后一次处在 $x$ 的覆盖完成步到本块第一次处在 $x$ 的覆盖完成步之间，因有更大盘按序落到 $x$，必须先离开再进入。这些时间区间与第 1 项不重叠，彼此也不重计动作。
3. 以上计数后还至少要再动一次。此时 $d_i$ 在外，$A,B$ 终须为空，而 $y,z$ 的最后使用不早于此步。若该步本身使用某柱，旧盘当时就不在该柱。

记前 $j$ 块以外块、内块结束的第 1、2 项最小费用分别为 $E_j,X_j$。初始 $E_0=0,\ X_0=+\infty$，于是
$$
 E_j=\min(E_{j-1},X_{j-1})+l_j,\qquad
 X_j=\min(E_{j-1}+1,X_{j-1}+2). \tag{1}
$$
因此 $q_{d_i}\ge E_i+1$，对每个 $i$ 必有 $E_i\le6$。每次延长序列，$\min(E_j,X_j)$ 至少增加一，故 $p\le6$ 且 $l_i\le6$。

#### 3. 哪些盘的移动受到强制

对每个前缀 $1,\ldots,i$ 可分别施加以下附加条件，仍用 (1)。若所得 $E_i>6$，则这枚 $d_i$ 不能满足所加条件。

- **计算一。** 令 $X_1=2$。这是禁止该盘在 $H$ 至 $C_1$ 恰走一步到达 $x$ 时的下界。若第一块为内块，盘在该块第一次处在 $x$ 的覆盖完成步已经走了至少两步，否则只走一步且必在 $C_1$ 就在 $x$。称这样被迫只走一步到 $C_1$ 的盘为直达盘。
- **计算二。** 令 $X_1=3$。若第一块为内块，可计到其中最后一个处在 $x$ 的覆盖完成步。若禁止在该步之前（含）只走过至多两步，则这个替换成立。因此被迫违反者在第一块最后一个处在 $x$ 的覆盖完成步只走过至多两步。尤其若没有直达盘，路线必为从原柱经另一外柱再到 $x$，这两步在该覆盖完成步以前完成。它一旦在 $C_1$ 以前抵达 $x$ 就会留到 $C_1$。
- **计算三。** 只用于 $l_1=1$。令 $X_2$ 至少为 3。若第 2 块为内块而直到该块第一次处在 $x$ 的覆盖完成步只走两步，则必在 $C_1$ 时已走一步而仍在外柱。其后从该柱只走一步到 $x$，而且这一步必在 $d_1$ 的选定动作以后，因为它在该动作时不能位于 $x$。故禁止此情形时，$X_2$ 的费用至少为 3。

以下枚举每次试 $l_i=1,\ldots,6$，保留 $E_i\le6$ 的前缀，长度达到 6 即止。亦可直接逐个枚举内外块选择核对 (1)。运行命令为 `python -B research/next/check_order.py`。共有 609 个可保留前缀（含空序列），总和最大 15。其中和至少 12 的有 118 个。

| $l_1$ | 序列数 | 计算一至少迫出几枚直达盘 |
|---:|---:|---:|
| 1 | 4 | 0 |
| 2 | 0 | — |
| 3 | 4 | 3 |
| 4 | 16 | 2 |
| 5 | 36 | 1 |
| 6 | 58 | 0 |

每个数码代表一个正整数。计算一没有迫出任何直达盘的序列只有下列八种。

- $151311,15132,15411,1542$。计算三至少迫出两枚所述盘。它们在 $C_1$ 的原柱不同，若同柱，较小者须先行并留在 $x$ 至少到第 2 块第一次在 $x$ 的覆盖完成步。两盘从 $C_1$ 走一步直接到 $x$，必都在第 2 块首个覆盖完成步以前抵达，因为下一段用齐所有外柱。故较小者会挡住另一枚。两盘在 $C_1$ 占满两根可用外柱，且都要等到 $d_1$ 的选定动作以后才离开。$d_1$ 在 $C_1$ 位于其中一柱，而这两枚盘都比它小，所以它连原柱都无法离开，矛盾。
- $61311,6132,6411,642$。计算二至少迫出两枚相应的盘，见第 6 节。

下文只需讨论 $3\le l_1\le6$。第 1 块对应盘记为 $d$，它的选定落位时刻记为 $R$。因为还有后续非空块，$d$ 必已成功。$C_{l_1}<R<C_{l_1+1}$。将 $J$ 中比 $d$ 大、比 $d$ 小的盘分别记为 $G,S$，令 $m=|G|,\ s=|S|$。所有 $G$ 盘已在 $C_1$ 前按序完成选取。由 (1) 有 $q_d\ge l_1+1$。

#### 4. 三段费用

在 $H$ 和 $R$，$S$ 均避开 $x$ 和另一柱。先估计从其中任一端出发、至少经过三个完整覆盖段的费用，允许从 $R$ 向前倒放。倒放时取连续四个原覆盖完成步，从最晚一步到最早一步，得到三段。两个相邻覆盖完成步所夹区间含两端步，使用全部外柱。各边界步不移动旧盘。正放从 $H$ 出发则用前三段。以下称这三段的完成时刻为 $U_1,U_2,U_3$。

取这条路径中总共至多三步的 $S$ 盘，其余每盘已付四步。在 $U_2$ 位于 $x$ 的这一批盘有 $g$ 枚。从 $U_2$ 倒放至所取起点是一次五柱疏散。若逆向一步盘有 $a$ 枚，按 A6 二步盘至多六枚，至多三步的盘至多九枚，故代价至少为
$$
4g-2a-6-9=4g-15-2a .
$$
在 $U_2$ 位于外柱的至多三步盘，此前已走至少两步。如果曾在 $x$，须一进一出，否则两段各须走一步。其后第三段又至少一步，故恰走两步加一步。在 $U_2$ 只有两根可用外柱，在 $U_3$ 只有两根外柱和 $x$ 可用。同一起终柱对至多一枚直达，所以这类盘数 $h\le6$。得到
$$
\text{三段费用}\ge4s-15-2a-h\ge4s-27 . \tag{2}
$$

正放从 $H$ 起时，记 $S$ 中在 $C_1$ 已一步直达 $x$ 的实际盘数为 $v$。上式中的逆向一步盘必在 $C_1$ 时已直达。另有 $h$ 枚盘中在 $C_1$ 位于 $x$ 的，因到 $C_2$ 前须离开且截至 $C_2$ 总共才走两步，也必是直达盘。这两类合计至多 $v$ 枚。其余在 $C_1$ 位于外柱的盘，从 $C_1$ 至 $C_2$ 只走一步，起终各至多两根外柱，故至多四枚。因此 $a\le v,\ h\le4+v-a$，得到
$$
\text{从 }H\text{ 到 }C_3\text{ 的费用}\ge4s-19-2v . \tag{3}
$$

从 $R$ 正放，$C_{l_1+1}$ 到 $C_{l_1+4}$ 间还有三段。利用第 3 个完成步后在外的盘仍须移动，可以加强为
$$
\text{从 }R\text{ 到路径末尾的费用}\ge4s-21 . \tag{4}
$$
具体地，仍只看从 $R$ 后至多三步的盘。在第 2 个完成步位于外柱的每一枚盘已走两步，余下一步必须在第 3 段内永久去 $x$，故至多两枚。若第 3 个完成步时这批至多三步的盘全在 $x$，直接反投至 $R$，应用 A6 得证。否则有一枚盘从第 2 个完成步时的 $x$ 离开并在第 3 个完成步以后还要再动。把第 2 个完成步时在 $x$ 的盘反投到 $R$，再给其中这枚盘计两步，足以补上外面至多两枚三步盘各差的一步。证得 (4)。

#### 5. 至少一枚直达盘

若 $v\ge1$，所有 $G$ 盘的选定到达都早于任一直达盘到达 $x$。因为直达盘较小，到达后留至 $C_1$，不能让更大的盘落到它下面。故在 $G$ 的保留路径中，直达盘原柱一直由更小盘阻挡。它与 $x,u$ 不同。因此删去此柱并倒放，有 $q(G)\ge V_4(m)\ge8m-48$。若 $v\ge2$，不同直达盘原柱互异，删去两柱，倒放后为三柱整塔转移，所以
$$
 q(G)\ge 2^m-1\ge8m-17 .
$$
最后的不等式在 $m=3,4$ 取等，之前增量不超过八，之后增量不小于八。

若 $v=1$，由 (3)、(4) 得 $q(S)\ge8s-42$，又 $q_d\ge4$，因此
$$
 q(J)\ge8|J|-(48+42+4)\ge8|J|-97 .
$$
若 $v\ge2$，由 (2)、(4) 得 $q(S)\ge8s-48$，于是 $q(J)\ge8|J|-(17+48+4)$，也已足够。

#### 6. 没有直达盘

现在 $v=0$。按第 3 节只剩 $l_1=6$ 的四种序列。$d$ 在 $C_1,\ldots,C_6$ 时都在外，每个覆盖段恰动一次，第七步在 $R$ 落到 $x$。记它在 $H$ 时的柱为 $a$，首步为 $a\to c$。从第一步新盘动作到 $C_1$，新盘用齐全部四柱，$d$ 必在这里移动，故其首步在 $C_1$ 前，随后停在 $c$ 至 $C_1$。有 $a,c\ne x$ 且 $a\ne u$。

**先估计较小盘。** 从 $H$ 到 $C_3$ 用 (3)，从 $R$ 倒放经过 $C_6,C_5,C_4,C_3$ 用 (2)，从 $R$ 到终点用 (4)。区间不重计，故
$$
 q(S)\ge12s-19-27-21=12s-67 .
$$
另有 $q(S)\ge5s-3$。事实上每枚盘在 $H$ 至 $R$ 至少走三步，若不进 $x$ 须六步，若只用两步进出 $x$，在 $C_1$ 必已一步直达（首段必须移动，此前若已离开 $x$，第二段无法让路），与 $v=0$ 矛盾。$R$ 后每盘还须动，若只走一步则只能永久去 $x$，因为之后又要用齐四柱。$R$ 时各盘避开 $x$ 和来柱，同一原柱只可一枚，故至少再花 $2s-3$ 步。当 $s\le9$ 用后一界，当 $s\ge10$ 用前一界，均得
$$
 q(S)\ge8s-30. \tag{5}
$$

**再估计较大盘。** 在按序选定并保留的 $G$ 路径中，所有盘至迟在 $C_1$ 已到 $x$ 并留下。把 $H$ 时在 $a$ 的盘记为 $G_a$，其余记为 $G_*$。每枚 $G_a$ 盘在 $d$ 首步之前都不能动。$d$ 首步时，保留路径的 $c$ 上没有 $G$ 盘，因为留在 $c$ 的盘会被 $d$ 挡住，无法在 $C_1$ 前到 $x$。这一断言也适用于先前已经选定的盘，因为在保留路径中它们仍在 $x$。在只保留 $G_*$ 的投影中，这时 $a,c$ 都空。将 $d$ 首步以后这部分路径的 $a,c$ 对换，交接合法，且全程不再使用 $a$。倒放得到四柱疏散，故
$$
 q(G_*)\ge8|G_*|-48. \tag{6}
$$

若 $G_a$ 非空，记其中最后一枚选定落到 $x$ 的时刻为 $Z<C_1$。从 $d$ 首步至 $Z$，这批盘从 $a$ 整塔到 $x$，都不能用 $c$。下面说明还可少用一柱。

取计算二迫出的两枚 $S$ 盘。每枚在第一块最后一个处在 $x$ 的覆盖完成步之前恰走两步，因为不存在直达盘。这个完成步至少是 $C_2$。否则 $C_2,\ldots,C_6$ 各需一步，最后还要再动，合计至少八步。它们首次处在 $x$ 的覆盖完成步至迟是 $C_2$，否则在 $C_1,C_2$ 已走两步还没到 $x$。因此两盘都从 $H$ 起经一根外柱再到 $x$，且到 $C_2$ 仍在 $x$。它们到达 $x$ 的时刻均晚于 $Z$，否则挡住最后选定的 $G_a$ 盘。在 $d$ 首步时，两盘都不在 $a,c$，也不在 $x$。

- 若其中一枚盘在 $d$ 首步至 $Z$ 之间保持不动，它所在的柱被挡住，可直接删去。
- 否则两盘都在这段内移动。每枚只能是从原柱到中转柱的第一步，且留在中转柱到 $Z$。两枚的中转柱不同，若相同，较小者压在较大者上面，须先去 $x$，但它到达后留至 $C_2$，挡住另一枚。故有一枚的中转柱 $t$ 不同于 $c$，记原柱为 $w$。它移动之前 $w$ 始终不可用。移动时在保留路径中恰有 $w,t$ 两柱都无 $G_a$ 盘，因为 $G_a$ 开始全在 $a$，而 $w\ne a$，且若仍有盘在 $t$，以后无法在 $Z$ 前离开。将此步以后的 $w,t$ 对换，接口合法，起终整塔不变，于是全程不使用 $c,w$。

故 $q(G_a)\ge2^{|G_a|}-1\ge8|G_a|-17$，空集时也成立。由此与 (5)、(6) 和 $q_d=7$ 得
$$
 q(J)\ge8|J|-(30+48+17+1)\ge8|J|-97 .
$$
加回每枚至少八步的其余旧盘，定理得证。$\square$

#### 7. 所得范围

五柱前段费用 $P\ge1+V_5(k)\ge8k-96$，新盘费用 $L\ge V_4(r)\ge16r-160$，故当 $b\ge12$ 时
$$
 M=P+Q+L\ge16n-369 .
$$
这里的结论无盘数限制，仍以五柱至 35 盘稿中的一般下界为前提。脚本中的 15 是所列必要条件对失败序列总和的上界，不能由此推断有满足这些序列的汉诺塔路径。对 $b\le11$ 的情形还须另行研究。

### A29. 五柱整塔至 40 盘的合并证明（2026-12-16）

这是我的推断，不是文献里的原话。[合并稿](research/next/五柱至40盘-合并证明.md)按覆盖次数分类，详证分附于下列五个引理文件。结论以 A19–A20 为前提，仍需独立审查。

#### 1. 整塔盘数与疏散盘数

设 $d_5(N)$ 为五柱中 $N$ 枚盘从一柱整塔移到另一柱的最短距离。记 $V_5(n)$ 为五柱中从 $A$ 的整塔出发、末态清空 $A,B$ 的最小代价。按整塔与疏散的恒等式 $d_5(n+1)=2V_5(n)+1$，要证
$$
d_5(N)=32N-769\qquad(35\le N\le40)
$$
只需在 $34\le n\le39$ 证明 $V_5(n)=16n-369$。

上界只需一种分割。将最小 20 盘用五柱移到一根允许柱，费用为 111 步。让这根柱保持不动，剩余 $n-20$ 盘用四柱疏散，费用为 $16(n-20)-160$，因为 $14\le n-20\le19$。合计恰为 $16n-369$。

| 整塔 $N$ | 疏散 $n$ | 五柱小塔转移 | 四柱余盘疏散 | 五柱疏散 | 五柱整塔 |
|---:|---:|---:|---:|---:|---:|
| 35 | 34 | 111 | 64 | 175 | 351 |
| 36 | 35 | 111 | 80 | 191 | 383 |
| 37 | 36 | 111 | 96 | 207 | 415 |
| 38 | 37 | 111 | 112 | 223 | 447 |
| 39 | 38 | 111 | 128 | 239 | 479 |
| 40 | 39 | 111 | 144 | 255 | 511 |

#### 2. 公共切分和反例的约束

以下使用[五柱前段下界](research/五柱汉诺塔-至35盘的最优性证明.md) $V_5(i)\ge8i-97$。该界在 $i\le34$ 时已不小于 $16i-369$。若所求下界不成立，选取最少的疏散盘数 $35\le n\le39$，再取该盘数的一条最短疏散路径，长度为 $M$。

每盘至多走十五步，否则删去该盘即可得到更小的反例。最大盘仅动一次。若它首次去允许柱，后续移动均可删去。若首次去 $B$，删掉这一步并对换其后 $A,B$ 的名字可省一步。此刻全部小盘避开这两柱，故拼接合法。

在非空允许柱中按末态底盘最终落定的时刻排序。把最早的一柱称为 $x$，该时刻为 $H$，该底盘为 $D$。到 $H$ 为止已有 $k+1$ 枚盘移动，去掉 $D$ 后的 $k$ 枚称旧盘，尚未移动的 $r=n-1-k$ 枚称新盘。因为首次离开 $A$ 总按从小到大的次序，新盘比 $D$ 和旧盘都大。记 $P$ 为截至 $H$ 的代价，$Q$ 为 $H$ 后旧盘的代价，$L$ 为新盘代价。最后一个已首动盘首次离开 $A$ 以前，较小的 $k$ 盘必须先做一次五柱疏散。新盘无法再用 $x$，故
$$
M=P+Q+L,\qquad P\ge1+V_5(k)\ge8k-96,\qquad L\ge V_4(r).
$$

其余两根允许柱按新盘最后使用的时刻先后记为 $y,z$，较早时刻为 $T$，未使用取 $H$。只看截至 $T$ 的新盘动作，每次累计用齐 $A,B,y,z$ 时完成一次覆盖，完成动作也计作下一段首步。覆盖次数记为 $b$。在每个完成动作之前切开，到 $T$ 得到 $b+1$ 个最多使用三柱的块。其后尾段不再使用 $y$。相邻覆盖段只共享一个新盘动作。

记 $\Delta=L-16r+160$，$G=Q-(4k-21)$。由上面的 $P$ 下界，若
$$
G+\Delta\ge4(k-19), \tag{*}
$$
即有 $M\ge16n-369$。也可直接对 $P+Q+L$ 作联合估计。下面各引理的逐步证明分别保存在链接的稿件中。

#### 3. 逐项排除

1. **$b=0$。** 用[零覆盖引理](research/next/zero-plus.md)第 1–4 节得 $M\ge16n-369$。这里用到了最少盘数反例的十五步上限。新盘终落 $y,z$ 的两批各能拼成三柱转移。对末尾两批各四盘的紧情形，首批中间那堆旧盘的两面各用 $2i-3$ 斜率，而第二批补大盘的一面用 $4j-21$ 斜率。还差的两步由静止盘限制另一堆用柱的估计补足。
2. **$b=1$。** [两次覆盖稿](research/next/two-short.md)第 5 节给 $M\ge12n-213\ge16n-369$。第二个不等式等价于 $4n\le156$。
3. **$b=2$。** [两次覆盖稿](research/next/two-short.md)第 2–4 节给 $G+\Delta\ge k+2$，故 $k\le26$ 满足 (*)。还有 $G+\Delta-4(k-19)\ge172-8n+5k$，故 $k\ge28$ 或 $k=27,n\le38$ 时也足够。只余 $n=39,k=27,r=11$。若相邻切点间外柱直达盘至少三枚或末块只有一步，插入六枚虚拟盘节省至少五步。其余情形中，少一步的等号要求第二切点恰有 19 枚旧盘已永久停于 $x$，另一枚在外的盘还须直接到 $x$。合并这 20 枚倒放至 $H$，其费用至多 59，违反 $V_5(20)\ge63$。
4. **$b\ge3$ 且 $n\le38$。** [加权切点引理](research/next/weighted-cuts.md)第 1–5 节给 $Q\ge8k-97-(k-19)/\alpha_b$，其中 $\alpha_3=1/4,\alpha_4=1/3,\alpha_{i+2}=7\alpha_i/4$。将 [A27 的小盘塔插入法](research/next/new-old-small.md)所得的 $\Delta$ 与所需的 $\lfloor(k-19)/\alpha_b\rfloor$ 逐项比较，只有 $n=38,b=3,r=11,12$ 可能差一步。这两个情形若取等均须在第三切点有至少六枚旧盘直达终点，但新盘末步至少排除其中一对，矛盾。
5. **$b\ge3$ 且 $n=39$。** 同一加权估计只留下六组 $(b,r)$。其中 $(3,10),(3,11),(3,12),(3,13)$ 由[三次覆盖引理](research/next/three-short.md)第 2–4 节的逆向容量及短块插入排除。另两组 $(4,12),(6,13)$ 由[四次、六次覆盖引理](research/next/four-six.md)第 2–4 节排除。该引理对两个分开的短块分别节约虚拟小盘转移，且按旧盘最后一次离开 $x$ 的区段对外盘数计费。

于是最少盘数反例不存在。与第 1 节的构造结合，再用整塔与疏散的恒等式得到所述整塔公式。$\square$

#### 4. 核查边界

四柱输入为 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及疏散恒等式。五柱前段可采用[三柱分段的纸笔稿](research/covers/三柱分段容量的纸笔推导.md)替代有限枚举。[整数与分数复算脚本](research/check/verify_40.py)核对构造、加权表、零覆盖常数及六次覆盖末尾的整数矛盾。它没有验证所有汉诺塔路径。上述排除未使用 A28 的有序落位枚举，亦未使用任何不完整的区段图搜索。

### A30. 两次覆盖分支至 41 盘疏散（2026-12-16）

这是我的推断，不是文献里的原话。[单独稿](research/next/two-41.md)及[参数复算](research/check/verify_two.py)。以下只排除 $b=2$，其余覆盖数须另证。沿用 A29 的记号。

#### 1. 两个切点的四种位置

设 $b=2$。记两个完成覆盖的新盘动作时刻为 $t_1,t_2$。对每枚旧盘，依次记录它在 $(H,t_1]$、$(t_1,t_2]$、$t_2$ 后的移动次数 $p,d,f$。若在 $t_i$ 位于 $x$ 就归入 $X_i$，其余归入 $O_i$。有 $p\ge1$。若在 $O_1\cup O_2$，有 $d\ge1$。这些都由覆盖四柱得到，因为始终停在外柱会阻碍新盘动作。若在 $O_2$，还有 $f\ge1$，因所在柱还要让给新盘或最终清空。

用 $[E]$ 表示命题 $E$ 的示性数。定义
$$
 I=\#\{O_1:p=1\},\qquad
 C=\#\{O_1\cap O_2:d=1\},\qquad
 J=\#\{O_2:f=1\}.
$$
每个切点在 $x$ 上的盘从该时刻倒放至 $H$，均为一次五柱疏散。对第一组用 $V_5(s)\ge4s-21$，第二组用 $V_5(s)\ge8s-97$，得
$$
 \sum_{X_1}(4-p)\le21,\qquad
 \sum_{X_2}(8-p-d)\le97 .
$$
对每枚盘从 $6-p-d-f$ 中扣去上述两项的各一半，余量逐类估计如下。

| 位置 | 余量 | 上界 |
|---|---|---|
| $X_1,X_2$ | $-d/2-f$ | $0$ |
| $X_1,O_2$ | $4-p/2-d-f$ | $[d=1]/2+[f=1]$ |
| $O_1,X_2$ | $2-(p+d)/2-f$ | $([p=1]+[d=1])/2$ |
| $O_1,O_2$ | $6-p-d-f$ | $[p=1]+[d=1]+[f=1]$ |

第二行只用 $p\ge1$ 和 $2-f\le[f=1]$。第三、四行也用 $2-p\le[p=1]$ 和 $2-d\le[d=1]$。切点时仅两根外柱可用，因此 $X_1\to O_2$ 与 $O_1\to X_2$ 两种直达各至多两枚。同一原柱到同一目标柱的两枚盘若各只走一步，先行的小盘会堵住后行的大盘。合计
$$
 \Omega:=8k-Q\le 2k+\frac{21+97}{2}+2+I+C+J
 =2k+61+I+C+J . \tag{1}
$$

**若有从 $O_2$ 一步直达 $x$ 的盘，(1) 不能取等。** 否则第二切点的逆向界取等，$\sum_{X_2}(p+d)=8|X_2|-97$。表中第一、三行取等均要求 $f=0$，故这些盘从此留在 $x$。而一步直达 $x$ 者在第二行取等要求 $p=d=1$，在第四行取等要求 $p,d\le2$。这枚盘合计至多五步。把它和 $X_2$ 一起从终点倒放至 $H$，仍是疏散，费用却小于 $8(|X_2|+1)-97$，矛盾。

#### 2. 首块与中间块的长度

称截至 $t_1$ 之前的新盘动作为首块，从 $t_1$ 含当步到 $t_2$ 不含当步为中间块。两块长度分别记为 $u,v$。每块至少一步。置
$$
 c(1)=4,\qquad c(2)=3,\qquad c(l)=2\quad(l\ge3).
$$
则 $I\le c(u),C\le c(v)$。第二个结论已见[相邻切点直达引理](research/next/three-short.md)第 3 节。这里给出同时适用于两者的证明。

一枚直达盘的目标柱在完成覆盖的动作中空闲，故必在此前的块内用过。其目标柱在块内最后使用的时间必须早于原柱首次使用的时间，未用原柱的首次使用时间视作无穷。因此，块内第一步用到的两柱都不能是原柱。剩余两种原柱、两种目标柱至多提供四对。

若块长至少二，相邻新盘动作不能同对，否则可删掉往返。块内只用三柱，所以第二步新引入第三柱。该柱若是直达盘原柱，目标只能是第一步使用且第二步没有用的那一柱，至多一对。另一原柱至多两对。若块长至少三，第三步必须再用第一步独有的那一柱，否则只能重复第二步。因此只剩另一原柱给出的至多两对。证毕。

#### 3. 虚拟六盘的补偿

记 $\Delta=L-16r+160$。要证 $M\ge16n-369$，只需 $\Omega\le97+\Delta$。由[虚拟盘插入](research/next/two-short.md)第 3–4 节，分别插入一盘和六盘有
$$
 \Delta\ge\max(116-8r,28).
$$
其中六盘用四次至多 17 步的转移，并用 $V_4(r+6)\ge16(r+6)-160$。若 $u,v$ 之一为 1，或 $t_2=T$，则有一个单动作块，两次转移由 34 步降至至多 24 步，故 $\Delta\ge38$。若 $u,v$ 之一为 2，则同一构造给 $\Delta\ge33$。对首块使用构造时，虚拟塔起柱为 $A$，首个新盘动作必用 $A$，符合该构造的前提。这里只使用一次节省。

同样由[两次覆盖稿](research/next/two-short.md)第 2、4 节，$J\le5$，且 $t_2<T$ 时 $J\le4$。在后一情形，若 $J=4$，从 $t_2$ 至 $T$ 的未用柱在尾段也始终未用。插入三枚虚拟盘时，最后一次整塔转移可改为疏散，故 $\Delta\ge29$。若 $J\ge3$ 且 $t_2<T$，至少有一枚盘直达 $x$，因为只有该块未用柱上的盘能直达 $y,z$，各至多一枚。

#### 4. 合并至 $n=41$

先设 $k\le29$。

- 若 $u=1$ 或 $v=1$ 或 $t_2=T$，由 (1) 有 $\Omega\le58+61+4+4+5=132$，而 $97+\Delta\ge135$。
- 若无上述情况且 $u,v$ 中有一个为 2，则 $\Omega\le58+61+3+3+4=129$，而 $97+\Delta\ge130$。
- 余下情形 $I,C\le2$，$J\le4$。若 $J\le2$，则 $\Omega\le125$。若 $J\ge3$，由第 1 节的严格性，$\Omega\le58+61+4+J-1$。$J=3$ 时至多 125，$J=4$ 时至多 126，分别由 $\Delta\ge28,29$ 保证。

若 $k=30$，则 $r=n-31\le10$，故 $97+\Delta\ge133$。$J\le4$ 时 (1) 给出 $\Omega\le133$。$J=5$ 则 $t_2=T$，此时 $\Omega\le134<135\le97+\Delta$。

若 $k\ge31$，则 $r\le40-k$，故 $97+\Delta\ge8k-107\ge2k+74\ge\Omega$。至此得到
$$
 b=2,\qquad n\le41\quad\Longrightarrow\quad M\ge16n-369.
 \qquad\square
$$

### A31. 至少三次覆盖的统一处理（2026-12-16）

这是我的推断，不是文献里的原话。[分支稿](research/next/trajectories.md)用公共最小塔高、逐盘移动上限和有理数权重处理任意多次覆盖。另有[动态规划复核](research/check/verify_trajectories_dp.py)，它逐段累计证书左侧减右侧的最小值，按当前是否在 $x$、已用步数、是否仍可能从首切点静止、是否已触发静止要求合并前缀。未来可行的转移和费用仅由这些量决定，故保留每组最小值不影响复核。两种程序都只验证有限不等式，组合引理仍以文字证明为准。

#### 1. 结论与归约

记 $V_p(n)$ 为 $p$ 柱上从 $A$ 的 $n$ 盘整塔移至 $A,B$ 都空的最少步数。考察五柱上一次最短疏散。最早永久放好一根允许柱底盘的动作为 $D:e\to x$，时刻为 $H$。截至 $H$ 已动过的盘除 $D$ 外有 $k$ 枚，称为旧盘，余下 $r=n-1-k$ 枚称为新盘。记截至 $H$ 的步数为 $P$，以后旧盘、新盘的步数为 $Q,L$。如[低覆盖稿](research/next/new-old-small.md)第 1 节，$P\ge1+V_5(k)$。新盘大于旧盘及 $D$，在外柱 $A,B,y,z$ 上移动，投影为四柱疏散。

新盘在 $y,z$ 中较早的末用时刻为 $T$，相应柱为 $y$，未用时取 $H$。从首个新盘动作扫描至 $T$（含），每次累计用齐四根外柱就完成一次覆盖，该动作兼作下一段的首步。覆盖数记为 $b$，完成时刻为 $t_1,\ldots,t_b$，观察状态均取相应新盘动作刚完成时。

**命题。** 若 $b\ge3$，则
$$
 Q+\Delta\ge8\min(k,34)-97,\qquad \Delta=L-16r+160. \tag{1}
$$
其中 $k\le34$ 时直接得到 $P+Q+L\ge16n-369$。在证明 $V_5(n)\ge16n-369$ 的最小反例中，若 $k>34$，则 $P\ge1+V_5(k)\ge16k-368$，而 (1) 给 $Q+\Delta\ge175$，合计仍有 $P+Q+L\ge16n-369$。故最小反例只能出现在 $b=0,1,2$。

任取 $\min(k,34)$ 枚旧盘。只留下其中 $H$ 后步数 $q\le7$ 的盘，称其集合为 $J$。其余所取盘每枚已贡献至少八步。故只需证明
$$
 \Omega:=\sum_{d\in J}(8-q_d)\le97+\Delta. \tag{2}
$$
$J$ 可能为空。计数按各盘投影进行，不要求删盘后的路径最短。

#### 2. 选择观察时刻与最小塔高

按下表取 $s$，观察前 $s$ 个覆盖切点，**再观察整条路径的终点**。令 $t_0=H$，$t_{s+1}$ 为终点，允许其与 $t_s$ 重合。

| $b$ | 3 | 4 | 5 | 6 | 7 | 8 至 11 | 至少 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $s$ | 3 | 4 | 5 | 6 | 7 | 8 | 12 |

对某枚盘用 $z_i\in\{0,1\}$ 表示它在 $t_i$ 是否位于 $x$，$m_i$ 为 $(t_{i-1},t_i]$ 内该盘步数，$p_i=m_1+\cdots+m_i$。在 $H$ 时 $x$ 只有 $D$，故 $z_0=0$。下列规则适用于所有 $1\le i\le s+1$。

- 若 $m_i=0$，则 $z_{i-1}=z_i=1$。对覆盖段，停在外柱会妨碍新盘用齐四柱，共用边界动作只移动新盘。对末段，$A,B$ 最终都空，而 $y,z$ 至少在 $t_s$ 或其后仍会被新盘使用。旧盘在 $t_s$ 本身也避开该步的两端。
- 若 $z_{i-1}=z_i=1$，则 $m_i\ne1$。只走一步无法回到原柱。
- 各 $m_i$ 为非负整数，总和 $p_{s+1}=q\le7$。

**最小塔高引理。** 存在公共的 $j\in\{1,\ldots,s\}$，使每枚 $J$ 中的盘满足
$$
 z_j=1,\quad m_{j+1}=0
 \quad\Longrightarrow\quad
 z_1=1,\quad m_2=\cdots=m_{s+1}=0. \tag{3}
$$

只看 $J$ 在 $x$ 的堆叠。在 $t_1$ 至终点间，选取该堆高度最小的一个状态，记高度为 $h$。该状态属于某个闭区间 $[t_j,t_{j+1}]$。从 $t_1$ 到终点的任一时刻，这堆的底部 $h$ 枚盘始终不变，否则在某步后高度会降至 $h$ 以下。凡在整个所选区间静止于 $x$ 的盘，在最小状态时都在这 $h$ 枚中，故 (3) 成立。$h=0$ 时同样成立。这一选择把所有轨迹分成至多 $s$ 种公共条件，允许各类互相重叠。

#### 3. 每个切点的逆向估计与直达数

若 $z_i=1$，相应旧盘小于 $D$，因为它在 $H$ 以后才能去 $x$。在 $H$ 时，该盘还必须避开 $D$ 移动的来柱 $e$。故任取这些盘的子集，从 $t_i$ 倒放至 $H$，得到从 $x$ 整塔出发清空 $x,e$ 的五柱疏散。取 $p_i<8$ 或 $p_i<4$ 的子集，分别有
$$
 \sum_{d\in J} z_i(8-p_i)_+\le97,\qquad
 \sum_{d\in J} z_i(4-p_i)_+\le21
 \quad(1\le i\le s+1). \tag{4}
$$
这里 $a_+=\max(a,0)$，各盘的下标 $d$ 在求和项中省略。

若 $m_i=1$，称为直达。相同起柱、相同终柱的直达至多一枚，因为小盘先走会挡住大盘。用 $U_i,W_i,I_i$ 依次记 $J$ 中从 $x$ 去外柱、从外柱去 $x$、从外柱去外柱的直达数。每个覆盖切点可用外柱只有两根，终点的可用外柱为 $y,z$，故
$$
 U_i,W_i\le2\ (2\le i\le s+1),\qquad
 I_i\le4\ (2\le i\le s),\qquad I_{s+1}\le3. \tag{5}
$$

末项证明如下。若 $t_s$ 时的可用外柱有一根是 $y,z$ 之一，一步不能回到自身。若两根恰为 $A,B$，则最后一个新盘动作必从 $A,B$ 之一去 $y,z$ 之一，因在 $y,z$ 之间移动可以直接删除，且旧盘均更小。该步晚于 $t_s$，排除相同起终柱的旧盘直达，因为旧盘须先让出起柱，又不能提前挡住落柱。这个证明也适用于 $s<b$。

对 $1\le i\le s$，第 $i$ 块取从 $t_{i-1}$ 含当步至 $t_i$ 不含当步的新盘动作，首块从首个新盘动作开始。每块只用至多三柱。若某旧盘从外柱 $a$ 直达外柱 $c$，则它必须等到 $c$ 在本块末次使用以后，又要早于 $a$ 的首次使用。因为 $c$ 在 $t_i$ 空闲，本块必用过 $c$。因此块的第一步用过的两柱均不可作 $a$，对首块也有 $I_1\le4$。

更细地，块长为 $l$ 时
$$
 I_i\le 2+(3-l)_+. \tag{6}
$$
相邻新盘动作不可用同一无序柱对，否则删去这两步仍合法，与最短性矛盾。故若有第二步，必引入第三柱。若第三柱作 $a$，则 $c$ 只可能是第一步用过而第二步不用的柱。若有第三步，该步又必使用这个 $c$，因为否则会重复第二步的柱对。此时第三柱也不可作 $a$。另一可选起柱至多给两对，得 (6)。这也是[两次覆盖稿](research/next/two-41.md)第 2 节的计数。

#### 4. 四柱插入与三次覆盖的额外约束

将新盘动作分成以上全部 $b$ 个块、从 $t_b$ 至 $T$ 的块以及 $T$ 后的尾段。给四柱新盘路径添加 $a$ 枚最小盘，每块前把小盘整塔移到该块不使用的柱，尾段停在 $y$。按[切点加权估计](research/next/weighted-cuts.md)第 4 节，
$$
 \Delta\ge16a-(b+2)\Phi_4(a).
$$
取 $a=0,1,3$，有 $\Phi_4(a)=0,1,5$。于是
$$
 \Delta\ge\max(0,14-b,38-5b). \tag{7}
$$

当 $b=3$，记 $E=\Delta-23\ge0$。其他情形记 $E=0$。在 $b=3$ 时还有
$$
 I_1+I_3\le4+E,\qquad I_2\le2+E. \tag{8}
$$

事实上，插入三盘时，若第 $i$ 块只有一步或两步，则该块及下一块之前的两次整塔转移合计可从十步减至八步或九步。具体构造见[相邻切点直达稿](research/next/three-short.md)第 3 节。该构造只要求虚拟塔来柱为该块第一步的端点。首块来柱为 $A$，其余块来柱是上块未用柱，必为本块首步端点。由 (6)，第 $i$ 块可省至少 $(I_i-2)_+$ 步。第 1、3 块使用的两对转移不交叠，节省可相加。第 2 块单取即可。代入 $V_4(r+3)\ge16(r+3)-160$ 得 (8)。

#### 5. 有理权重与逐盘验证

固定 $s,j$。对每条符合第 2 节规则及 (3) 的单盘轨迹 $\tau$，用 $a(\tau)$ 依次记录它对下列各个左端的贡献，括号中为右端 $R$。同一行内按下标升序排列。除末两项在 $b=3$ 时要另加 $E$ 外，右端均为常数。

| 行 | 项 | 常数上限 |
|---|---|---:|
| $1,\ldots,s+1$ | (4) 第一组 | 各 97 |
| $s+2,\ldots,2s+2$ | (4) 第二组 | 各 21 |
| $2s+3$ | $|J|$ | 34 |
| 接下来 $s$ 项 | $U_2,\ldots,U_{s+1}$ | 各 2 |
| 接下来 $s$ 项 | $W_2,\ldots,W_{s+1}$ | 各 2 |
| 接下来 $s+1$ 项 | $I_1,\ldots,I_s,I_{s+1}$ | 前 $s$ 项各 4，末项 3 |
| 仅 $s=3$ 另加两项 | $I_1+I_3,\ I_2$ | 4，2 |

[权重文件](research/next/trajectory_weights.txt)每行依次为 $s,j$、正分母 $D_0$ 和非负整数向量 $w$。由下述有限验证，
$$
 w\cdot a(\tau)\ge D_0(8-q)\qquad\text{对每条允许轨迹成立}. \tag{9}
$$
若 $s=3$，$w$ 的末两项之和不超过 $D_0$。因此对实际路径取第 2 节的公共 $j$，将 (9) 对盘相加，再代入上表的右端，得到
$$
 \Omega-97-E\le\frac{w\cdot R}{D_0}-97. \tag{10}
$$

验证方法是逐段枚举 $z_i=0,1$ 与 $m_i=0,\ldots,7-p_{i-1}$，从 $z_0=p_0=0$ 开始，删去违反第 2 节头两条的选择。对每条完整轨迹，逐个 $j$ 检查 (3)，符合者即以整数内积验证 (9)。还检查分母、非负性、行数、末两项之和及 (10) 右端的严格上界。运行 `python -B research/next/check_trajectories.py`，只用 Python 标准库。寻找权重时用过 NumPy 的浮点运算，验算只需所附整数和有理数，无需求解线性规划。

| $s$ | 加 (3) 前轨迹数 | 已核对 $(\tau,j)$ 数 | (10) 右端在 $j$ 上的最大值 | $\Omega-97-E$ 的整数上界 |
|---:|---:|---:|---:|---:|
| 3 | 745 | 1776 | $3156/133$ | 23 |
| 4 | 1402 | 3958 | $632/35$ | 18 |
| 5 | 2233 | 6905 | $23153/1855$ | 12 |
| 6 | 3232 | 10518 | $40242/4865$ | 8 |
| 7 | 4417 | 14872 | $163/31$ | 5 |
| 8 | 5799 | 20028 | $629/180$ | 3 |
| 12 | 13447 | 49332 | $261/331$ | 0 |

$b=3$ 时，首行给 $\Omega-97\le23+E=\Delta$。$b=4,5,6,7$ 时，(7) 依次给 $\Delta\ge18,13,8,7$。$8\le b\le11$ 时 $\Delta\ge3$，$b\ge12$ 时 $\Delta\ge0$。均得 (2)，故 (1) 成立。$\square$

### A32. 五柱整塔 41 盘（2026-12-16）

这是我的推断，不是文献里的原话。见[合并稿](research/next/五柱41盘-合并证明.md)，其中低覆盖和高覆盖分支的独立证明均附链接。

#### 1. 要证的数值

沿用前稿的 $n=N-1$ 和 $V_5(n)$。要证明 $d_5(41)=543$，只需证明 $V_5(40)=271$。把最小 20 盘移到一根允许柱，花 111 步，余下 20 盘作四柱疏散，花 $V_4(20)=160$ 步。这给出 271 步的上界。

反设有更短路径，取最短的一条。依前稿第 2 节，每盘至多走十五步，全体最大盘只走一步。最早定底的一柱记为 $x$，定底时刻为 $H$。除定底盘外，有 $k$ 枚旧盘及 $r=39-k$ 枚新盘。沿用 $P\ge8k-96$、$M=P+Q+L$ 及覆盖数 $b$ 的定义。

#### 2. 四类路径

**零次覆盖。** [零覆盖的改进](research/next/zero-40.md)第 1–4 节给 $M\ge271$。其关键是在第一批新盘中最大盘首动时，将旧盘按三根可用柱分组。中间柱的前后直达数给 $3$ 或 $4$ 步改进。其余两组若在未计方向费用不足四步，则至少一组的静止小盘限制另一组的可用柱，改用四柱下界补足四步。

**一次覆盖。** 设 $t_1$ 是完成覆盖的时刻。记在 $t_1$ 两根空闲外柱上的旧盘中，$H$ 至 $t_1$ 只走一步的有 $I$ 枚，$t_1$ 后只走一步的有 $J$ 枚。两段每枚外盘各至少走一步。在 $x$ 上的盘倒放至 $H$，按 $4s-21$ 计费，故
$$
 Q\ge4k-21-I-J .
$$
由[首块长度引理](research/next/two-41.md)第 2 节和[末段直达分析](research/next/two-short.md)第 4 节，$I\le4,\ J\le5$。首块长度为 $u$ 时，$I\le 2+(3-u)_+$。令
$$
 A=(I-2)_+,\qquad B=(J-3)_+.
$$

先插入三枚或六枚最小盘，在三个块前各作一次整塔转移，得到 $L\ge8r-39$ 或 $16r-115$。这里分别用 $V_4(r+3)\ge8(r+3)-48$ 及 $V_4(r+6)\ge16(r+6)-160$。

若 $u=1$ 或 $t_1=T$，单动作块使插入费用分别节省至少 2、10 步。于是
$$
 L-12r\ge\max(-4r-37,4r-105)\ge-69 .
$$
最后一步用 $r\le8$ 或 $r\ge9$。因 $A+B\le4$，这至少为 $-75+A+B$。

否则 $u\ge2,t_1<T$，有 $A,B\le1$。若 $A=1$ 则首块仅两步，前两次转移分别可省至少 1、5 步。若 $B=1$ 则 $J=4$，按末段直达分析，第二块未用柱在尾段也始终未用且不是允许柱。虚拟盘原可一直停在那里，最后只需将塔疏散到 $y,z$，以 $V_4(3)=4,V_4(6)=12$ 替代 $5,17$，分别省 1、5 步。前一修改仍将盘聚到指定柱，故两处可相加。因此
$$
 L-12r\ge \max(-4r-39,4r-115)+A+B\ge-75+A+B .
$$
这里用 $r\le9$ 或 $r\ge10$。两种情形都有 $I+J\le5+A+B$，所以
$$
 M\ge 8k-96+4k-26+12r-75=12n-209=271 .
$$

**两次覆盖。** [两次覆盖的对半加权](research/next/two-41.md)第 1–4 节给 $M\ge16n-369=271$。该论证同时适用于 $n=41$ 的这一分支。

**至少三次覆盖。** [三次及更多覆盖的纸笔稿](research/next/forty-many.md)逐项给出 $M\ge271$，其中 $b\ge12$ 的部分引用[有序落位稿](research/next/ordered.md)的小枚举。还可以独立使用[统一轨迹估计](research/next/trajectories.md)式 (1)。当 $k\le34$ 时，它与 $P\ge8k-96$ 直接给出所需界。当 $k>34$ 时，对较小盘数用归纳界 $P\ge16k-368$，并用 $Q+L-16r+160\ge175$ 即得。后者有[整数证书](research/next/trajectory_weights.txt)、[逐盘枚举](research/next/check_trajectories.py)及[动态规划交叉复核](research/check/verify_trajectories_dp.py)。

四种情形均矛盾，故 $V_5(40)=271$。用整塔恒等式得 $d_5(41)=2\cdot271+1=543$。$\square$

### A33. 方向冲突与两次覆盖至 42 盘疏散（2026-12-16）

这是我的推断，不是文献里的原话。见[证明稿](research/next/two-42.md)。本节结合 A30、A31，仍只证明一个分支。

#### 1. 方向冲突

设 $t_0=H$，$t_1,t_2$ 为两次覆盖完成时刻，$t_3$ 为终点。首块长 $u$，从 $t_1$ 起到 $t_2$ 以前的中间块长 $v$。沿用轨迹稿的 $U_i,W_i,I_i$，依次表示第 $i$ 段中从 $x$ 直达外柱、从外柱直达 $x$、从外柱直达外柱的盘数。直达表示整段只走一步。记 $\Omega=8k-Q,\ \Delta=L-16r+160$。只需 $\Omega\le97+\Delta$。

若 $v\ge3$，则 $U_2>0$ 蕴含 $W_2\le1$。若 $t_2<T$，则 $U_3>0$ 蕴含 $W_3\le1$。这两条对任意所取旧盘子集均成立。

事实上，在同一段中，从 $x$ 直达外柱的盘都必须先于从外柱直达 $x$ 的盘移动，否则后者会压住前者。对中间块，$t_1$ 时两根可用外柱中，一根在新盘第二步即被使用。若它要发出直达 $x$ 的盘，就必须早于第二步。而 $t_2$ 时的两根可用外柱都在中间块用过，且各自的末次使用不早于第二步。否则某柱只在第一步使用，第二、三步便只能重复同一柱对。故从 $x$ 直达外柱只能在第二步之后。若 $U_2>0$，只有中间块未用柱还能向 $x$ 发出一枚直达盘。这给出第一条。末段若 $t_2<T$，同样有一根外柱在第二步必须腾空，而从 $x$ 直达 $y,z$ 都要等到 $T$ 或更晚的末用动作之后。这证明第二条。

若 $t_2<T$，还有 $I_3\le2$，因为直达 $y,z$ 的原柱只能是 $t_2$ 至 $T$ 这一块的未用柱。若 $I_3=2$，这根柱不属于 $y,z$，且要等到新盘末步才可向 $z$ 发出直达盘。故此柱在整个尾段都未被新盘使用。若 $t_2=T$，则仍有 $I_3\le3$，见[轨迹稿](research/next/trajectories.md)第 3 节。

#### 2. 两个长块

设 $u,v\ge3,\ t_2<T$。则
$$
 \Omega\le125+2(k-30)+(I_3-1). \tag{1}
$$

只取 $H$ 后动至多七步的旧盘，其余各自对 $\Omega$ 贡献非正。对这些盘在三个时刻的状态和移动量，用[轨迹稿](research/next/trajectories.md)第 2–3 节的定义，取 $s=2$。特别地，存在公共的 $j\in\{1,2\}$，使在 $[t_j,t_{j+1}]$ 始终留在 $x$ 的盘从 $t_1$ 至终点都未动。令 $h=[U_3>0]$，此处直达数只计保留的盘。

按以下顺序形成每枚盘的 14 个分量。先取三项 $z_i(8-p_i)$，再取三项 $z_i(4-p_i)_+$，其中 $z_i$ 指示该盘在 $t_i$ 位于 $x$，$p_i$ 为 $H$ 至 $t_i$ 的累计步数。第七项恒为一，其后依次为 $U_2,U_3,W_2,W_3,I_1,I_2,I_3$ 的单盘贡献。取下表中对应的权重。表中只写前十一项，末三项都取分母 $D$。

| $j$ | $h$ | $D$ | 前十一项整数权重 | 标准上界 |
|---:|---:|---:|---|---:|
|1|0|6|0,1,2,3,0,0,12,3,4,3,0|$251/2$|
|1|1|10|0,3,2,5,0,0,20,5,0,5,4|$1259/10$|
|2|0|14|1,2,4,7,0,0,28,0,14,4,2|$874/7$|
|2|1|70|5,28,2,35,0,0,140,0,0,0,64|$4372/35$|

每行对该 $j$ 的 268 种单盘轨迹逐一验证，所得内积至少为 $D(8-p_3)$。详见[整数核验程序](research/next/check_two_more.py)，枚举规则为各段步数非负、总和不超过七，零步两端必同在 $x$，一步不许两端均在 $x$，并加上第 2 节首段所述公共条件。逐盘相加后，用逆投影上限 97 和 21、所取盘数至多 $k$、$U_2,W_2\le2$、$U_2+W_2\le3$、$U_3\le2h$、$W_3\le2-h$、$I_1,I_2\le2$。标准上界是在第七、十四项的容量暂取 30 和 1 时，把相应容量与权重相乘求和并除以 $D$，其中第八、十项先各按二枚计，再减去两权重中较小的一项以落实和至多三。由于标准上界均严格小于 126，第七、十四项的实际系数为 2 和 1，按整数取整即得 (1)。第十四项可用全体旧盘的 $I_3$ 作上界。

#### 3. 参数合并

由[对半加权](research/next/two-41.md)第 1–3 节，
$$
 \Omega\le2k+61+I_1+I_2+2+I_3,\qquad
 \Delta\ge\max(28,116-8r).
$$
有 $I_1\le2+(3-u)_+$，$I_2\le2+(3-v)_+$。插入六枚小盘时，若首块、中间块或 $t_2$ 至 $T$ 块长为一，$\Delta$ 的基线 28 可加 10。若首块与 $t_2$ 至 $T$ 块均为一步，这两处使用第 1、2 次和第 3、4 次转移，可以分别节省 10。若首块或中间块为两步，则可加 5。若 $I_3=2$ 且 $t_2<T$，由第 1 节末尾，最后一次转移可以改用疏散，省 $17-V_4(6)=5$ 步，与首块或中间块的一处节省独立。

- $k\ge32$ 时，$r\le41-k$，故 $97+\Delta\ge8k-115\ge2k+74$。
- $k=31$ 时，$97+\Delta\ge133$。若没有单动作块，$\Omega\le62+61+3+3+2+2=133$。若有，$97+\Delta\ge135$，只有 $I_1=I_2=4,I_3=3$ 才可能不足，此时首块和最后一块同时只有一步，额外的 10 步足够。
- $k\le30$ 时，若有单动作块，$\Omega\le134<135$。若没有且 $\min(u,v)=2$，有 $\Omega\le129+I_3$。当 $I_3\le1$ 用 $\Delta\ge33$，当 $I_3=2$ 用 $\Delta\ge38$。最后 $u,v\ge3,\ t_2<T$ 时，由 (1) 有 $\Omega\le124+I_3$，$I_3=2$ 的额外节省仍足够。

故 $n\le42,\ b=2$ 时有 $P+Q+L\ge16n-369$。$\square$

### A34. 连续短块的六盘插入（2026-12-16）

详见[短块计算稿](research/next/virtual-six.md)和[完整验证器](research/next/check_virtual_six.py)。这是我的推断，不是文献里的原话。

#### 1. 何时可以扣减转移费用

沿用[轨迹稿](research/next/trajectories.md)第 4 节的分块。新盘动作在四根柱上进行，柱对指动作的两个端点，不计方向。最短疏散中相邻新盘动作柱对不同。将动作切成 $b+1$ 个非尾块和一个尾段。每个非尾块内部使用至多三柱，块后若仍有非尾块，则下一块首步与本块合用四柱。

在新盘之上插入六枚更小的虚拟盘。通常在每块及尾段开始前各作一次六盘整塔转移，移到该块不用的柱，尾段移到 $y$。每次至多 $\Phi_4(6)=17$ 步。连续 $m$ 个非尾块连同紧接的下一块（或尾段）之前的转移，共分配了 $17(m+1)$ 步。它们的起点是第一块开始前的虚拟盘整塔所在柱，必是本组第一步的一端。若从首块开始则为 $A$，否则上一块的未用柱必在本组第一步出现。终点是紧接的下一块所需的停柱。

称把这 $m+1$ 次转移总预算降低的步数为节省量 $S$。分开采用多个节省量时，只有在分配的转移编号互不相交、端点相接时才相加。修改后的路径从 $A$ 整塔出发，完成 $r+6$ 盘疏散，故
$$
 L+17(b+2)-S\ge V_4(r+6)\ge16(r+6)-160.
$$
特别地 $b=2$ 时 $\Delta=L-16r+160\ge28+S$。

#### 2. 可统一保证的节省量

**单个非尾块**的长度为 $1,2,3,4,5,6$ 时，依次至少节省 $10,7,4,3,2,1$ 步。更长的块取零。

**两个相邻非尾块**按前块长度查行、后块长度查列，有下表。

| 前块 / 后块 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|
| 1 | 18 | 15 | 14 | 13 |
| 2 | 15 | 12 | 9 | 8 |
| 3 | 14 | 9 | 7 | 6 |
| 4 | 13 | 8 | 6 | 5 |

**三个相邻非尾块**若长度均为 1 或 2，其中有 $a$ 个长度为 2，则至少节省 $28-3a$ 步。

以上断言允许终点为任意一柱。例如两块各为两步时，51 步中可以节省至少 12 步，且聚拢后仍能执行预定的下一块。

#### 3. 有限证明

把六枚虚拟盘从小到大的柱位记成 $c\in\{0,1,2,3\}^6$。每个向量唯一确定合法配置，因为同一柱必按大小堆叠。若盘比它所在柱及目标柱上其余盘都小，就允许它作一次移动。核查程序的 $\texttt{neighbours}$ 从小到大扫描，保留尚无更小盘的柱，逐一产生上述所有相邻配置。边可逆。用广度优先搜索算出所需配置间的距离 $\rho$。只需从至多用两柱的配置作为源点，共 $4+6(2^6-2)=376$ 个，图本身有 $4^6=4096$ 个顶点。

将一组块的新盘柱对按顺序写作 $e_1,\ldots,e_l$。记 $C(e)$ 为避开 $e$ 两端的六盘配置集，每个集合大小为 $2^6=64$。新盘在其各自动作时只要求六枚更小盘避开这一柱对。在动作间隙，小盘可以自由作四柱移动，因为新盘都在它们下面。起柱通过重命名可取为 0，第一对可取为 $\{0,1\}$。令 $a^6$ 表示整塔在柱 $a$，逐步定义
$$
 f_1(c)=\rho(0^6,c),\qquad
 f_i(c)=\min_{c'\in C(e_{i-1})}\big(f_{i-1}(c')+\rho(c',c)\big),\quad c\in C(e_i).
$$
按步数归纳，$f_i(c)$ 恰是前 $i$ 个动作中满足避让要求且最后位于 $c$ 的最小费用。相邻事件间任何小盘路径至少花相应图距离，反之逐段取最短路即可拼合。故对任意停柱均够用的费用为
$$
 D(e_1,\ldots,e_l)=\max_{a\in\{0,1,2,3\}}\ \min_{c\in C(e_l)}(f_l(c)+\rho(c,a^6)).
$$

程序从 $\{0,1\}$ 起，逐次追加不同于前一对的任一柱对。若与当块合用四柱，追加的这一对即为下一块的首步，往后从这一对重新累计。只在块数或长度已经不能成为第 2 节表格内的任何项时剪去前缀。因此检查包括全部可出现的柱对序列。即使某序列不能由真实新盘执行，多检查它也不会夸大统一下界。

运行 $\texttt{python -B research/next/check_virtual_six.py}$。共核对 3435 个规范化柱对序列和 13740 种终柱选择。程序对每种长度模式取 $17(m+1)-D$ 的最小值，并与第 2 节的全部 30 项逐一比较，结果一致。计算只涉及有限图和整数。$\square$

### A35. 五柱整塔 42、43 盘与低覆盖的统一界（2026-12-16）

[完整合并稿](research/next/五柱42及43盘-合并证明.md)。这是我的推断，不是文献里的原话。本节依赖 A31、A33 和两份低覆盖证明，其中[零覆盖疏散 41 盘的过渡稿](research/next/zero-41.md)给出中间柱的两步盘计数及两组小盘合塔的详细证明。

#### 1. 结论与上界

五柱 42、43 盘的候选最短距离分别为 575、607 步。记 $N$ 为整塔盘数，$n=N-1$ 为疏散盘数。取最小 $n-20$ 盘，以五柱先转移至允许柱，再将余下 20 盘用四柱疏散。前一步分别为 $\Phi_5(21)=127,\ \Phi_5(22)=143$，后一步为 $V_4(20)=160$。所以疏散上界依次为 287、303。

#### 2. 下界

取 $V_5(n)<16n-369$ 的最少盘数反例，限于 $n\le42$。由[五柱前段下界](research/五柱汉诺塔-至35盘的最优性证明.md)可知 $n\ge35$。取一条这样的最短疏散路径。由[至 40 盘合并稿](research/next/五柱至40盘-合并证明.md)第 2 节，每枚盘至多动十五步，最大盘只动一步。沿用该稿的分解 $n=1+k+r,\ M=P+Q+L$。由前段下界及最小性，
$$
 P\ge 1+V_5(k)\ge\max(8k-96,16k-368).
$$
按新盘截至 $T$ 的四柱覆盖数 $b$ 划分。

1. 若 $b=0$，由[零覆盖统一证明](research/next/zero-all.md)式 (1) 达到目标。该稿取两组旧盘中最小的静止盘，将比它小的盘临时合成一塔，并在另一方向使用四柱下界。首批新盘为四枚时，在其中三枚小盘转移的第四个柱对处重新截取投影，得到式 (6)。证明中 $a$ 枚回源盘的一步已包含在加强的 $P$ 下界中，只计一次。
2. 若 $b=1$，由[一次覆盖统一证明](research/next/one-40.md)第 3、4 节有 $r\le8$，且 $r=8$ 时 $L\ge30$。该稿第 5、6 节在不同位置切开旧盘路径，得 $Q-4k+21+L-16r+160\ge\min(4k-76,196-4k)$，正够达到目标。
3. 若 $b=2$，由[两次覆盖的方向冲突](research/next/two-42.md)第 1–3 节有 $8k-Q\le97+L-16r+160$，加上 $P\ge8k-96$ 即够。这里用到 $n\le42$。
4. 若 $b\ge3$，由[逐盘轨迹估计](research/next/trajectories.md)式 (1) 有 $Q+L-16r+160\ge8\min(k,34)-97$。$k\le34$ 时与 $P\ge8k-96$ 合并，$k>34$ 时与 $P\ge16k-368$ 合并，均达到目标。

最少盘数反例不存在。由 $d_5(n+1)=2V_5(n)+1$ 和第 1 节的构造，得
$$
 d_5(42)=2\cdot287+1=575,\qquad d_5(43)=2\cdot303+1=607 .
 \qquad\square
$$

#### 3. 核验与范围

可分别核对[低覆盖算术](research/check/verify_low_covers.py)、[两次覆盖四组权重](research/next/check_two_more.py)和[更多覆盖的逐盘证书](research/next/check_trajectories.py)。前两类和至少三次覆盖的排除均对斜率 16 下界的最少盘数反例成立，未另设 $n$ 的上限。本稿的限制来自两次覆盖。程序验证有限步骤，组合引理仍需单独复核。

### A36. 五柱整塔至 56 盘的斜率 16 下界（2026-12-16）

这是我的推断，不是文献里的原话。见[总稿](research/五柱汉诺塔-至56盘的最优性证明.md)。相对 A35，本次去掉两次覆盖分支的盘数限制。总稿中引用的各分支与证书同属证明正文。以下列出合并证明及复现方式。

#### 1. 主结论与证明结构

五柱均可双向任意移动。一次移动只搬一柱顶上的一枚盘，落在空柱或比它大的盘上。记 $d_5(N)$ 为从整塔到另一根指定柱上整塔的最短距离。记 $V_5(n)$ 为从 $A$ 上 $n$ 盘整塔出发，最后让 $A,B$ 同时为空的最短距离。其余三柱上允许任意合法配置。

**命题。** 对所有 $n\ge0$，
$$
 V_5(n)\ge16n-369 .
$$
在 $34\le n\le55$ 内取等。因而
$$
 d_5(N)=32N-769=\Phi_5(N)\qquad(35\le N\le56).
$$
这里 $\Phi_p$ 是 Frame–Stewart 递推给出的整塔构造费用。前段稿与本稿合起来给出五柱至 56 盘的候选证明。超过此区间，单独使用上述线性下界不足以确定最短距离。

| 整塔 $N$ | 35 | 36 | 40 | 41 | 42 | 43 | 50 | 55 | 56 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 疏散 $V_5(N-1)$ | 175 | 191 | 255 | 271 | 287 | 303 | 415 | 495 | 511 |
| 整塔 $d_5(N)$ | 351 | 383 | 511 | 543 | 575 | 607 | 831 | 991 | 1023 |

证明的关键是把新盘需要用齐四根柱的次数记为 $b$。次数少时，每盘十五步的上限使三柱段很难转移大塔。次数多时，旧盘必须频繁避让，或者留在一根已固定底盘的柱上。后者可以倒放成一次疏散。我们用同一个费用不等式连接这些限制。

#### 2. 输入与上界

**整塔与疏散。** 对任意 $p$，有 $d_p(n+1)=2V_p(n)+1$。在任一整塔路径中，最大盘首动之前，小盘已清空起柱和首动目标柱。从整塔终态倒看最大盘末动，也得到一次疏散。两段不交且中间至少一步。反之，先疏散小盘、让最大盘直达目标，再对换起柱和目标柱的名称并倒放疏散路径。接合时两柱都没有小盘，故可行。

**已用的下界。** 由 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)和疏散恒等式，四柱有
$$
 V_4(t)\ge\max(4t-12,\,8t-48,\,16t-160).
$$
最后一项在 $14\le t\le20$ 取等。五柱使用[前段证明](research/五柱汉诺塔-至35盘的最优性证明.md)及[三柱分段容量的纸笔推导](research/covers/三柱分段容量的纸笔推导.md)，得
$$
 V_5(t)\ge\max(2t-3,\,4t-21,\,8t-97).
$$
另外，任一五柱疏散中移动至多三次的盘合计至多九枚。由[公开的三步容量定理](https://github.com/lefttosolve2/open-math-agents/blob/19288afdf9bc42d01f4541c143004640aef9d855/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2530-L2565)，只保留这些盘并在原塔下补一枚最大盘，最后让它从起柱直达另一空柱，即得总数加一至多十。原始代码只用于它已覆盖的结论。

**构造。** 令 $34\le n\le55$，取 $a_0=\max(20,n-20)$。于是 $20\le a_0\le35$，$14\le n-a_0\le20$。先把最小 $a_0$ 盘转移到一根允许柱，费用 $\Phi_5(a_0)=16a_0-209$。不再使用这根柱，余盘在四柱上疏散。合计
$$
 V_5(n)\le16a_0-209+16(n-a_0)-160=16n-369.
$$
这些分段费用也可由[复算程序](research/check/verify_56.py)直接用标准递推逐项算出。

#### 3. 假设有最小反例

假设 $V_5(n)<16n-369$。取最小的这种 $n$，再取一条最短疏散路径，长 $M$。因 $8n-97\ge16n-369$ 对 $n\le34$ 成立，有 $n\ge35$。若某盘移动至少十六步，删去该盘及其动作，剩余动作仍合法且给出更小的反例。故每枚盘至多动十五步。

全体最大盘只动一次。若它首动去允许柱，之后它的动作均可删除。若首动去 $B$，删去这步并将其后 $A,B$ 对换。此时小盘都避开这两柱，最大盘从原来的 $A$ 接续改名后的动作，终态仍清空两柱，与最短性矛盾。

取最早在某根允许柱上永久落定的末态底盘，记为 $D$，该步从 $e$ 到 $x$，时刻为 $H$。截至 $H$ 已启动的盘除 $D$ 外有 $k$ 枚，称旧盘。尚未启动的 $r=n-1-k$ 枚称新盘。首动顺序从小到大，故所有新盘都比 $D$ 和旧盘大。它们在 $H$ 之后只能用四根外柱 $A,B,y,z$。

令 $P$ 为截至 $H$ 的费用，$Q,L$ 分别为 $H$ 后的旧盘和新盘费用。令 $a$ 为 $H$ 后一瞬仍在 $A$ 的旧盘数。在第 $k+1$ 枚盘启动时，前 $k$ 枚已作了一次疏散，此刻没有已启动的盘在 $A$ 上。故上述 $a$ 枚盘各须另付一次回到 $A$ 的费用。由前段下界和最小性，
$$
 M=P+Q+L,\qquad P\ge1+V_5(k)+a\ge\max(8k-96,16k-368)+a .
$$
令 $\Delta=L-16r+160\ge0$。整理可知只需
$$
 Q+a+\Delta\ge8\min(k,34)-97 . \tag{1}
$$
特别地，$k\ge34$ 时右侧恒为 175。等价地，若 $G=Q-4k+21$，则要证
$$
 G+a+\Delta\ge\min(4k-76,196-4k).
$$

#### 4. 覆盖次数与四个分支

把两根剩余允许柱按新盘末次使用时间排序为 $y,z$，前者的时刻为 $T$，未用取 $H$。从第一步新盘动作扫描至 $T$（含），累计用齐四柱就完成一次覆盖。完成动作兼作下一次累计的第一步。记完成次数为 $b$。在每个完成动作之前切开，得到 $b+1$ 个非尾块，再加上 $T$ 后不再使用 $y$ 的尾段。每块至多使用三柱。相邻新盘动作不能使用同一无序柱对，否则是同一枚盘的往返，删掉后更小的旧盘动作仍然合法。

##### 4.1 零次覆盖

[零次覆盖完整论证](research/next/zero-all.md)证明
$$
 Q+a+L\ge16r+15-8(34-k)_+ ,
$$
即 (1)。两个终柱的盘分别拼成三柱转移，每组至多四枚。最紧的是两组各四枚。此时在第一批最大盘首动处，按柱分成三堆旧盘。把两堆中最小的静止盘作为大小分界，小盘临时并塔作五柱疏散，较大盘在相反的时间方向少一根柱可用。另在三盘转移的第四个柱对处重新分堆，补足最后的余量。所用插盘和两步计数分别见[双向投影](research/next/zero-plus.md)、[静止盘](research/next/zero-40.md)与[合塔](research/next/zero-41.md)。

##### 4.2 一次覆盖

[一次覆盖完整论证](research/next/one-40.md)第 2–4 节用三柱换名拼接证明 $r\le8$，且 $r=8$ 时 $L\ge30$。第 5–6 节在中间块第三步或覆盖完成处观察旧盘。若两块都短，则直接限制尾段前能启动的盘数。得到 $G+\Delta\ge\min(4k-76,196-4k)$，也就是不使用 $a$ 即可推出 (1)。

##### 4.3 两次覆盖

[两次覆盖完整论证](research/next/two-trajectories.md)式 (1) 给出 $Q+\Delta\ge8\min(k,34)-97$。该稿依照第二、三块的长度分五类。长块内部再观察一到两个时刻，记录旧盘处于固定柱、本块未用柱还是当步另一空闲柱。将至多七步的旧盘轨迹与 16 组整数权重逐一比较，得到各类对新盘费用的最低要求。

为补足所需的 $\Delta$，给新盘插入六枚更小的虚拟盘。按四个块各付至多 17 步，基本下界为
$$
 L\ge V_4(r+6)-4\cdot17\ge16r-132 .
$$
[虚拟六盘的短块计算](research/next/virtual-six.md)通过四柱六盘图的最短距离，在块很短时减少这 68 步的转移预算。这样提高了 $L$ 的下界，覆盖所有五类。

##### 4.4 至少三次覆盖

[至少三次覆盖完整论证](research/next/trajectories.md)式 (1) 仍给出 $Q+\Delta\ge8\min(k,34)-97$。只保留所选旧盘中在 $H$ 后走至多七步者。在首切点至终点间，取这些盘在 $x$ 上堆高最小的一刻。若某盘在包含该时刻的整个观察区间都停于 $x$，它必从首切点到终点始终静止。这个对所有盘共同的限制让逐盘加权成为可能。

观察前 $3,4,5,6,7,8$ 或 12 个切点及终点，用 45 组有理权重控制所有 $b\ge3$。与上节相同，每组权重要求的费用界来自逆向疏散和直达数。三次覆盖时另用[三盘的短块插入](research/next/three-short.md)补足额外约束。

四种情形都推出 (1)，因而 $M\ge16n-369$，与反例假设矛盾。这证明了命题的全局下界。结合第 2 节上界和整塔恒等式，在 $35\le N\le56$ 得到所述整塔公式。$\square$

#### 5. 复现与审阅

在仓库根目录用 Python 3.9 或更高版本运行下列命令，无需第三方库。

~~~sh
python -B research/check/verify_56.py
~~~

| 对象 | 原验证器 | 第二种核验 |
|---|---|---|
| 零、一次覆盖 | [低覆盖参数算术](research/check/verify_low_covers.py) | 组合论证见两份分支稿 |
| 六盘短块 | [图距离与 3435 个柱对序列](research/next/check_virtual_six.py) | 逐层最短路递推见计算稿 |
| 两次覆盖 | [16 组权重](research/next/check_two_trajectories.py) | [按累计步数独立枚举](research/check/verify_two_independent.py)，共 49126 项 |
| 至少三次覆盖 | [45 组权重](research/next/check_trajectories.py) | [按状态合并的动态规划](research/check/verify_trajectories_dp.py) |

权重文件分别为[两次覆盖](research/next/two_trajectory_weights.txt)和[至少三次覆盖](research/next/trajectory_weights.txt)。它们的正确性只需检查非负性、整数内积和右侧上限。无需信任寻找权重的线性规划软件。上述命令不枚举全部五柱路径，也不验证文字中的逻辑归约。建议先独立核对第 3 节的切分、零覆盖稿第 5 节的分堆和两次覆盖稿第 4 节的各列上限，再复算有限部分。

### A37. 五柱疏散斜率 32 的三至九次覆盖（2026-12-16）

[分支稿](research/next32/middle-56.md)。这是我的推断，不是文献里的原话。本节依赖 A36。

#### 1. 旧盘数的系数

要证明五柱疏散 $M\ge32n-1249$。在最早固定底盘处切分，仍有 $k+r=n-1,\ M=P+Q+L,\ P\ge16k-368$。令
$$
 \Omega=8k-Q,\qquad \Delta=L-16r+160 .
$$
当
$$
 \Omega-97\le \Delta+8(75-n-r) \tag{1}
$$
时，上述三段相加即得所求。这里 $\Delta$ 仍以四柱斜率 16 为基准。

取 $3\le b\le9$，令 $s=\min(b,8)$。用[至少三次覆盖稿](research/next/trajectories.md)的全部逐盘约束，保留全体 $k$ 枚旧盘中 $H$ 后走至多七步的盘。其他盘各自对 $\Omega$ 的贡献非正。保留盘数上限以 $k$ 代替 34。若 $s=3$，原加权表最末两列改用 $I_1+I_3\le8$ 和 $I_2\le4$，因为每对起终柱只可能用一次，首块的直达也至多四枚。这样无需再为两列预留额外节省。

记 $R_s$ 为该表按上述方式改动末两列、盘数暂取 34 的上限向量。令 $w_{sj}$ 为[权重文件](research/next/trajectory_weights.txt)中相应行各权重除以分母的向量，$c_{sj}$ 为其中盘数列的系数。逐盘不等式没有改变，按实际路径的最小塔高区间 $j$ 相加，得到
$$
 \Omega-97\le
 F_b(k):=\max_{1\le j\le s}\left\lfloor
 w_{sj}\cdot R_s-97+c_{sj}(k-34)
 \right\rfloor . \tag{2}
$$
取整成立是因为左边为整数，$k<34$ 时同样适用。

#### 2. 与插盘下界比较

在四柱路径中插入 $t$ 枚最小盘，[按块移动](research/next/new-old-small.md)得
$$
 \Delta\ge D_b(r):=\max_{t\in\{0,1,3,6\}}
 \left\{\frac{\Phi_4(r+t+1)-1}{2}-(b+2)\Phi_4(t)-16r+160\right\}.
$$
以 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)计算疏散费用。在 $0\le r<n$ 逐项取
$$
 \min_r \big(D_b(r)+8(75-n-r)-F_b(n-1-r)\big)
$$
得到下表。横线表示此处没有利用这个估计排除该组。

| $b$ | $n=56$ | 57 | 58 | 59 |
|---:|---:|---:|---:|---:|
| 3 | 27 | 18 | 9 | 0 |
| 4 | 30 | 22 | 14 | 5 |
| 5 | 24 | 16 | 8 | 0 |
| 6 | 16 | 8 | 0 | — |
| 7 | 18 | 10 | 2 | — |
| 8 | 19 | 11 | 3 | — |
| 9 | 14 | 6 | — | — |

[逐项有理数复核](research/next32/check_middle.py)读取原有证书，核对 (1)、(2) 与直接相加所得差值。表中有数字的范围全部满足 (1)，从而达到 $M\ge32n-1249$。$\square$

### A38. 五柱三至九次覆盖的新证书，疏散至 61 盘（2026-12-16）

[独立稿](research/next32/middle-61.md)。这是我的推断，不是文献里的原话。原 A37 所用 $\Delta$ 以四柱斜率 16 校准，本节起改按斜率 32 校准。

#### 1. 化成旧盘的费用缺额

沿用首轮估计的分解 $n=k+r+1,\ M=P+Q+L$。考虑任一最短疏散路径，假定 $3\le b\le9$。要证明
$$
 n\le61\quad\Longrightarrow\quad M\ge32n-1249 .
$$
记
$$
 \Delta=L-32r+480,\qquad \Omega=16k-Q .
$$
由 $P\ge16k-368$，只需 $\Omega-369\le\Delta$。

在全部旧盘中只保留 $H$ 以后走至多十五步者，称为集合 $J$。删去的盘对 $\Omega$ 贡献非正。这里十五步仅是后段计费的选择，与全路径最小反例的三十一步上限无关。取 $t_0=H$，$t_1,\ldots,t_b$ 是各覆盖完成动作刚结束时，$t_{b+1}$ 为终点。对一枚保留盘，令 $x_i$ 为在 $t_i$ 位于 $x$ 的指示量，$p_i$ 为从 $H$ 至 $t_i$ 的累计步数，$m_i=p_i-p_{i-1}$，故 $x_0=p_0=0,\ q=p_{b+1}\le15$。

由[最小塔高引理](research/next/trajectories.md)第 2 节，存在公共 $1\le j\le b$。每枚盘要么从 $t_1$ 到终点始终静止于 $x$，要么 $m_{j+1}\ge1$。每段若 $m_i=0$，则 $x_{i-1}=x_i=1$。两端均在 $x$ 时又不可能只走一步。该引理只依赖堆叠次序和覆盖，与十五步截断无关。

#### 2. 权重文件中各项的意义

每列是对 $J$ 中单盘贡献求和。用 $v_+=\max(v,0)$。列名中 $i$ 是区段末端的下标，$1\le i\le b+1$，凡用到前一外柱切点的列均从 $i=2$ 开始。

| 列名 | 一枚盘的贡献 | 总上限 |
|---|---|---:|
| $\texttt{n}$ | 1 | $k$ |
| $i\texttt{:X:}a$ | $x_i(a-p_i)_+$，$a=2,8,16$ | 依次 3、97、369 |
| $i\texttt{:U}$ | 从 $x$ 到外柱且 $m_i=1$ 的指示量 | 2 |
| $i\texttt{:W}$ | 从外柱到 $x$ 且 $m_i=1$ 的指示量，$i\ge2$ | 2 |
| $i\texttt{:raw}$ 与 $i\texttt{:I}$ | 两端均在外柱且 $m_i=1$ 的指示量，合计记为 $I_i$ | 前者取 4，末段取 3。后者见第 3 节 |
| $i\texttt{:prev:2}$ | 前端在外且 $m_i=1$ | 6 |
| $i\texttt{:prev:3}$ | 前端在外且 $m_i\le3$ | 18 |
| $i\texttt{:post:2}$ | 后端在外且 $m_i=1$ | 6 |
| $i\texttt{:in:4}$ | 前端在外、后端在 $x$ 时为 $(4-m_i)_+$，否则为零 | 16 |
| $i\texttt{:in:-2}$ | 前端在外、后端在 $x$ 且 $m_i=2$ | 5 |

前三类塔界是将 $t_i$ 在 $x$ 的盘倒放至 $H$，对正贡献的子集用 $V_5$ 下界。直达数见[至少三次覆盖稿第 3 节](research/next/trajectories.md)。下面补充外柱费用。

**从外柱出发。** 同一个切点的外盘分布在至多两根柱上。对某根柱上的盘，正放至新盘下一次使用该柱的时刻，就得到一次疏散，且这一时刻在该区段内。末段若不再使用该柱，则它是 $A,B$ 之一，正放到终点即可。按[三步盘容量](progress.md) A6，每堆在本区段只动一步的盘至多三枚、至多三步的盘至多九枚，因为截断只会降低次数。由此得到两列 $\texttt{prev}$。把后端的每一堆倒放至上次使用该柱的时刻，同理给 $\texttt{post:2}$。对终点 $y,z$ 的盘，新盘最后用两柱的时刻都不早于 $t_b$，因此倒放也有效。

**从两根外柱到 $x$。** 倒放后从 $x$ 整塔出发，目标只占两根已知外柱。若取任意 $d$ 枚，起塔下加两枚更大的盘。到达目标状态后，$x$ 和另外两根柱都无小盘，三步可把这两枚大盘作为整塔移到其中一根空柱，仍有 $x$ 和另一根柱同时空出。原费用至少 $V_5(d+2)-3\ge4d-16$。只取走不足四步的盘便得到 $\texttt{in:4}$。恰两步者用过的非源柱无序对不能重复，且这对中至少有一个目标柱。四根非源柱的六对中有一对不含目标柱，故至多五枚，得到 $\texttt{in:-2}$。

#### 3. 用直达数改进插盘估计

按块插入 $t=1,3,6$ 枚最小盘，记 $C_t=(b+2)\Phi_4(t)$，其中 $\Phi_4(1),\Phi_4(3),\Phi_4(6)$ 分别为 1、5、17。记
$$
 z_i=(I_i-2)_+\ (1\le i\le b),\qquad z_{b+1}=(I_{b+1}-1)_+,
 \qquad \theta_1=0,\quad\theta_3=1/2,\quad\theta_6=5/2.
$$
有
$$
 \Delta\ge V_4(r+t)-C_t-32r+480+\theta_t\sum_i z_i. \tag{1}
$$

确实，第 $i$ 个非尾块若有 $I_i=3,4$，则块长至多 2、1。见[首块计数](research/next/two-41.md)第 2 节。插入三盘时，分别可省至少 1、2 步。插入六盘时可省至少 7、10 步，见[虚拟六盘稿](research/next/virtual-six.md)。因此单独使用时节省量至少为 $2\theta_t z_i$，涉及第 $i,i+1$ 次转移。

最后 $I_{b+1}$ 从观察 $t_b$ 计到终点。若 $t_b=T$，则末个非尾块仅一步，足以省 $2\theta_t z_{b+1}$ 步。若 $t_b<T$，则至多两枚直达 $y,z$，两枚同时直达只可能来自该块的未用柱，且此柱在尾段也不再使用。此时最后一次转移可改为疏散，三盘、六盘各省 1、5 步，详见[末段论证](research/next/two-42.md)第 1、3 节。这一修改至多涉及第 $b+1,b+2$ 次转移。

同奇偶下标对应的转移对互不重叠。只选奇数或只选偶数，取节省较多的一种，至少得到两种节省量的平均值。故有 (1)。相应地，$\texttt{I}$ 列在求和时先给常数上限 2（末段为 1），再加 $z_i$。只要该列系数至多 $\theta_t$，多出的成本就由 (1) 支付。$\texttt{raw}$ 不依赖插盘，允许同时使用。

#### 4. 每个覆盖数只核对两个新盘数

设下表的分界盘数为 $r_0$。左栏取 $r\le r_0-1$，右栏取 $r\ge r_0$，将对应的边界点记作 $r_*=r_0-1$ 或 $r_*=r_0$。另取 $k_*=60-r_*$。左栏对 $V_4(r+t)$ 用 $16(r+t)-160$，右栏用 $32(r+t)-480$。由此在 $r_*$ 的基础下界为
$$
 B_*=\begin{cases}
 16(20-r_*+t)-C_t,&\text{左栏},\\
 32t-C_t,&\text{右栏}.
 \end{cases}
$$
表中“上限”是第 5 节逐个 $j$ 验证后，取最大值并向下取整的旧盘缺额上限，已扣除式 (1) 的直达补偿。

| $b$ | $r_0$ | 左 $t$ | 左上限 | 左 $B_*$ | 右 $t$ | 右上限 | 右 $B_*$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 15 | 3 | 117 | 119 | 6 | 106 | 107 |
| 4 | 16 | 3 | 92 | 98 | 6 | 81 | 90 |
| 5 | 17 | 3 | 71 | 77 | 6 | 61 | 73 |
| 6 | 17 | 3 | 58 | 72 | 6 | 50 | 56 |
| 7 | 18 | 1 | 53 | 55 | 3 | 43 | 51 |
| 8 | 18 | 1 | 47 | 54 | 3 | 36 | 46 |
| 9 | 18 | 1 | 42 | 53 | 3 | 31 | 41 |

**取整的处理。** 式 (1) 中的节省量来自实际整数步数，因此可将 $\theta_t\sum z_i$ 向上取整。上表中上限对应的严格不等式为常数部分 $<B_*+1$。若盘数系数为 $0\le c\le16$，则 $k\le60-r$。左栏 $c(k-k_*)\le16(r_*-r)$，右栏 $c(k-k_*)\le0$。前者正好由左栏的四柱线性下界随 $r$ 减小而增长的部分支付。因此在全部 $r$ 上有
$$
 \Omega-369< B_*+1+16(r_*-r)_+ + \left\lceil\theta_t\sum z_i\right\rceil .
$$
左边为整数，右边减一不大于 $\Delta$，即得结论。

#### 5. 如何复核权重

[84 行证书](research/next32/middle_weights.txt)按 $b,r_*,j$ 排列。第四项为正分母，余下的非零项为整数分子。获取权重时用过浮点线性规划。下面的检查完全用整数，精确性不依赖优化软件。

[核验器](research/next32/check_flow_middle.py)首先检查系数非负、盘数列系数不超过 16、$\texttt{I}$ 的系数不超过 $\theta_t$。按第 2 节的常数上限和 $k_*$ 求加权和，减去 369，验证它严格小于 $B_*+1$。

还须验证，任何允许的单盘轨迹各列的加权和至少为 $16-q$。从 $t_1$ 起静止在 $x$ 的盘只需枚举其抵达前步数 1 至 15。其余盘在 $j$ 到 $j+1$ 之间必须动。对它们，从 $(x_0,p_0)=(0,0)$ 开始，第 $i$ 层按第 1 节的必要条件枚举 $x_i$ 及 $0\le m_i\le15-p_{i-1}$，把第 2 节的单段贡献加入已有费用。状态 $(x_i,p_i)$ 相同时只保留较小加权和，因为其后允许的选择和新费用完全相同。最终逐一检查各终态最小加权和不小于 $16-p_{b+1}$。因此每枚保留盘都满足该不等式。对盘求和并用第 3–4 节即得
$$
 \Omega-369\le\Delta,\qquad M\ge32n-1249 .
 \qquad\square
$$

### A39. 五柱整塔 57、58 盘（2026-12-16）

[独立合并稿](research/next32/五柱57和58盘-合并证明.md)。这是我的推断，不是文献里的原话。以下使用 A36 至 A37 及链接内的分支证明。

#### 1. 上界与最小反例

设 $N=n+1$。在 $n=56,57$ 时，先用五柱把最小的 35 枚盘转移到允许柱，花 351 步，再用余下四柱疏散 $n-35$ 盘。由 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及整塔恒等式，$V_4(21)=192,\ V_4(22)=224$，故
$$
 V_5(56)\le543,\qquad V_5(57)\le575.
$$

取 $V_5(n)<32n-1249$ 的最少盘数反例，限于 $n\le57$。前段下界 $V_5(n)\ge16n-369$ 保证 $n\ge56$。取一条最短路径，费用 $M$。删盘说明每枚盘至多动 31 步，最大盘只动一次的证明同前稿。

在最早固定末态底盘 $D$ 的时刻 $H$ 切开。除 $D$ 外已启动的 $k$ 枚为旧盘，未启动的 $r=n-1-k$ 枚为新盘。记 $P$ 为截至 $H$ 的总费用，$Q,L$ 为此后旧、新盘费用，$a$ 为在 $H$ 后一瞬位于起柱 $A$ 的旧盘数。按前稿，
$$
 P\ge1+V_5(k)+a\ge\max(16k-368,32k-1248)+a .
$$
设 $K=\min(k,55)$，$\Delta_{32}=L-32r+480$。只需
$$
 Q+a+\Delta_{32}\ge16K-369 .\tag{1}
$$
也可以仅用 $P\ge16k-368+a$ 而证明
$$
 Q+a+L\ge8k+24r+8n-857 . \tag{2}
$$

#### 2. 各个覆盖数

令 $b$ 为新盘截至两根允许外柱较早的末用时刻 $T$ 时累计用齐四柱的次数，覆盖完成动作仍作为下一次累计的首步。

- **$b=0$。** [零覆盖稿](research/next32/zero-62.md)在 $n\le62$ 证明 $Q+a+L\ge8k+24r-361$。其中两批新盘各至多五枚。在第一批最大盘首动处按柱分组，并在其余盘给次大盘让路的区间内插入虚拟盘。由 $8n-857\le-361$ 得 (2)。
- **$b=1$。** [一次覆盖稿](research/next32/one-62.md)证明 $Q\ge8k-181,\ r\le10,\ L\ge24r-180$，也得 (2)。该稿的关键在九枚与十枚新盘的两个三柱转移费用下界。
- **$b=2$。** [两次覆盖稿](research/next32/two-56.md)用 $8k-Q$ 和 $\Delta_{16}=L-16r+160$ 证明 $8k-Q-\Delta_{16}\le209-8r$。因 $209\le697-8n$，移项即得 (2)。该稿适用于 $n\le61$，其[权重核验](research/next32/check_two_61.py)单独运行。
- **$3\le b\le7$。** 由[首轮中间覆盖估计](research/next32/middle-56.md)的第 2 节表格，$n=56,57$ 的最小余量均为正。此处不依赖[加强版](research/next32/middle-61.md)，后者还处理了 $n\le61,\ 3\le b\le9$。
- **$b\ge8$。** [较多覆盖的前缀估计](research/next32/many-56.md)选取 $K$ 枚旧盘，在首八个切点和第九切点或终点应用七步轨迹权重，已付至少 $8K-101$ 步。若 (1) 不成立，则第九切点及以后每个切点仍有至少 $\lceil(\Delta_{32}+1)/13\rceil$ 枚盘要在不重叠的时段移动。与 $\Delta_{32}\ge\max(0,16(20-r),30-b,86-5b)$ 联合，得到 (1)。

故最小反例不存在。上界取等，由整塔恒等式
$$
 d_5(57)=2\cdot543+1=1087,\qquad
 d_5(58)=2\cdot575+1=1151 .
 \qquad\square
$$

#### 3. 复算

在仓库根目录依次运行。第一项复算前段稿的新证书，第二、三项是本稿依赖的两次覆盖和中间覆盖计算，最后一项检查供后续研究使用的加强版。

~~~sh
python -B research/check/verify_56.py
python -B research/next32/check_two_61.py
python -B research/next32/check_middle.py
python -B research/next32/check_flow_middle.py
~~~

上述程序不替代对路径切分与每列上限的数学审查。

### A40. 两次覆盖加强至疏散 62 盘

这是我的推断，不是文献里的原话。以下计算辅助候选证明同时保存在[两次覆盖加强稿](research/next32/two-62.md)。本条只处理一个分支，其他分支另证。

#### 1. 要证的不等式

设 $V_5(n)\ge32n-1249$ 在 $n\le62$ 范围内有反例，取最小的盘数和相应最短路径。本文只排除两次覆盖的情形。按[前稿第 1 节](research/next32/two-56.md)在首根允许柱 $x$ 的底盘固定动作 $H$ 处切分，有
$$
 M=P+Q+L,\quad n=k+r+1,\quad P\ge16k-368 .
$$
这里 $Q,L$ 分别为 $H$ 后 $k$ 枚旧盘和 $r$ 枚新盘的费用。每枚盘至多走三十一步。记 $\Omega=8k-Q,\ \Delta=L-16r+160$。由 $n\le62$，只须证
$$
 \Omega-\Delta\le201-8r . \tag{1}
$$

在新盘的四柱投影中，起柱为 $A$，终点清空 $A,B$。按最后使用时刻排序，另两柱为 $y,z$，较早时刻记为 $T$。在两次用齐四柱的动作之前各切一次，截至 $T$ 三块长度依次为 $u,v,w$，尾块在 $T$ 后。记各块未用柱为 $a,p,c,y$，相邻未用柱不同。块内相邻新盘动作使用不同的无序柱对，因而每两相邻步用齐本块三柱。

插入六枚虚拟小盘。按[前稿式 (4)](research/next32/two-56.md)和[六盘节省表](research/next/virtual-six.md)，
$$
 \Delta\ge28+16(r-14)_++\sigma,\qquad x_+=\max(x,0). \tag{2}
$$
其中 $\sigma$ 为四次虚拟整塔转移可省步数的下界。单块长至多四、二、一时，可分别省至少三、七、十步。首块与第三块的节省可相加。第二、三块均长至多二时合计至少省十二步，且若其中一块只有一步则至少省十五步。

#### 2. 盘数与观察方式

沿用[前稿第 2 节](research/next32/two-56.md)的计数。$s,e$ 是最终分别落在 $y,z$ 的新盘数，$h$ 是尾块才首次移动的盘数。已有如下限制。

- $r\ge13$ 时 $h>0,\ e\le6,\ s\ge7$，全部 $s$ 枚至迟在第二块已经启动，且 $u,w\ge3$。
- $r\ge14$ 时 $s\ge8,\ u,w\ge7,\ v\ge5$。此时 $s\le9$，因为第二块停在未用柱 $p$ 且终落 $y$ 的至多四枚，余下去 $y$ 的通过换柱拼接完成三柱整塔转移，至多五枚。故 $e\ge5$。尾块有至少四步。事实上单看尾块中最大的 $h$ 枚盘以及已启动的 $e-h$ 枚 $E$ 盘，在第一枚新启动盘首动以后含当步已有至少 $(2^h-1)2^{e-h}\ge16$ 步。
- 若 $r=13$ 且 $v\le2$，因为 $s\ge7$ 枚都在前两块启动，首块至少启动五枚，故 $u\ge16$。
- 若 $v,w\le2$，则 $r\le11$，且 $r=11$ 时 $u\ge5$。

按下表从上往下匹配类别。各块取所列序号的新盘动作刚结束时作为观察时刻。最右两列是第 4 节所用的整数上界。

| 类别 | 条件 | 第二块观察 | 第三块观察 | $u\ge5$ | $u\le4$ |
|---|---|---|---|---:|---:|
| L | $r\ge14$ | 1，3 | 1，3 | 117 | 不适用 |
| A | $v\ge5,w\ge4$ | 1，3 | 1，3 | 124 | 124 |
| B | $v,w\ge3$ | 1，2 | 1，2 | 127 | 127 |
| C | $v\le2,w\ge3$ | 1 | 1，2 | 132 | 135 |
| D | $v\ge3,w\le2$ | 1，2 | 1 | 132 | 132 |
| E | $v,w\le2$ | 1 | 1 | 149 | 158 |

取全部 $H$ 后走至多七步的旧盘，其他盘对 $\Omega$ 的贡献不为正。按表中的时间顺序给观察编号，另把全路径终点作为最后一次观察。L 类稍后另加两个时刻，它们不改变上述编号。记 $p_i$ 为旧盘自 $H$ 到第 $i$ 个观察的累计步数。除终点外，每个观察的状态 $X,W,F$ 分别表示在 $x$、本块未用柱、该步避开的另一根外柱。终点状态 $X,O$ 分别表示在 $x$ 和不在 $x$。

取[斜率 16 单盘轨迹稿](research/next/two-trajectories.md)第 2–4 节的所有逐盘必要条件及计数列，L 类先按该稿 A 类处理。仍按原观察确定最小塔高区间，不要求新增时刻另行满足这个条件。记 $\alpha=[u\le2],\ \beta=[w=1]$，原稿起始直达、末段外柱间直达的上限分别是 $1+\alpha,\ 2+\beta$。

保留[前稿第 3 节](research/next32/two-56.md)的首个观察在 $X$ 的一步盘至多三枚，以及 A、L 类的 $F$ 到 $F$ 两步盘至多三枚。C、E 类再计首个观察时在外柱且累计至多两步的盘数。当 $u\ge5$ 时，前稿已证至多九枚。当 $u\le4$ 时取十八枚，因两根空闲外柱都曾在首块被新盘使用。从各柱倒放至上次使用时刻都是疏散，各自至多三步的盘均不超过九枚。

**两步路线。** 再任取两个不同观察，固定起柱和终柱。只走两步且经过同一中转柱的盘至多一枚。若有两枚，较小者须先离开起柱，且要先到达终柱才能让较大者到中转柱。若终柱不同于起柱，较小者接着会阻挡较大者就位。若终柱就是起柱，它已挡住较大者离开。因此起终柱不同有至多三枚，一般有至多四枚。程序以 `ab` 为此类列的前缀，终点的 $O$ 代表两根柱，不使用这种计数。若两端恰有一端为 $X$，或在 A、L 类中从第二块 $W$ 到第三块 $W$，用上限三，其他情况取四。

#### 3. L 类增加的两个时刻

本类 $u,w\ge7$，尾块也有至少四步。在首块和尾块各取第三步为新观察，分别记为 $P_*,T_*$。全体观察的时间顺序为
$$
 P_*,\ 1,\ 2,\ 3,\ 4,\ T_*,\ 5 .
$$
程序中新增列用 `pre`、`0` 表示 $P_*$，用 `tail` 表示 $T_*$。原轨迹的累计步数仍然从 $H$ 算起。将第一段和末段的步数分别按新增时刻分拆成非负整数。

##### 3.1 位置与移动次数的限制

- 从 $H$ 到 $P_*$ 未动者只能在 $W$，因为 $x$ 起初没有旧盘，而首块头两步用齐三根活动柱。从 $P_*$ 到观察 1 用齐四柱，零步只能是 $X$ 到 $X$，此时不能恰为一步。$P_*$ 的 $F$ 盘若仅走一步，只能到 $X$。它必须在首块第四步前离开，观察 1 的两根空闲外柱都在首块第四或第五步仍被用到。
- 从观察 4 到 $T_*$ 用齐四柱。$y$ 在 $T$ 使用，$A,B,z$ 都在尾块前两步使用。因此零步只能是 $X$ 到 $X$，此时不能恰为一步。观察 4 的 $F$ 盘要在第三块第四步前离开，目标为尾块的 $W$ 或 $F$ 时还得等 $T$ 或尾块第二步用完目标柱，故不能一步完成。观察 4 的 $W$ 盘在尾块第二步或以前必须腾空原柱，也不能一步直达尾块的 $F$，因为目标柱在尾块第二步使用。
- 从 $T_*$ 到终点不动者只能是 $X$ 到 $X$ 或 $W$ 到 $O$，因为尾块的 $F$ 在第四步使用。仍排除 $X$ 到 $X$ 恰走一步。

##### 3.2 新增计数上限

- $P_*$ 时在 $X$ 且只走一步者至多三枚。此时在 $F$ 且只走一步者至多一枚。事实上 $F$ 在首块第二步使用，能等到该步结束才从原柱直达的只能来自 $a$。
- $P_*$ 时在 $W$ 的旧盘，从此时到观察 1 已完成疏散，因为观察 1 使用 $a$。在这段只走一步者至多三枚，至多三步者至多九枚。
- $T_*$ 在 $X$ 的盘从该时刻倒放到 $H$ 是一次疏散，故这些盘的 $8-p_{T_*}$ 之和至多 97。
- 另取涉及新增观察的固定起终柱对。二者不同时，一步直达上限一，两步上限三。程序中 `one`、`two` 开头的列只取确实不同的柱对。首块 $W$ 与第二块 $W$ 不同，第三块 $W$ 与尾块 $W$ 也不同。

#### 4. 整数验证与合计

以 $R_g$ 表示第 2 节表中对应列的整数上界。把原盘数列上限设为 49，先令 $\alpha=\beta=0$。按[验证器](research/next32/check_two_62.py)逐条枚举，使用有理权重验证下列事实。权重由线性规划寻找，复核只需要 Python 标准库。

1. 对每类及每个最小塔高区间，有一行非负权重。每一条单盘轨迹的列贡献与该行权重的内积至少为 $8-q$，其中 $q$ 是总步数。
2. 起始直达、末段外柱间直达的各组权重和分别至多二、一。只有 E 类使用盘数列，系数至多一。
3. 每一行和计数上限向量的内积严格小于 $R_g+1$。下表后两列给出对最小塔高区间所取的最大值。

| 类别 | 轨迹数 | 轨迹、区间核对数 | $u\ge5$ | $u\le4$ |
|---|---:|---:|---:|---:|
| L | 24066 | 71577 | $49689/422$ | 不适用 |
| A | 4825 | 15745 | $9939/80$ | 同左 |
| B | 5932 | 19923 | $53651/420$ | 同左 |
| C | 2301 | 6117 | $2651/20$ | $1486/11$ |
| D | 2302 | 6114 | $265/2$ | 同左 |
| E | 660 | 1227 | $449/3$ | $476/3$ |

选取真实路径的公共最小塔高区间，把上述逐盘不等式相加，由整数性得
$$
 \Omega\le R_g+2\alpha+\beta+[g=E]\,(k-49)_+. \tag{3}
$$

下面代入 (2) 和 $k\le61-r$。

- L 类有 $\Omega-\Delta\le117-28-16(r-14)=89-16(r-14)$，不超过 $201-8r$。
- A、B 类有 $r\le13$。若 $r=13$，则 $u\ge3$，故 $\alpha=\beta=0$。A 类有 $124-28=96$。B 类的 $v\le4$ 或 $w=3$，故有 $127-31=96$，两者均不超过目标 97。若 $r\le12$，则 $127+2-28=101$ 也足够。
- C 类有 $r\le13$。若 $r=13$，则 $u\ge16$，有 $\Omega-\Delta\le132-35=97$。若 $r\le12$，则 $135+2-35=102$ 已够。
- D 类有 $r\le12$，故 $\Omega-\Delta\le132+3-35=100$，足够。
- E 类有 $r\le11$，且 $\Delta\ge40+2\alpha+\beta$。若 $\alpha=0$，用第二、三块的合并节省。若 $\alpha=1$，首块与第三块分开节省至少十四步，$\beta=1$ 时至少十七步。$r=11$ 时 $u\ge5$，故 $\Omega-\Delta\le149+1-40=110$，不超过目标 113。若 $r\le10$，则 $\Omega-\Delta\le158+12-r-40=130-r\le201-8r$。

至此所有两次覆盖情形均满足 (1)，故最少盘数反例已在这一分支排除。$\square$

### A41. 零覆盖分支的斜率 32 下界不需要盘数上限

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/zero-all.md)只排除 $b=0$ 的最小反例。取 $s=3,e=4$ 时在 $T$ 切开只给出 $251<255$，必须另找估计。下文在第一批最大盘首动时改切，得到 263。高度递推的 15 组整数核查全部通过。

#### 1. 只剩七至十枚新盘

由[前稿](research/next32/zero-62.md)，可以假定 $n\ge63$，每枚盘至多走三十一步，最大盘只走一步。起柱为 $A$，另一根禁柱为 $B$，最先固定允许柱底盘的动作记为 $H:u\to x$，该盘为 $D$。截至 $H$ 除 $D$ 外已启动 $k$ 枚旧盘，余下 $r=n-1-k$ 枚新盘。记 $P$ 为截至 $H$ 的费用，$Q,L$ 分别为以后旧盘和新盘的费用，$a$ 为 $H$ 后一瞬在 $A$ 的旧盘数。由前段界及最小性，
$$
 P\ge1+V_5(k)+a\ge 32k-1248+16(55-k)_+ +a,\qquad u_+=\max(u,0).
$$
所以只须证
$$
 Q+a+L\ge 31+32r-16(55-k)_+. \tag{1}
$$

新盘只能使用 $A,B,y,z$。按新盘最后使用的时间先后把其余两根允许柱命名为 $y,z$，较早时刻为 $T$，未用时取 $H$。设截至 $T$ 新盘没有用齐四柱。取 $w\in\{B,z\}$ 为未用柱，$v$ 为另一根。记终落 $y,z$ 的两批新盘为 $S,E$，枚数 $s,e$，费用 $L_S,L_E$。由前稿第 1 节，$s,e\le5$，$r=s+e\le10$，$L\ge2^s+2^e-2$，截至 $T$ 至多启动六枚新盘。

**$r\le6$。** 此时 $k\ge55$。前稿第 5 节末尾和第 6 节给出的下界仍成立，其中只需 $k\ge55$。具体地，如果截至 $T$ 已用三柱，则 $Q+a\ge8k-222$。在 $r=6$ 时再加 $L\ge14$，$r\le5$ 时不必再加。若 $T>H$ 而只用两柱，则 $s\le1$，且
$$
 Q+a+L\ge8k-277+\Gamma_e+2^s+2^e-2,\qquad
 (\Gamma_0,\ldots,\Gamma_5)=(0,0,0,20,28,32).
$$
对 $e=0,\ldots,5$，代入 $k=55,s=1$ 均已足够。若 $T=H$，$r=e\le5$，则有 $Q+a+L\ge8k-284+2^r-1+\gamma_r$（$r\ge1$），其中 $(\gamma_1,\ldots,\gamma_5)=(0,0,7,11,15)$，$r=0$ 时有 $Q\ge8k-305$。代入 $k=55$ 亦够。

**$r=7$。** 必已用三柱，且 $k\ge55$。$s\ge4$ 时前稿式 (9) 不补 $E$ 盘已给出 $Q+a+L\ge8k-198+22\ge255$。只余 $(2,5),(3,4)$。若 $E$ 次大盘在截至 $T$ 时已启动，便已启动六枚新盘，至少三十二步。之后还需全体最大盘首动及 $e-1$ 枚盘整塔转移，故 $L\ge40$。用前稿第 5 节在 $T$ 切分所得的 $Q+a\ge8k-222$ 即足够。

若 $E$ 次大盘尚未启动，可在 $w$ 组使用前稿第 2.1 节的补盘。

- 当 $(s,e)=(2,5)$ 时，在 $T$ 切分，$w$ 组只从 $T$ 后计正放费用。另一根空闲外柱的两向估计未用 $E$ 盘动作，故得 $Q+a+L\ge8k-222+34+\gamma_5\ge267$。
- 当 $(s,e)=(3,4)$ 时，改在 $S$ 最大盘首动时刻 $C$ 切分，用前稿式 (8) 的 $Z\ge8(k+d)-210$。此时 $w$ 组从 $C$ 后计正放费用，所复制的 $E$ 盘动作都在 $T$ 后。结合前稿式 (2)、(4)，得 $Q+a+L\ge8k-210+22+\gamma_4\ge263$。

#### 2. 取连续切点并给出费用上限

以下 $8\le r\le10$，$3\le s,e\le5$。若 $k>55$，在 $H$ 之后任取 55 枚旧盘，只计算它们的动作和属于它们的回源费。下文把所取枚数仍记为 $k$，相应费用仍记为 $Q,a$。这是合法的删盘投影，且 (1) 的右侧不变。故
$$
 62-s-e\le k\le55 .
$$

在 $T$ 时全体最大盘和 $E$ 次大盘均未启动，否则至少启动了 $s+e-1\ge7$ 枚。因此最大盘在 $R>T$ 从 $A$ 去 $z$，属于 $E$。按前稿第 2.1 节，在 $w$ 上补 $d$ 枚虚拟大盘，从 $H$ 一直等到 $T$ 以后才复制 $E$ 的动作。取
$$
 (d,\xi)\in\{(\min(3,e-1),0),\ (e-2,0),\ (1,2^{e-2})\}.
$$
与前稿相比，只有 $w=B,e=5$ 时把四枚改为三枚。这时只复制 $R$ 后四盘转移中较大三枚的动作，未复制的最小盘至少走八步。故在各情形下，实际复制的步数 $c_W$ 满足
$$
 L_E-c_W\ge(2^e-1)-(2^d-1)+\xi.
$$
即使从 $H$ 就把虚拟盘放在 $w$ 底下也不影响较小的旧盘。它们的投影从 $w$ 整塔出发，以终点（$w=B$）或 $R$（$w=z$）为末端，末端时虚拟盘和真实旧盘都避开 $w,A$。

令 $N=k+d$，$Z=Q+a+c_W$。若不满足 (1)，则
$$
 Z\le 31+32(s+e)-16(55-k)-(2^s+2^e-2)+(2^d-1)-\xi-1 . \tag{2}
$$
对给定 $s,N$，将右侧对所有上述可能的 $e,k,d,\xi$ 取最大值，记为 $B_*$。

只看 $S$ 在 $A,y,v$ 的三柱整塔转移。将无序柱对相同的连续动作合为极大段。每段只能是同盘往返，故压缩成零步或一步后仍是整塔转移，至少有 $2^s-1$ 段。依次选前 $2^s-1$ 段各自的首步，作为切点。相邻切点在 $A,y,v$ 中避开的柱不同。称第 $3$ 至第 $2^s-3$ 个切点为内点，共
$$
 m_s=2^s-5
$$
个，每个内点两边都至少还有两个切点。

在每个内点，$N$ 枚盘分成在 $x,w$ 和当次避开的活动柱 $\pi$ 上的三组 $X,W,F$。以下的 $W$ 包含虚拟盘。定义两个方向的费用
$$
 P_-=(H\text{ 至内点的旧盘步数})+a,\qquad
 P_+=(\text{内点以后的旧盘步数})+c_W ,
 \qquad P_-+P_+=Z .
$$
于是每个内点的 $P_-$ 都是从同一个起点累计的费用，相邻内点的差就是两点间真实旧盘的动作数。

#### 3. 单个内点的必要条件

记
$$
\begin{aligned}
 V(t)&=\max(t,2t-3,4t-21,8t-97,16t-369),\\
 W_4(t)&=\max(t,2t-2,4t-12,8t-48,16t-160,32t-480),\\
 E(0)&=0,\qquad E(t)=V(t-1)+1\quad(t\ge1),\\
 K(t)&=\max(t,2t-2,E(t)).
\end{aligned}
$$
$V,W_4$ 分别为五柱、四柱疏散下界。$E(t)$ 是一柱上 $t$ 枚盘全都至少移动一次的费用下界，在最大者首动前看其余盘即可。

##### 3.1 方向和静止盘

内点前的倒放称负向，内点后的正放称正向。$X$ 的疏散方向为负向，因为所取盘都小于 $D$，在 $H$ 时避开 $x,u$。$W$ 的疏散方向为正向，利用第 2 节所取末端。每组与其疏散方向相反的方向称该组的另一方向。负向盘费中在 $H$ 时位于 $A$ 的盘各加一步，正向只在 $W$ 中计入所复制的真实动作。

$X,W$ 中在本组另一方向没有移动的盘称为静止盘。静止盘在各自塔底形成一整段，因为任何盘在该方向上要移动时，比它小而最初同柱的盘必已移动。至少有一枚静止盘，因为 $d\ge1$ 枚虚拟盘都在 $W$ 的负向静止。

令最小静止盘为 $f$，其所在组记为 $U$，对面一组记为 $V'$。两组枚数记为 $\alpha,\beta$。它们在各自另一方向动过的盘数记为 $p,q$。另记 $i=|F|$。于是
$$
 \alpha+\beta+i=N,\qquad 0\le p<\alpha,\quad 0\le q\le\beta .
$$
$U$ 中恰有顶上 $p$ 枚比 $f$ 小，$V'$ 中有 $y_0\le q$ 枚比 $f$ 小，因为 $f$ 是两组静止盘中最小者。若 $f$ 为虚拟盘，则 $U=W$ 且 $V'=X$ 全部比它小，也符合上述条件。

##### 3.2 中间柱和同方向的活动盘

取 $Y=X$ 或 $W$，沿 $Y$ 的另一方向，从内点看到相邻切点，再看到该方向的末端。该方向上，$F$ 中 $i$ 枚盘及 $Y$ 中任意 $t$ 枚确实移动过的盘合计费用至少
$$
\begin{aligned}
 T(i)&=\min_{0\le b\le i}
 \big[\max\{V(i),\,D_0(i-b)+V(b)\}+b\big],\\
 C(i,t)&=\min\{T(i)+E(t)+t,\ V(i)+i+K(t)\}, \tag{3}\\
 D_0(0)&=0,\qquad D_0(j)=2V(j-1)+1\quad(j\ge1).
\end{aligned}
$$
其中 $D_0$ 为五柱整塔转移下界。具体论证如下。

相邻切点的动作使用 $\pi$，所以 $F$ 全组到那时已做一次疏散。若有 $b$ 枚届时不在 $Y$ 所在柱，另 $i-b$ 枚已从 $\pi$ 整塔转移到 $Y$ 所在柱。其余 $b$ 枚单独投影仍做过一次疏散。这给出最大值中的两项。相邻切点时不在 $Y$ 所在柱的盘只能在对面组所在柱或当时避开的活动柱。前者到该方向的末端必须腾空，后者在下下个切点就必须腾空，所以每枚还要动一次。由此 $F$ 在该方向费用至少 $T(i)$。

若到相邻切点时所取 $t$ 枚盘已全部移动过，其中最大者首动前及当步至少花 $E(t)$。在该步后一瞬，$t$ 枚都不在原柱。到相邻切点以前已回原柱的，至少又花一步。仍在外的，依据前一段的两柱腾空论证，也要再付一步。因此本组至少花 $E(t)+t$，$t=0$ 时直接取零。

若到相邻切点仍有一枚未动，则所有在相邻切点已经到达 $Y$ 所在柱的 $F$ 盘也还要移动，因为那枚盘还在它们下方并且以后会动。所以 $F$ 组至少花 $V(i)+i$。所取 $t$ 枚从原柱全体启动至少花 $E(t)$，另有直接转移计数给出的 $2t-2$。当 $Y=X$ 时，正向只动一次者只能直达 $y,z$。当 $Y=W$ 时，负向只走一步且不计回源费者原来只可能在 $y,z,B$ 中除本柱外的两柱。每个固定起终柱对至多一枚直接转移盘。合计至少 $K(t)$，从而得 (3)。

##### 3.3 最小静止盘控制两向费用

记 $A_0$ 为沿 $U$ 疏散方向的全部费用，$B_0$ 为相反方向的全部费用。它们按某种顺序正是 $P_-,P_+$。有
$$
\begin{aligned}
 A_0 &\ge V(\alpha)+C(i,q),\\
 A_0 &\ge V(\alpha+l)-D(p+l)+C(i,q-l)
      &&(0\le l\le y_0,\ p+l\le20),\\
 B_0 &\ge \max\{V(\beta), W_4(\beta-y_0)+V(y_0)\}+C(i,p). \tag{4}
\end{aligned}
$$

第一式是 $U$ 塔的疏散与 (3) 直接相加。第三式中，$V'$ 内比 $f$ 大的盘在该方向不能使用 $U$ 的柱，故可用四柱疏散。若 $V'=W$，所复制的动作也都避开 $x$。若 $V'=X$ 且这批盘非空，则 $f<D$，故 $u\ne w$，否则 $f$ 会挡住 $D$ 在 $H$ 的动作。其余 $y_0$ 枚也做一次五柱疏散。再计 $F$ 和 $U$ 中 $p$ 枚盘的费用下界 (3) 即得。

第二式用一次合塔。这里 $D(m)$ 是在五柱上将 $m$ 盘整塔分到指定两柱、每盘所在柱均预先指定的费用上界。允许原柱是指定两柱之一。令
$$
 D_3(m)=2^m-1,\qquad
 D_b(0)=0,\qquad
 D_b(m)=\min_{0\le j<m}\{2D_b(j)+D_{b-1}(m-j)\}\quad(b=4,5),
$$
取 $D=D_5$。三柱时，若最大盘的目标为原柱，可不动它。否则先把其余盘整塔移到第三柱，再动最大盘，最后递归摆好较小盘。四、五柱时可选一根异于原柱及两根目标柱的暂存柱，将最小 $j$ 盘整塔移到那里。下方 $m-j$ 枚不使用暂存柱摆好，最后再分配最小 $j$ 盘，得到所写的上界。程序只用到 $m\le20$。

从 $U$ 柱上 $\alpha+l$ 盘的一座整塔出发，加入的 $l$ 枚取自 $V'$ 中比 $f$ 小的盘。原 $U$ 组中也只有顶上 $p$ 枚小于 $f$，故只需将顶上 $p+l$ 盘按真实分配放回两柱，至多用 $D(p+l)$ 步。再沿 $U$ 的疏散方向走真实投影。若 $U=X$，这些额外的盘小于 $f<D$，在 $H$ 时也避开 $x,u$。若 $U=W$，额外的真实盘都避开复制动作的两端，在所取末端也避开 $w,A$。故合塔投影仍为疏散。剩下 $q-l$ 枚活跃盘及 $F$ 另用 (3)，得到第二式。

##### 3.4 确定可行的前段区间

对给定 $\alpha,\beta,i,p,q$，让 $y_0$ 遍历 $0,\ldots,q$。按 (4) 分别取两向下界 $L_-,L_+$，保留 $L_-+L_+\le B_*$ 的取值。若没有可保留者，删去这组参数。程序也预先略过 $V(\alpha)+V(\beta)+2T(i)>B_*$ 的情形，因为 (3) 取 $b=i$ 给 $T(i)\le V(i)+i$，故 $C(i,t)\ge T(i)$。对保留的参数允许
$$
 \min L_-\le P_-\le B_*-\min L_+ . \tag{5}
$$
两端分别取最小值会扩大允许区间，仍覆盖所有真实路径。第一方向为正或负的两种情况都纳入。程序中对 $y_0$ 递增时，把第二式右边对 $l\le y_0$ 的最大值逐次更新。

#### 4. 相邻内点的高度变化

把每个保留状态写成
$$
 (i,p_x,p_w,a_x,a_w;\lambda,\rho) .
$$
其中 $i$ 是活动柱的 $F$ 盘数，$p_x,p_w$ 分别为 $X,W$ 在各自另一方向动过的盘数。$a_x,a_w$ 为两柱各自的静止盘数，包含 $w$ 上的虚拟盘。$\lambda,\rho$ 为 (5) 的两端。具体地，若 $U=X$，则
$$
 (p_x,p_w,a_x,a_w)=(p,q,\alpha-p,\beta-q),
$$
若 $U=W$ 则交换相应分量。

取两个相邻内点，后一状态的参数加撇号。两点间的旧盘费用至少为
$$
 \tau(i,i')=\max(i+i'-1,V(i),V(i')). \tag{6}
$$
两次避开的活动柱不同。正放时原活动柱上的 $i$ 枚要做疏散，倒放时后一柱上的 $i'$ 枚也要做疏散。此外，前者每枚都要走一步离开原柱，后者每枚都要走一步抵达最后所在柱。只有从原柱直接去后一柱且在两点间只走一步的盘，其首步和末步才会重合。这样的盘至多一枚。

$a_x$ 随时间不减，因为它数的是已经永久停在 $x$ 上的盘。$a_w$ 不增，因为它数的是始终停在 $w$ 上、尚未离开过该柱的盘。两者变化时还有下列费用。

- 若 $a_x'>a_x$，则至少花 $E(p_x)+E(p_x'+1)$ 步。事实上，第一枚新永久停在 $x$ 的盘到达以前，原来 $p_x$ 枚以后还要动的盘必须都已离开 $x$，否则它们会被压住而无法再动。在该盘到达前一瞬，$x$ 上只剩原来的 $a_x$ 枚静止盘。由前一内点到此刻需要至少 $E(p_x)$ 步。自后一内点倒放至此刻，至少 $p_x'+1$ 枚盘离开 $x$，再花至少 $E(p_x'+1)$ 步。两部分时间不重叠。
- 若 $a_w'<a_w$，则倒放时间，对 $w$ 重复同一论证，至少花 $E(p_w+1)+E(p_w')$ 步。

#### 5. 递推和整数证书

首个内点的每个状态，前段费用下界取 $\lambda$。设上一内点保留状态的当前前段下界为 $c$。给下一内点任一状态算三个候选值，空集取正无穷。

1. 在 $a_x=a_x',a_w=a_w'$ 的上一层状态中，取 $c+\tau(i,i')$ 的最小值。
2. 在上一层全部状态中，取 $c+\max(\tau(i,i'),E(p_x)+E(p_x'+1))$ 的最小值。
3. 在上一层全部状态中，取 $c+\max(\tau(i,i'),E(p_w+1)+E(p_w'))$ 的最小值。

取三者中的最小值，再与下一状态的 $\lambda'$ 取最大值。结果若超过 $\rho'$，则删除这个状态。第二、三项刻意不要求高度实际变化，这只会使递推值更小。由第 4 节，每条真实路径至少满足其中一类转移的限制，所以按层归纳，任何真实路径在每层的状态都能保留，且累计费用不小于该层的递推值。

[整数核查程序](research/next32/check_zero_all.py)按上述定义逐项计算。第一项只需为每组 $(a_x,a_w,i)$ 保存最小值，第二、三项只需分别为 $(i,p_x)$、$(i,p_w)$ 保存最小值。其余未用参数无需加入转移键。运行以下命令即可复核。

~~~powershell
python -B research/next32/check_zero_all.py
~~~

| $s$ | $N$ | $B_*$ | 首层状态条数 | 首个全空层 | 所需内点数 $m_s$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 55 | 225 | 0 | 1 | 3 |
| 3 | 56 | 241 | 0 | 1 | 3 |
| 3 | 57 | 239 | 0 | 1 | 3 |
| 3 | 58 | 255 | 0 | 1 | 3 |
| 4 | 54 | 233 | 0 | 1 | 11 |
| 4 | 55 | 249 | 1150 | 7 | 11 |
| 4 | 56 | 265 | 7554 | 9 | 11 |
| 4 | 57 | 263 | 466 | 6 | 11 |
| 4 | 58 | 279 | 4526 | 8 | 11 |
| 5 | 53 | 233 | 1080 | 7 | 27 |
| 5 | 54 | 249 | 7738 | 10 | 27 |
| 5 | 55 | 265 | 22716 | 14 | 27 |
| 5 | 56 | 281 | 43192 | 19 | 27 |
| 5 | 57 | 279 | 16950 | 11 | 27 |
| 5 | 58 | 295 | 34402 | 14 | 27 |

每一行都在必需的内点数以内已无状态。因此 (2) 不可能，得到 (1)，从而排除所有零覆盖反例。$\square$

### A42. 十次及以上覆盖，疏散至 64 盘

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/many-64.md)在任意子区间上使用最小塔高，核验全部 299 个叶子。结合 A38–A40，五柱各分支已覆盖 $n\le61$。

#### 1. 选取覆盖切点

沿用[八次及以上覆盖初稿](research/next32/many-56.md)的记号。五柱最短疏散有 $n=k+1+r$ 枚盘，最先永久落好一根允许柱底盘的动作发生于 $H$，所在柱为 $x$。截至 $H$ 的费用为 $P\ge1+V_5(k)\ge16k-368$。此后 $k$ 枚旧盘和 $r$ 枚新盘的步数分别为 $Q,L$。四根外柱为 $A,B,y,z$，新盘在 $y,z$ 上较早的末用时刻为 $T$。从第一步新盘动作扫描至 $T$（含），每次用齐四根外柱就完成一次覆盖，并将完成动作兼作下一段首步，得到 $b$ 个完成时刻 $t_i$。

**命题。** 若 $n\le64,\ b\ge10$，则 $P+Q+L\ge32n-1249$。

记 $d=20-r,\ \Delta=L-32r+480$。有 $k\le43+d$，只须证明
$$
 16k-Q-369\le\Delta. \tag{1}
$$
四柱下界 $V_4(r)\ge\max(16r-160,32r-480)$ 给 $\Delta\ge\max(16d,0)$。另在四柱路径中插入一枚最小盘，按每个非尾块及尾段各至多一步计，得 $\Delta\ge30-b$。

取 $s=\min(b,15)$。用 $t_0=H$，$t_1,\ldots,t_s$ 为前 $s$ 个覆盖切点，$t_{s+1}$ 在 $b=s$ 时取终点，在 $b>s$ 时取第 16 个覆盖切点。切点均取新盘动作完成时的状态。记 $Q_0$ 为 $H$ 后至 $t_{s+1}$ 的旧盘总费用，$J$ 为其中走至多十五步的旧盘集。对每枚 $J$ 盘，记 $x_i$ 为 $t_i$ 时在 $x$ 的指示量，$p_i$ 为从 $H$ 至 $t_i$ 的累计步数，$m_i=p_i-p_{i-1}$，$q=p_{s+1}$。初始 $x_0=p_0=0$。令
$$
 \Omega=\sum_{J}(16-q),\qquad 16k-Q_0\le\Omega.
$$

#### 2. 在子区间内再次选取最小塔高

若 $m_i=0$，则 $x_{i-1}=x_i=1$。覆盖段内停在外柱会妨碍新盘。若最后一个区间通向终点，在 $t_b$ 时的外盘也必须让路或腾空原柱。若 $x_{i-1}=x_i=1$，则 $m_i\ne1$。

[前一段稿第 2 节](research/next/trajectories.md)的最小塔高引理可以反复使用。对任意 $1\le a<t\le s+1$，在 $[t_a,t_t]$ 中选取 $x$ 上 $J$ 盘数量最少的状态，取包含该状态的一个区间 $[t_j,t_{j+1}]$，其中 $a\le j<t$。对所有 $J$ 盘同时成立
$$
 m_{j+1}=0\quad\Longrightarrow\quad
 x_a=x_t=1,\quad p_a=p_t . \tag{2}
$$
确实，间隔内静止的盘必在 $x$，而最小时的整个盘堆在所考察区间内一直留在底部。该区间只需考虑旧盘投影，较大盘的支撑不影响合法性。

先在下标区间 $[1,s+1]$ 应用 (2)。若某一分支尚未闭合，可在 $[1,j]$ 或 $[j+1,s+1]$ 内重复。一般地，每次把被选的 $[a,t]$ 替换为 $[a,j]$ 和 $[j+1,t]$。证书中三元组 $a:j:t$ 表示这次选择。不同分支可选不同的子区间，但在同一节点选定 $[a,t]$ 后，必须包含所有 $a\le j<t$ 的分支。

#### 3. 逐盘加权

每个证书叶子给一组非负有理权重。下表每行是一枚盘的贡献，和对全部 $J$ 盘求取。区段下标为 $1\le i\le s+1$，$v_+=\max(0,v)$。

| 权重列名 | 贡献 | 总上限 |
|---|---|---:|
| `n` | 1 | $k$ |
| `xi.2`、`xi.4`、`xi.8`、`xi.16` | $x_i(h-p_i)_+$，依次取 $h=2,4,8,16$ | 3、21、97、369 |
| `xi.3` | $x_i[p_i\le3]$ | 9 |
| `xi.t` | $x_i[p_i=2]$ | 6 |
| `ui` | $[x_{i-1}=1,x_i=0,m_i=1]$，$i\ge2$ | 2 |
| `wi` | $[x_{i-1}=0,x_i=1,m_i=1]$，$i\ge2$ | 2 |
| `ci` | $[x_{i-1}=x_i=0,m_i=1]$ | 4 |

列名中的 $i$ 实际换成数字。例如 `x3.8` 是第三切点的八步正部，`x3.t` 是此时在 $x$、从 $H$ 算恰走两步的指示量。逆放至 $H$ 给完整五柱疏散，故可用 A6 的恰两步盘数。这些上限与[前一段稿第 3 节](research/next/trajectories.md)的证明相同。最后一个观察时刻无论取终点还是第 16 个覆盖切点，都只有两根可用外柱，外柱间直达统一按至多四枚处理。

对 $s\le14$，记第 $i$ 个 `ci` 列总和为 $I_i$，置
$$
 Z=\sum_{i=1}^s(I_i-2)_+,\qquad B=86-5s .
$$
由[前一段稿第 3–4 节](research/next/trajectories.md)的短块插入构造，$I_i=3,4$ 时相应块至多有 2、1 步。插入三枚最小盘时，逐块转移的费用为至多 $5(s+2)$，改动第 $i,i+1$ 次转移可至少节省 $(I_i-2)_+$。同奇偶下标的转移对互不重叠，取两种奇偶中节省较多的一种，代入 $V_4(r+3)\ge32(r+3)-480$，得到
$$
 \Delta\ge B+Z/2. \tag{3}
$$
这里不使用最后一列 $I_{s+1}$ 的节省。

#### 4. 有限验证的内容

[权重文件](research/next32/many_flow_weights.txt)每行依次写 $s$、逗号分隔的分裂三元组、各非零权重的整数分子。统一分母为 $10^7$。记权重向量为 $\lambda$，盘数列权重为 $\alpha$，外柱间直达列权重为 $\gamma_i$，其余未列出的权重视作零。设 $A(\tau)$ 为第 3 节各列对单盘轨迹 $\tau$ 的贡献。程序首先验证
$$
 \lambda\cdot A(\tau)\ge16-q \tag{4}
$$
对所有满足第 2 节条件和本行分裂的轨迹成立。

具体地，在第 $i$ 层以 $(x_i,p_i)$ 为状态。初态 $(0,0)$ 收取盘数权重 $\alpha$。普通边连接相邻层，允许 $0\le p_{i-1}\le p_i\le15$，满足第 2 节开头的两条规则。经过一条普通边时加上本层的表中各项费用。对每个分裂 $a:j:t$，去掉第 $j$ 层到第 $j+1$ 层的零步边，并添加从第 $a$ 层 $(1,p)$ 到第 $t$ 层 $(1,p)$ 的边，表示期间始终静止于 $x$。费用为被跨过的第 $a+1,\ldots,t$ 层的全部在柱贡献。

真实轨迹均可表示。对一个分裂，若 $m_{j+1}=0$，按 (2) 可以直接跨过整个区间。否则保留第 $j$ 层至第 $j+1$ 层的普通边，分别处理左右子区间。这一归纳也说明不会漏计跨过的切点。按层取每个状态的最小费用，检查两个终态的每个 $q=1,\ldots,15$ 均满足 (4)。程序把步差至少二的边合并为前缀最小值，因为它们只收取相同的到达费用。费用均非负，超过 17 的值可截至 17 而不影响所检查的下界。

令 $C(K)$ 为权重乘以第 3 节各上限之和再减去 369，盘数上限暂取 $K$。当 $s\le14$，再从 $C(K)$ 中扣掉
$$
 2\sum_{i=1}^s \min(\gamma_i,2/5).
$$
这是因为对于每列
$$
 \gamma_i I_i\le4\gamma_i-2\min(\gamma_i,2/5)+(2/5)(I_i-2)_+ .
$$
将 (4) 对实际盘相加，$s\le14$ 时有 $\Omega-369\le C(k)+(2/5)Z$，$s=15$ 时有 $\Omega-369\le C(k)$。每个叶子分别检验下表的严格上界。

| $s$ | 叶数 | 最大深度 | 所取 $K$ | $C(K)$ 的最大值 | 严格小于 |
|---:|---:|---:|---:|---:|---:|
|10|10|1|$43+36/16$|$689542557/20000000$|37|
|11|11|1|$43+31/16$|$4708351177/160000000$|32|
|12|12|1|$43+26/16$|$2024460699/80000000$|27|
|13|24|2|$43+21/16$|$3336751947/160000000$|22|
|14|37|2|$43+16/16$|$6700427/400000$|17|
|15|205|5|$43$|$158882377/10000000$|16|

此外，前五行 $\alpha\le16/5$。最后一行 $\alpha\le16$，且 $C(44)<17$。核验命令为 `python -B research/next32/check_many_flow.py`。该程序还验证了分裂树在每个节点涵盖所有子分支。寻找权重时使用 NumPy 和 SciPy 的浮点线性规划。随附核验器仅用 Python 标准库，全部数值比较都用整数或有理数，不假设权重最优。

#### 5. 推出总费用

**$10\le b=s\le14$。** 令 $\eta=\alpha/16\le1/5$。用 $k\le43+d$ 和第 4 节的界，
$$
\begin{aligned}
 \Omega-369
 &\le C(43+B/16)+\alpha(d-B/16)+(2/5)Z\\
 &<1+(1-\eta)B+16\eta d+(2/5)Z\\
 &\le1+(1-\eta)(B+Z/2)+\eta\cdot16d\le1+\Delta .
\end{aligned}
$$
末步用 (3) 与 $\Delta\ge16d$。此时 $Q=Q_0$，由整数性得 (1)。

**$b\ge15$。** 若 $d\ge1$，则
$$
 \Omega-369\le C(44)+\alpha(d-1)<17+16(d-1)=16d+1 .
$$
用 $Q\ge Q_0$ 及 $\Delta\ge16d$ 即可。若 $d\le0$，有 $\Omega-369\le C(43)<16$，故 $16k-Q_0-369\le15$。

若全部 $k$ 枚旧盘曾在某个切点同时位于 $x$，逆放至 $H$ 即给 $Q\ge16k-369$。否则每个切点都有外盘。对 $t_{16},\ldots,t_b$（若有），各自以后的一个覆盖段或最后的尾段均至少要动一次旧盘。这些费用互不重叠，而且均在 $Q_0$ 之外，故 $Q-Q_0\ge b-15$。于是
$$
 16k-Q-369\le15-(b-15)=30-b\le\Delta .
$$
至此全部情形都满足 (1)。$\square$

### A43. 三至九次覆盖加强至疏散 62 盘

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/middle-62.md)补上 A38 在 $n=62$ 的剩余情形。

#### 1. 旧权重还缺哪些情形

考虑 $V_5(n)\ge32n-1249$ 的最少盘数反例，限于 $n\le62$，再取最短路径。各盘至多移动 31 步。沿用前稿的分解 $n=k+r+1,\ M=P+Q+L,\ P\ge16k-368$，其中 $r$ 为新盘数、$k$ 为旧盘数。只需证
$$
 16k-Q-369\le\Delta,\qquad \Delta=L-32r+480 .
$$
本稿限于覆盖数 $3\le b\le9$。沿用前稿第 4 节的边界盘数 $r_*$、预算 $B_*$、第 5 节的权重。设该行原先的有理上界为 $U$，盘数系数为 $c$。把 $k\le60-r$ 改为 $k\le61-r$ 后，直接检验 $U+c<B_*+1$。84 行中有 5 行不满足，分别为
$$
 (b,r_*,j)=(3,14,1),(3,14,2),(3,15,1),(3,15,2),(7,17,1) .
$$
程序对 $b=3$ 两侧各三个 $j$ 统一处理。左侧缩到 $r\le13$ 用 $U+2c<B_*+17$，右侧缩到 $r\ge16$ 用原界。对 $b=7,r_*=17,j=1$ 也将左侧缩到 $r\le16$。因为 $0\le c\le16$，超出这些新边界的盘数变化仍按前稿第 4 节处理。只剩三种情况
$$
 (b,r)=(3,14),(3,15),(7,17),\qquad
 k\le47,46,44\text{（依次）} . \tag{1}
$$
最后一种只须考虑 $j=1$。

#### 2. 三次覆盖时的分块和节省

在每次覆盖完成动作之前切开，直到允许外柱 $y$ 较早的末用时刻 $T$（含当步），得到四个非尾块。后面另有尾段。第一块长度分为 $1$–$2$、$3$–$4$、$\ge5$，其后三块各分为 $1$–$2$、$3$、$\ge4$。用各档下端表示类型。称无上界的档为长档。给每块一个启动上限，表示此前从未移动的盘在本块内首次移动的枚数上界。各档长度上限为 $2,3,4,\infty$ 时，启动上限分别是 $2,2,3,6$。理由是单看这些盘，在至多三柱上启动第 $d$ 枚，至少要 $2^{d-1}$ 步。若 $d\ge7$，还要先做六盘整塔转移，最小盘至少动 32 次。

**排除部分长度档。** 若 $T$ 后没有盘首次移动，则四块启动上限和至少为 $r\ge14$。若有，按[两次覆盖稿第 2 节式 (2)](research/next32/two-56.md)，最终在 $z$ 的盘数至多六，故至少八盘在 $y$。只保留终落 $y$ 的盘，则四块中完成八盘或更多的整塔转移。正放和倒放均需在前三块内启动全部这些盘。若还有一枚在最后一块才启动，该块不用的柱既非起柱又非终柱，且不能有保留盘停在该柱。只看新启动的 $h>0$ 枚和已启动的 $j'$ 枚，就得到所引式 (2) 的三柱计数，$h+j'\le6$，矛盾。倒放时逐盘移动次数不变。

因此至少有一块在长档。否则启动上限和最多九，且四块的总步数至多十三，连四柱八盘转移所需的 33 步也达不到。若四块启动上限和不超过十三，且前三块或后三块之和不超过七，也可排除。按上述规则，$3^4=81$ 种类型中需检查 49 种。这里没有假定所有新盘在 $T$ 时已经到达终柱。

**四柱费用。** 记插入 $d=3$ 或 $6$ 盘时，五次整塔转移的节省为至少 $S_d$。采用[三盘插入规则](research/next/trajectories.md)和[六盘节省表](research/next/virtual-six.md)的单块与相邻两块下界，各按长度上端取最小值。长档统一取零，包含长档的相邻块不合算节省。单块涉及两个相邻转移，相邻两块涉及三个。对前 $i$ 块能保证的节省，取以下可用项的最大值。

- 前 $i-1$ 块的节省。
- 前 $i-2$ 块的节省加第 $i$ 块的单块节省。
- 当 $d=6$ 且 $i\ge2$ 时，前 $i-3$ 块的节省加最后两块合用的节省。

非正下标取零。每项用到的转移编号不重叠，故可实际执行。代入 $V_4(r+3)\ge16(r+3)-160$ 和 $V_4(r+6)\ge32(r+6)-480$，得到预算
$$
 \Delta\ge B=
 \begin{cases}
 \max(119+S_3,107+S_6),&r=14,\\
 107+S_6,&r=15 .
 \end{cases} \tag{2}
$$
对 (1) 中 $b=7$ 的情形，只插入一盘，得 $\Delta\ge16(20-17+1)-9=55$，取 $B=55$。

#### 3. 区分切点的两根空闲外柱

保留 $H$ 后至多走十五步的旧盘组成 $J$。在 $H=t_0$、各覆盖完成动作刚结束时 $t_i$、终点 $t_{b+1}$ 观察。每个中间观察是下一块的首步。状态 $x$ 表示在固定底盘上方，$w$ 表示在该块不用的外柱，$f$ 表示在首步避开的另一外柱。若该块仅一步，任选一个未用柱为 $w$。终点改为 $x,o$，后者合并 $y,z$。记 $p_i$ 为自 $H$ 至观察 $i$ 的累计步数，$m_i=p_i-p_{i-1}$。除两端均在 $x$ 外每段必动，两端均在 $x$ 不能只动一次。初态不在 $x$，因为 $H$ 是永久底盘落下的时刻。

以下是程序的计数列。均对 $J$ 求和，冒号前再加区段末端编号 $i$。令 $m=m_i$，记
$$
 g_a(m)=(a-m)_+\quad(a=2,4),\qquad
 g_3(m)=[m\le3],\qquad g_{-2}(m)=[m=2].
$$

| 列 | 单盘贡献 | 上限 |
|---|---|---:|
| 全局 $\texttt{n}$ | 1 | (1) 的 $k$ 上限 |
| $\texttt{X:}a$ | 末端在 $x$ 时取 $(a-p_i)_+$，$a=2,8,16$ | 3、97、369 |
| $\texttt{L:}u\texttt{:}a$ 或 $\texttt{R:}u\texttt{:}a$ | 左端或右端在 $u=w,f$ 时取 $g_a(m)$，$a=2,3,4$ | 3、9、21 |
| $u\texttt{:}v\texttt{:}a$ | 指定两端各一个单柱，至少一端在外，取 $g_a(m)$，$a=2,4,-2$ | 1、9、3 |
| $\texttt{x:o:2}$ | 末段从 $x$ 直达 $o$ | 2 |
| $\texttt{in:}a$ | 从 $w,f$ 之一到 $x$，取 $g_a(m)$，$a=4,-2$ | 16、5 |
| $\texttt{early:}v$ | 首段一步到达指定 $v=w,f$ | 首块至少三步时 1，否则 2 |
| $\texttt{early2}$ | 首块至少五步时，首段至多两步到达 $w,f$ 之一 | 9 |
| $\texttt{last}$ | 末段外柱间直达 | 末块至少两步时 2，否则 3 |

末端在 $x$ 的盘倒放至 $H$ 给五柱疏散。任一单根外柱在本区段内须对新盘腾空，或在终点清空。从所在的端点向段内看，直到腾空时就是一次疏散。倒放时目标柱在前一块已被用过，因为下一块首步与前一块的动作合用四柱。故外柱的左右端点列用五柱疏散界和三步容量即可。$\texttt{in}$ 列见[前稿第 2 节](research/next32/middle-61.md)，首末段直达见[两次覆盖轨迹稿第 4.2 节](research/next/two-trajectories.md)，首段两步见[一次覆盖稿第 5.2 节](research/next/one-40.md)。

**固定起终柱。** 若两柱不同，任取 $d$ 枚该类盘的投影是整塔转移，费用至少 $2V_5(d-1)+1\ge4d-9$（$d\ge1$）。只看 $m<4$ 的盘得第四行的正部界。直达至多一枚。恰走两步的盘必须经过其余三柱之一。同一中转柱至多一枚，否则较小盘先离开起柱，又必须给较大盘腾出中转柱，先到终柱后就会阻塞较大盘。若两柱实际相同，取中间使用该柱的一次新盘动作。此刻另有一柱也必须空出，前后两段各有疏散下界 $2d-3$，足以给出正部界。此时没有直达。两步盘在该时刻都在中转柱上，仍只剩三根可用柱，每柱最多一枚。

#### 4. 由动作的先后次序再加两列

设 $i\ge2$。若第 $i$ 块长度至少三，前端在 $f$ 的盘要在该块第二步前离开。任何后端外柱都在第二步或之后用过，因为第二、三步用齐本块三柱，而下一块首步用到了本块未用柱。若后端为终点，则 $y,z$ 的末用时刻均不早于 $T$，同样成立。所以 $f$ 到外柱禁止一步到达。

令 $D$ 为 $f$ 到 $x$ 的直达盘数，$U$ 为 $x$ 到外柱的直达盘数。若 $D=1$，该盘到达 $x$ 早于任何可能的 $U$ 盘离开，因而会压住它们。又 $D\le1,U\le2$，故
$$
 \texttt{orient}:\qquad 2D+U\le2.
$$

若块长至少四，记 $F$ 为 $f$ 到外柱恰走两步者的数目，$W$ 为 $w$ 到外柱的直达数。此时目标外柱在第三步或之后仍被使用，故在第二、三步时 $F$ 类均已到达唯一的中转柱且尚未离开，只能停在 $x,w$。在同一中转柱至多有一枚来自 $f$ 的这类盘或 $D$ 盘，因为它们均在第一步移动后留在该柱等待，来自相同原柱的下一枚更大盘不能也落到它上面。

在第二步时，$F,U,W$ 三类均在 $x,w$，各还剩一步直达至多两根外柱，故合计至多四枚。若 $D=1$，没有 $U$ 盘，也没有 $F$ 盘经 $x$，余下各盘都得从 $w$ 直达，故至多两枚。因此
$$
 \texttt{joint}:\qquad 2D+F+U+W\le4.
$$

#### 5. 复核

按[十次及以上覆盖稿第 2、4 节](research/next32/many-64.md)在下标区间上取最小塔高。$b=3$ 时在 $[1,4]$ 取 $j=1,2,3$。$b=7$ 的剩余情形已经在 $[1,8]$ 取 $j=1$，再在 $[2,8]$ 取 $j'=2,\ldots,7$。一行证书先列长度下界串和最后一个分裂下标，再列分母为 $10^6$ 的非零分子。只要实际块长逐项不小于给定下界，对应的列上限和逐盘限制就成立。

核验器从首态出发保留每一层各柱类型和累计费用的最小加权和。枚举段费用从零至剩余步数，按第 3、4 节删去禁止的边。对每个分裂 $[a,t]$ 的下标 $j$，删去 $j$ 到 $j+1$ 的零步边，另加在 $x$ 上从 $a$ 至 $t$ 一直不动的边，并收取跨越的全部切点费用。于是每枚真实盘的轨迹都能表示。每个终态的加权和至少为 $16-p_{b+1}$，由整数核验器逐项检查。

对每个 (1) 的盘数及可行类型和分裂下标，从可用证书中取一行，检查非负权重乘各列上限之和严格小于 $370+B$。共核对 $49\cdot3\cdot2+6=300$ 项。按 $k$ 的上限依次为 $47,46,44$，最小严格余量依次是 $110546,51057,3100997$ 除以 $10^6$。权重用浮点线性规划寻找，验证只用整数和有理数。未选入 $J$ 的盘贡献非正，故
$$
 16k-Q-369\le\sum_{J}(16-p_{b+1})-369<B+1.
$$
左端与 $B$ 都为整数，因此左端不超过 $B\le\Delta$。与第 1 节合并即得结论。$\square$

### A44. 整塔 59 至 63 盘合并

这是我的推断，不是文献里的原话。以下[合并稿](research/next32/五柱至63盘-合并证明.md)及[统一核验器](research/check/verify_63.py)整合 A36–A43 所需分支，仍属计算辅助候选证明。

#### 1. 目标与构造

用 $V_p(n)$ 表示 $n$ 盘从起柱 $A$ 的整塔出发，最后同时清空 $A$ 和另一指定柱 $B$ 的最少步数。由整塔与疏散的恒等式 $d_p(N)=2V_p(N-1)+1$，要证
$$
 d_5(N)=64N-2561\quad(56\le N\le63),
$$
只需在 $55\le n\le62$ 证明 $V_5(n)=32n-1249$。

先将最小 35 盘用五柱整塔转移到一根允许柱，花 351 步，再在另外四柱上疏散 $n-35$ 盘。由 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)和整塔恒等式，在 $20\le t\le27$ 有 $V_4(t)=32t-480$。故总计
$$
 351+32(n-35)-480=32n-1249 .
$$
这是 Frame–Stewart 构造给出的上界。

#### 2. 共同的下界问题

反设有 $n\le62$ 使 $V_5(n)<32n-1249$。取最小的 $n$ 与相应的最短疏散路径。前段稿的 $V_5(n)\ge16n-369$ 保证 $n\ge56$。删去任一盘的动作仍是其余盘的合法疏散。若该盘至少走 32 步，便得到更小的反例，所以每盘至多走 31 步。

取最早有允许柱的终态底盘永久落位的动作 $H$，设该盘为 $D$，所在柱为 $x$。截至 $H$ 共启动 $k+1$ 盘，除 $D$ 外称为旧盘，尚未启动的 $r=n-1-k$ 盘称为新盘。$P$ 计直到 $H$ 当步的总费用，$Q,L$ 计其后旧盘和新盘的步数，$a$ 是 $H$ 刚结束时在 $A$ 的旧盘数。第 $k+1$ 枚盘首次移动前，上方 $k$ 盘已完成一次疏散。该动作后 $a$ 枚盘又要各至少一步回到 $A$。因此
$$
 P\ge1+V_5(k)+a\ge16k-368+a.
$$
新盘比 $D$ 大，此后只能用四根外柱 $A,B,y,z$。将 $y,z$ 按新盘在其上末次使用的时间排序，较早者记为 $y$，该时间记为 $T$，未用则取 $H$。从首步新盘动作扫到 $T$，每次用齐四柱记一次覆盖，完成动作同时是下一次累计的首步，次数记为 $b$。相邻新盘动作不能用相同无序柱对，否则是同一盘往返，可以一起删去而不影响更小的旧盘动作。

#### 3. 按覆盖数合并

- **$b=0,1$。** 由[零覆盖](research/next32/zero-62.md)及[一次覆盖](research/next32/one-62.md)，$Q+a+L\ge8k+24r-361$。故 $P+Q+L\ge24n-753$。该式比目标多 $496-8n\ge0$。
- **$b=2$。** 由[两次覆盖加强稿](research/next32/two-62.md)，$8k-Q-(L-16r+160)\le201-8r$。移项即 $Q+L\ge8k+24r-361$，上式仍成立。
- **$3\le b\le9$。** [三至九次覆盖稿](research/next32/middle-62.md)以[上一版](research/next32/middle-61.md)的 84 行有理证书为基础，增加 34 行，处理三次和七次覆盖时留下的情况，给出 $16k-Q-369\le L-32r+480$。
- **$b\ge10$。** [十次及以上覆盖稿](research/next32/many-64.md)在子区间递归取最小塔高。对前十五次覆盖之后的部分，每次另计至少一步，或直接由某时刻全部旧盘齐聚 $x$ 得出下界。其 299 个叶子的证书给出同一个不等式，适用至 $n=64$。

最后两类均有 $P+Q+L\ge16k-368+16k-369+32r-480=32n-1249$。所以不存在所设反例。结合上界和前段结论，得到整塔至 63 盘的候选证明。$\square$

| 整塔盘数 $N$ | 疏散步数 $V_5(N-1)$ | 整塔步数 $d_5(N)$ |
|---:|---:|---:|
| 56 | 511 | 1023 |
| 57 | 543 | 1087 |
| 58 | 575 | 1151 |
| 59 | 607 | 1215 |
| 60 | 639 | 1279 |
| 61 | 671 | 1343 |
| 62 | 703 | 1407 |
| 63 | 735 | 1471 |

#### 4. 如何复算

在仓库根目录运行[合并核验器](research/check/verify_63.py)，只需 Python 标准库。

~~~sh
python -B research/check/verify_63.py
~~~

该程序调用前段稿和本稿所需的各个有限核验器，复算 Frame–Stewart 递推、上界构造与各分支最后的代数合并。它不检查文字中对所有合法路径的分类和计数引理。后两项仍须独立审读。尤其不能从本稿推出斜率 32 的无条件全局界或任意盘数的五柱猜想。

### A45. 一次覆盖分支取消盘数上限

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/one-all.md)将 A41 的高度递推用在首块，另倒推中块。

#### 1. 假设和记号

沿用[一次覆盖至 62 盘](research/next32/one-62.md)的分块。该稿已排除 $n\le62$，故可设 $n\ge63$。每盘至多走三十一步。起柱为 $A$，另一根禁柱为 $B$。令 $H:u_0\to x$ 是第一根允许柱固定底盘的时刻，底盘为 $D$。截至 $H$，除 $D$ 外已启动的盘有 $k$ 枚，称旧盘，另有 $r=n-1-k$ 枚未启动的新盘。令 $P$ 为截至 $H$ 的费用，$Q,L$ 分别是此后旧盘和新盘的费用。令 $a_0$ 为 $H$ 后一瞬在 $A$ 的旧盘数。由前段下界和最小性，$P\ge32k-1248+16(55-k)_++a_0$，故只须
$$
 Q+a_0+L\ge31+32r-16(55-k)_+. \tag{1}
$$
若 $k>55$，在 $H$ 后任取 55 枚旧盘，只计它们的步数及回源费。把所取数量和费用仍记为 $k,Q,a_0$，(1) 的右侧不变。

新盘只能用 $A,B,y,z$。按新盘最后使用时刻的先后命名 $y,z$，较早时刻为 $T$。设截至 $T$ 只有一次完整覆盖，完成动作为 $C$。只看新盘动作，首块在 $C$ 以前，共 $u$ 步，中块从 $C$ 含该步至 $T$ 含该步，共 $d$ 步，尾块在 $T$ 以后。三个块各有一根未用柱，依次记为 $a,p,y$。新盘相邻两步的无序柱对不能相同，否则它们是同一枚盘往返，删去后不妨碍穿插的较小旧盘动作，与最短性矛盾。故每块内相邻两步避开的活动柱不同。

按最终位于 $y,z$ 的不同，将新盘分为 $S,E$ 两批，枚数为 $s,e$，各自费用为 $L_S,L_E$。记尾块才首次启动的盘数为 $h$，它们都属于 $E$，$j=e-h$。由一次覆盖前稿第 2–4 节，
$$
 s\le5,\quad r=s+e\le10,\quad L_S\ge2^s-1 .
$$
在 $C$ 切分，前稿式 (1) 给出 $Q\ge8k-181$。若 $r\le7$，则 $k=55$，已有 $Q\ge259$，足以推出 (1)。

#### 2. 剩下的三种新盘数量

从此 $8\le r\le10$，$62-r\le k\le55$。列出两个指标，第一是新盘总步数的下界 $l_r$，第二是前两块合计必须达到的步数。

| $r$ | $l_r$ | $u+d$ 至少 |
|---:|---:|---:|
| 8 | 23 | 23 |
| 9 | 39 | 11 |
| 10 | 60 | 18 |

该表只在尚未满足 (1) 的情形使用，理由如下。

**尾块不再启动新盘时。** 即 $h=0$。若 $p=A$，中块不能启动任何盘，至多启动六枚，故 $p\ne A$。记 $t$ 为中块始终停在 $p$ 上的新盘数。按前稿式 (3)，$r-6\le t\le5$。这 $t$ 枚在首块已完成一次三柱整塔转移。其余盘在前两块经换柱拼接后，要从整塔启动全部 $r-t$ 枚。因此
$$
 u+d\ge2^t-1+2^{r-t-1} .
$$
对 $r=8,9,10$，右边最小值依次为 $23,31,47$，均满足第三列。$r=9,10$ 时前稿第 4.2 节还分别给出 $L\ge39,62$。

**尾块另有新启动盘时。** 即 $h>0$。由前稿式 (2)，$e\le6$，且
$$
 L_E\ge\Phi_4(j)+(2^h-1)2^j .
$$
$\Phi_4$ 为四柱整塔转移费用。所有 $S$ 盘动作及 $E$ 中较小 $j$ 枚的首步均在前两块内，故 $u+d\ge2^s-1+j$。

- 若 $r=8$，$s=2,3,4$ 时 $e=6,5,4$，按前稿第 4.1 节表格分别有 $L_E\ge45,25,13$。$s=5$ 时单是第一批就有 $L_S\ge31$。故均有 $L\ge28$。结合 $Q\ge8k-181$，对 $k=54,55$ 均已满足 (1)，此情形不入表。
- 若 $r=9$，前稿第 4.1 节给 $L\ge40$。$s\ge4$ 时 $u+d\ge15$。若 $s=3$ 则 $e=6$，$j\ge3$。当 $j=3$ 时 $h=3$，$L\ge7+61=68$，结合 $Q\ge8k-181$ 已满足 (1)。其余情况 $j\ge4$，故 $u+d\ge11$。
- 若 $r=10$，前稿第 4.1 节给 $L\ge60$。$s=5$ 时 $u+d\ge31$。$s=4$ 时 $e=6,j\ge3$，故 $u+d\ge18$。

设 (1) 不成立。由上表有
$$
 Q+a_0\le B:=31+32r-16(55-k)-l_r-1 . \tag{2}
$$

#### 3. 中块倒推

记 $V(t)=\max(t,2t-3,4t-21,8t-97,16t-369)$。中块每个新盘动作结束时取一次观察。旧盘只能在 $x,p$ 和当次避开的另一根外柱上，数量依次记为 $g,w,i$，故 $g+w+i=k$。

以该次观察为界，旧盘此前的步数加上 $a_0$ 至少是 $V(g)+V(w)+V(i)$。这是因为 $x$ 上的盘倒放到 $H$ 时避开 $x,u_0$，其余两组倒放到各自上次被新盘使用的时刻，也都做过疏散。上次使用一定存在，因为到 $C$ 时已用齐四柱。此后的步数至少为 $V(w)+V(i)$，因这两根外柱要再次被新盘使用或在终点清空。故观察之后的旧盘费用在下列区间内，
$$
 V(w)+V(i)\ \le\ \text{后续费用}\ \le\ B-V(g)-V(w)-V(i). \tag{3}
$$
若前后两次相邻观察的活动柱盘数为 $i,i'$，则两点间至少花
$$
 \tau(i,i')=\max(i+i'-1,V(i),V(i'))
$$
步。两次空闲的活动柱不同，故原柱所有盘都要离开，后一柱所有盘都要到达，只有两点间直接走一步、起终柱恰好是这两根柱的盘可能重计，至多一枚。两个疏散界分别由正放和倒放得到。

从 $T$ 倒推。最后一步取 (3) 的左端，若超过右端就删去。对每个 $i$ 只保留最小值，记为 $b_1(i)$。从中块末尾数第 $t+1$ 个观察时，对所有可能的 $(g,w,i)$ 取
$$
 \max\{V(w)+V(i),\ \min_{i'}(b_t(i')+\tau(i,i'))\}.
$$
超过 (3) 右端的删去，按 $i$ 再取最小值得 $b_{t+1}(i)$。空集的最小值记为正无穷。按观察次数归纳，实际中块长度为 $d$ 时，$b_d=\min_i b_d(i)$ 必有限，且从 $C$ 之后至终点的旧盘费用至少为 $b_d$。因此从 $H$ 到 $C$ 的旧盘费用加 $a_0$ 至多 $B-b_d$。

#### 4. 把 $C$ 作为首块推导的末端

现在只看从 $H$ 到 $C$ 的旧盘动作。首块的三根活动柱中不含 $a$，而 $C$ 必用 $a$。如果 $u\ge5$，取首块第 3 至第 $u-2$ 步为内点，共 $u-4$ 个。相邻内点避开的活动柱不同，每个内点两侧各另有至少两个新盘动作。

在每个内点，将旧盘按位于 $x,a$ 和当次避开的活动柱分为 $X,W,F$。这里 $W$ 组所在的柱为 $a$。采用[零覆盖统一界](research/next32/zero-all.md)第 3–5 节的递推，设 $N=k$，上限为 $B-b_d$，不补虚拟盘。说明适用条件如下。

- $X$ 的疏散方向仍是倒放至 $H$。$W$ 的疏散方向为正放至 $C$，该步恰好要求 $a$ 和另一外柱同时腾空。$X$ 组的另一方向只看到 $C$，所以其中只走一步者也只能去两根外柱，仍不超过两枚。$W$ 组的另一方向倒放至 $H$，计回源费后，费用为一的盘只能来自除 $A,x,a$ 以外的两柱。
- 中间柱在相邻动作必须腾空。在相邻动作时不在本组所在柱的盘，若位于对面柱就必须在该方向末端腾空，否则下一步新盘动作就会用到它所在的活动柱。这正是所引稿式 (3) 的条件。
- $X$ 的静止盘指从内点直到 $C$ 未动的盘，$W$ 的静止盘指从 $H$ 到内点未动的盘。若两组都没有静止盘，记 $|X|=g,|W|=w,|F|=i$。在 $X,W$ 各自的疏散方向分别有 $4g-21,4w-21$ 的下界，另一方向每盘都动过，故由最大盘首动前的疏散分别至少花 $4g-24,4w-24$ 步。$F$ 两侧合计至少 $8i-42$ 步。合计 $8k-132>B$，其中最后一步代入 (2) 的九组 $r,k$ 即可。故总有最小静止盘。
- 由此所引稿的四柱限制、合塔估计、相邻内点的高度变化均原样成立。正放末端为 $C$ 时，选入合塔的任意真实旧盘也避开 $C$ 两端，倒放末端的 $x,u_0$ 条件则完全不变。

因此对预算 $B-b_d$，若高度递推第一次无状态出现在第 $m$ 层，则 $u-4<m$，即
$$
 u\le m+3.
$$
$u\le4$ 时这一结论也自动成立。

#### 5. 核查和合并

[核查程序](research/next32/check_one_all.py)调用[高度递推](research/next32/check_zero_all.py)的整数函数。下表各序列从 $d=1$ 开始依次对应所有还可能的 $d$，再多一层时中块递推已空。第三列是 (2) 的费用上限。第五列为各 $d$ 对应的 $u$ 上界。

| $r$ | $k$ | $B$ | $b_d$ 下界序列 | $u$ 上界序列 | $u+d$ 上界 |
|---:|---:|---:|---|---|---:|
| 8 | 54 | 247 | 空 | 空 | 无状态 |
| 8 | 55 | 263 | 42,59,78 | 4,4,4 | 7 |
| 9 | 53 | 247 | 34,51,68 | 4,4,4 | 7 |
| 9 | 54 | 263 | 34,49,62,76 | 4,4,4,4 | 8 |
| 9 | 55 | 279 | 34,49,59,69,82 | 9,4,4,4,4 | 10 |
| 10 | 52 | 242 | 30,46,61,77 | 4,4,4,4 | 8 |
| 10 | 53 | 258 | 30,45,56,67,82 | 8,4,4,4,4 | 9 |
| 10 | 54 | 274 | 30,45,54,61,69,80 | 11,4,4,4,4,4 | 12 |
| 10 | 55 | 290 | 30,45,54,58,62,68,76,87 | 14,9,4,4,4,4,4,4 | 15 |

运行下列命令即可独立核算。

~~~powershell
python -B research/next32/check_one_all.py
~~~

对于 $r=8,9,10$，两块的步数合计分别至多 $7,10,15$，全都小于第 2 节所需的 $23,11,18$。矛盾。故 (1) 成立，排除一次覆盖的全部最少盘数反例。$\square$

### A46. 三次覆盖的长块与五至九次覆盖的子区间递推

这是我的推断，不是文献里的原话。先记[三个长度条件](research/next32/three-length.md)，再给出[五至九次覆盖稿](research/next32/middle-64.md)的计算辅助候选证明。后者不依赖前者。

#### 1. 结论

沿用[两次覆盖稿](research/next32/two-56.md)第 1–2 节的记号。新盘共 $r$ 枚，从 $A$ 的整塔出发，在四柱 $A,B,y,z$ 中移动，最终只在 $y,z$ 上。两根允许柱中 $y$ 的末用时刻先到，记为 $T$。假设每枚新盘移动至多 31 次。这个假设对斜率 32 的最少盘数反例成立。

在截至 $T$ 的新盘动作中取一段连续的、至多使用三柱的动作。该段以前和该段以后至 $T$ 的步数分别记为 $u,v$。令 $a=\min(u,v)$，$c=\max(u,v)$。有

$$
\begin{array}{c|c|c}
 r & a & \text{必要条件}\\\hline
 \ge14 & \le2 & c\ge17\\
 \ge14 & \le4 & c\ge9\\
 \ge15 & \le4 & c\ge17
\end{array}
$$

特别地，若截至 $T$ 恰有三次完整覆盖，在每次完成动作之前切开，得到四个非尾块。若 $r\ge14$，其中必有至少两个长度不小于 5 的块。否则以最长块为所取段，若它在首尾，则 $a=0,c\le12$，若它在中间，则 $a\le4,c\le8$，均与上表矛盾。

#### 2. 全部新盘已在 $T$ 之前或当步启动

记在所取段前、段内、段后至 $T$ 首次移动的盘数分别为 $m,d,j$。本节假定 $m+d+j=r$。所取段不用的一柱记为 $p$，前 $m$ 枚中在该段全程停在 $p$ 上的有 $t$ 枚。若 $d>0$，则 $p\ne A$，故前段至少包含这 $t$ 枚盘的整塔转移。

$V_4(l)$ 表示四柱疏散费用，$\Phi_4(l)$ 表示四柱整塔转移费用。用四柱定理，启动 $l\ge1$ 枚需要至少 $V_4(l-1)+1$ 步。由此有

| $u$ 的上限 | $m$ 的上限 | $d>0$ 时 $t$ 的上限 | $m+d$ 的上限 |
|---:|---:|---:|---:|
| 2 | 2 | 1 | 7 |
| 4 | 3 | 2 | 8 |
| 8 | 5 | 3 | 9 |
| 16 | 7 | 5 | 11 |

最后一列用到 $d\le6$，且 $d=6$ 时 $m=t$，$d=5$ 时 $m-t\le1$。确实，在三柱内转移六枚整塔要求最小盘至少走 32 步，故不能启动七枚。按[三柱计数](research/next32/two-56.md)第 2 节，直到段内第 $d$ 枚盘首次动作，单看这 $d$ 枚盘至少有 $2^{d-1}$ 个连续同柱对段。其余 $m-t$ 枚更小盘在相邻同柱对段之间必须整塔转移。若 $d=6,m-t\ge1$，最小者此前已走至少一次，此后还要走至少 31 次。若 $d=5,m-t\ge2$，最小者在首个柱对段前已经走至少两次，因为这些盘此时从 $A$ 聚到另一柱，随后至少走 $15\cdot2$ 次。均矛盾。

$v\le2,4,8$ 时分别有 $j\le2,3,5$。当 $v\le16$ 且 $r\ge14$ 时，实际有 $j\le6$。若有七枚启动，由 $V_4(7)+1=17$ 知恰有七枚。第七枚首次动作时，前六枚若同柱，则 $v\ge\Phi_4(6)+1=18$。若分居两柱，这两根柱在段后都曾被这六枚使用，另外两根柱在第七枚首次动作时也被使用。因此段前及段内已启动的 $r-7$ 枚盘在段后都要再动，故
$$
 v\ge V_4(6)+1+(r-7)\ge20 .
$$

将 $m+d$ 与 $j$ 的上界相加。在 $(a,c)$ 分别不超过 $(2,16),(4,8),(4,16)$ 时，按 $u\le v$ 或 $u\ge v$ 分别得到
$$
 r\le\max(7+6,11+2)=13,\quad
 r\le\max(8+5,9+3)=13,\quad
 r\le\max(8+6,11+3)=14 .
$$
这就证明了本节情形的三个结论。

#### 3. 在 $T$ 后还有新盘启动

由[尾块计数](research/next32/two-56.md)第 2 节，终落 $z$ 的新盘至多六枚。故终落 $y$ 的 $S$ 组有 $s\ge r-6$ 枚。只看 $S$，截至 $T$ 是从 $A$ 到 $y$ 的整塔转移。必要时把 $S$ 的投影倒放并交换起终柱名称，使所取段之前至多 $a$ 步，之后至多 $c$ 步。以下假定违反表中某一行，故 $s\ge8$，$a\le4$，$c\le16$。

最大盘必须在所取段中从 $A$ 转到 $y$，因任何一端长度都小于 $V_4(s-1)+1$。因此该段未用柱 $p$ 是辅助柱。停在 $p$ 的 $S$ 盘称为冻结盘，共 $t$ 枚，其余的称为活动盘，共 $k=s-t$ 枚。冻结盘在前段完成整塔转移，故 $t\le2$，若 $a\le2$ 则 $t\le1$。

若 $a\le2$，则 $k\ge7$。删去冻结盘后，前段若使用了 $p$，只能是同一枚盘去而复离，直接缩成一步或零步就能不用 $p$，不增加任何盘的动作数。这样直至最大盘首动以前，至少六枚较小的活动盘已在三柱上完成一次整塔转移，矛盾。

余下两行反设均有 $c\le V_4(s-2)$，因为 $s=8$ 时 $c\le8$，$s\ge9$ 时 $c\le16$。所以次大盘在所取段的起终状态也分别在 $A,y$。若 $k\ge7$，在最大盘第一次离开 $A$ 时，其余活动盘全聚在非 $A$ 柱。次大盘最后到达该柱之后，上方 $k-2$ 枚盘要完成一次三柱转移。反向看最大盘最后到达 $y$ 同理。两次所需的动作在时间上不重叠，最小活动盘至少走 $2\cdot2^{k-3}\ge32$ 步，矛盾。

#### 4. 剩余的八盘情形

只剩 $s=8,k=6,t=2,a\le4,c\le8$。按从小到大记 $S_1,\ldots,S_8$。因 $V_4(3)+1=5$，冻结盘只能从前三枚中选两枚。最小的活动盘记为 $g$，其次是 $S_4,S_5$。前段至少有三步用于冻结盘，故活动盘的前段至多一步，不用 $p$。

从 $y$ 整塔反向看后段至多八步。目标是在只保留活动盘后，用另外三柱达到它们在所取段末端的实际位置，并使 $g$ 的动作数不超过后段实际值。因 $V_4(5)+1=9$，只有 $g,S_4,S_5$ 三枚活动盘可能移动。

若 $S_5$ 不动，至多涉及两枚活动盘。若 $S_4$ 仍在 $y$，直接摆好 $g$ 即可。若 $S_4$ 的终柱不是 $y$，先把 $g$ 放到第三柱，再把 $S_4$ 移到终柱，最后按需移动 $g$。若需要移动 $g$ 两次，说明它最后在 $y$ 或 $S_4$ 的终柱，实际也至少走过两步。

若 $S_5$ 移动，其首动最早在第 $V_4(4)+1=7$ 步，至多余一步。它不可能去 $p$，否则无法再挪走它并让两枚冻结盘回到 $p$。设其首动为 $y\to q$，剩下的一柱为 $z'$。当步前四枚小盘都在 $p,z'$。

- 若 $p$ 上没有活动盘，则 $g,S_4$ 都在 $z'$，$g$ 已至少走两步。可直接在三柱上把这两枚移成 $z'$ 塔，再移动 $S_5$。余下至多一步，若为活动盘的动作，则因终点没有活动盘在 $p$，可以照走。
- 若 $p$ 上有活动盘，则仅余的一步必须将它移走。两枚冻结盘已经在 $p$，该活动盘压在它们上面，只能是 $g$，故 $S_4$ 在 $z'$。$g$ 离开起柱后还要落在两枚冻结盘上，随后离开 $p$，共至少走三次。可以在三柱上先把 $g,S_4$ 移成 $z'$ 塔，再移动 $S_5$，最后按需移动 $g$，它至多走三次。

于是删去冻结盘后，把前段、所取段及倒放回来的替代后段拼接，得到六枚活动盘的三柱整塔转移，且最小盘 $g$ 至多走 31 步，矛盾。三行必要条件均得证。$\square$

#### 五至九次覆盖的计算辅助候选证明

#### 1. 目标

取五柱上一条最短疏散路径，记 $n$ 为疏散盘数，$k$ 为旧盘数，$r=n-k-1$ 为新盘数。最早的永久底盘落位时刻为 $H$，所在柱为 $x$。用 $P$ 表示截至 $H$ 的费用，$Q,L$ 表示此后旧盘、新盘的费用。设新盘在 $y,z$ 两柱上较早的末用时刻为 $T$，扫描至 $T$ 时共有 $b$ 次完整覆盖，其切点为 $t_1,\ldots,t_b$。取 $t_0=H$，$t_{b+1}$ 为整条路径终点。

**命题。** 若 $n\le64,\ 5\le b\le9$，则 $P+Q+L\ge32n-1249$。

只留 $H$ 后步数 $q\le15$ 的旧盘，记为 $J$，并令
$$
 \Omega=\sum_{J}(16-q),\qquad \Delta=L-32r+480 .
$$
因 $P\ge16k-368$ 且 $16k-Q\le\Omega$，只须证明 $\Omega-369\le\Delta$。

对每枚 $J$ 盘，用 $x_i$ 表示它在 $t_i$ 时是否位于 $x$，用 $p_i$ 表示从 $H$ 至 $t_i$ 的累计步数，$m_i=p_i-p_{i-1}$。称在 $x$ 外的盘为外盘。若 $m_i=0$，则 $x_{i-1}=x_i=1$，这两项同时为 1 时又必有 $m_i\ne1$。使用[大覆盖稿第 2 节](research/next32/many-64.md)的递归分裂。在区间 $[a,t]$ 按 $x$ 上 $J$ 盘枚数最少的时刻选取间隔 $[j,j+1]$。若某盘在该间隔没有移动，它在整个 $[a,t]$ 都必须静止于 $x$。

#### 2. 外柱到外柱的两步盘

**引理。** 对 $2\le i\le b$，同时满足 $x_{i-1}=x_i=0$ 和 $m_i=2$ 的盘至多八枚。

**证明。** 在 $t_{i-1},t_i$ 各有两根空闲外柱，记为 $S,U$。它们不同，因为 $t_i$ 的动作至少使用了一根在 $t_{i-1}$ 动作中未用的柱。投影到所计的两步盘。对起柱 $a$、中转柱 $m$、终柱 $c$，同一条路线 $a\to m\to c$ 至多一枚。否则小盘先从 $a$ 离开，它必须在大盘到达 $m$ 前就到达 $c$，随即挡住大盘。$a=c$ 时返回原柱也会挡住大盘。

先设 $S=\{a,b'\}$ 和 $U=\{c,d\}$ 不相交。这里 $b'$ 是柱名。按中转柱分类。

- 用第五根柱中转，起终柱对至多四种。
- 在 $S$ 内中转，同一终柱 $c$ 不可能同时有 $a\to b'\to c$ 和 $b'\to a\to c$。先走者压在尚未动的另一盘上，且须先到 $c$，挡住后者。因此这一类至多两枚。
- 在 $U$ 内中转，倒放得至多两枚。

合计至多八枚。这一论证只用投影两端的柱集，不要求中间有新盘动作。

若 $S,U$ 有一根公共柱 $b'$，两切点之间的新盘动作会用齐四根外柱。选取使用 $b'$ 的一个动作，设另一端为 $e$。在旧盘投影中，该时刻 $b',e$ 两柱均空。

- 若 $e\notin S\cup U$，在该时刻之后交换 $b',e$ 的柱名。两柱均空，故接口合法，盘数和每盘步数不变，起终柱集变为不相交。
- 若 $e\in U$，则 $U=\{b',e\}$。从 $b'$ 出发的两步盘都必须在这一时刻处于中转柱，因为已离开起柱且还没有到达终柱。它们从同一柱出发，在该时刻的中转柱互异，否则先走的小盘会挡住大盘。可选中转柱仅三根。另一根起柱 $a$ 到 $U$ 有两种目标，每一目标有三种中转柱。不过 $a\to b'\to e$ 与 $a\to e\to b'$ 不可兼有，倒放即为不相交情形中同一目标的互斥论证。因此从 $a$ 出发者至多五枚。
- 若 $e\in S$，倒放使用上一项。

总数至多 $3+5=8$，证毕。$\square$

#### 3. 权重列与虚拟盘费用

沿用[大覆盖稿第 3 节](research/next32/many-64.md)的盘数列 `n`、在柱列 `xi.2`、`xi.3`、`xi.4`、`xi.8`、`xi.16`、`xi.t` 和直达列 `ui`、`wi`、`ci`。本稿末端恒为终点，故 `ci` 的上限对 $1\le i\le b$ 取 4，对 $i=b+1$ 取 3。其余列如下，列名中 $i$ 换为数字。

| 名称 | 适用区段 | 单盘贡献 | 总上限 |
|---|---|---|---:|
| `fi` | $2\le i\le b$ | 两端在外且 $m_i=2$ | 8 |
| `ai.2`、`ai.3` | $1\le i\le b+1$ | 后端在外且 $m_i=1$、后端在外且 $m_i\le3$ | 6、18 |
| `ri.2`、`ri.3` | $2\le i\le b+1$ | 前端在外且 $m_i=1$、前端在外且 $m_i\le3$ | 6、18 |
| `di.4` | $2\le i\le b+1$ | 前端在外后端在 $x$ 时贡献 $(4-m_i)_+$，否则为零 | 16 |
| `di.2` | $2\le i\le b+1$ | 前端在外后端在 $x$ 且 $m_i=2$ | 5 |

第一行即第 2 节。其余行按[三至九次覆盖稿第 2 节](research/next32/middle-61.md)。前端的两堆外盘各自正放至下一次新盘使用该柱，末段若不再使用则正放至终点，均为疏散。后端的两堆外盘分别倒放至上一次使用该柱，也给疏散。对最后的 $y,z$ 用末用时刻均不早于 $t_b$ 即可。因此每堆的一步盘和至多三步盘上限分别为 3、9。

对外柱到 $x$ 的盘，倒放至前端，终点只占两根外柱。给任意 $a$ 枚的逆放添两枚更大的底盘，最后三步把它们整塔移到空柱，仍是一次疏散，故原费用至少 $V_5(a+2)-3\ge4a-16$。恰两步者按 A6 的无序柱对计数，去掉不含任一目标柱的一对后至多五枚。

记 $I_i$ 为 `ci` 列之和，设
$$
 Z=\sum_{i=1}^b(I_i-2)_+ + (I_{b+1}-1)_+ .
$$
[三至九次覆盖稿第 3 节](research/next32/middle-61.md)和[虚拟六盘稿](research/next/virtual-six.md)给
$$
 \Delta\ge V_4(r+t)-(b+2)\Phi_4(t)-32r+480+\theta_t Z,\qquad
 \begin{array}{c|cc}
 t&3&6\\\hline
 \Phi_4(t)&5&17\\
 \theta_t&1/2&5/2
 \end{array} \tag{1}
$$
其中末段按 $I_{b+1}$ 超出一枚的部分计费。若 $t_b=T$，最后非尾块只有一步。否则至多有两枚外柱间直达，两枚同时出现时，可把尾段最后一次虚拟整塔转移改为疏散。对应的节省可与不相邻块相加，再对两种奇偶下标取平均。

#### 4. 边界盘数与证书

取下表相应的 $r_*,k_*=63-r_*$。用 $V_4(a)\ge\max(32a-480,16a-160)$，将式 (1) 算在边界点 $r_*$。有
$$
 \Delta\ge B_*+\theta Z+16(r_*-r)_+. \tag{2}
$$
右端含正部的列按 $r$ 所在范围使用。$b=5,r=16$ 时取 $t=3,6$ 两个下界的平均值，常数分别为 77、73，故 $B_*=75,\theta=3/2$。

| $b$ | $r$ 范围 | $r_*$ | $k_*$ | $t$ | $B_*$ | $\theta$ | 叶数 | $C(k_*)$ 的最大值 |
|---:|---|---:|---:|---|---:|---:|---:|---:|
| 5 | $r\ge17$ | 17 | 46 | 6 | 73 | $5/2$ | 8 | $727272957/10000000$ |
| 5 | $r=16$ | 16 | 47 | 3 与 6 | 75 | $3/2$ | 8 | $23733317/312500$ |
| 5 | $r\le15$ | 15 | 48 | 3 | 93 | $1/2$ | 5 | $176976287/2000000$ |
| 6 | $r\ge17$ | 17 | 46 | 6 | 56 | $5/2$ | 15 | $283297403/5000000$ |
| 6 | $r\le16$ | 16 | 47 | 3 | 72 | $1/2$ | 6 | $85471463/1250000$ |
| 7 | 任意 | 17 | 46 | 3 | 51 | $1/2$ | 12 | $64539521/1250000$ |
| 8 | 任意 | 17 | 46 | 3 | 46 | $1/2$ | 8 | $112734799/2500000$ |
| 9 | 任意 | 17 | 46 | 3 | 41 | $1/2$ | 9 | $385347301/10000000$ |

[权重文件](research/next32/mid64_flow_weights.txt)的每行先给 $b,k_*$ 和按顺序取用的分裂三元组，再列出非零权重的整数分子。公分母为 $10^7$。设权重向量为 $\lambda$，其中盘数权重为 $\alpha$，`ci` 权重为 $\gamma_i$。令 $C(k_*)$ 为权重乘以第 3 节各列上限之和减去 369，再减去
$$
 2\sum_{i=1}^{b+1}\min(\gamma_i,\theta).
$$
这是因为前 $b$ 段上 $I_i\le4$，末段上 $I_{b+1}\le3$，分别有
$$
 \gamma_i I_i\le \gamma_i M_i-2\min(\gamma_i,\theta)
 +\theta(I_i-M_i+2)_+,\qquad
 M_i=\begin{cases}4&i\le b,\\3&i=b+1.\end{cases}
$$

核验 `python -B research/next32/check_mid64_flow.py` 使用 Python 标准库，并从同目录的 `check_many_flow.py` 导入分裂树检查及常数。寻找权重时使用过 NumPy 和 SciPy，核验不需要优化软件。程序逐行检查非负性、$\alpha\le16$ 和 $C(k_*)<B_*+1$。随后按[大覆盖稿第 4 节](research/next32/many-64.md)的分层最短路验证每条单盘轨迹的加权费用至少为 $16-q$。普通边逐个枚举步差，跨越整个分裂区间的边只计各层的在柱贡献，因静止于 $x$ 时其他各列都为零。所有分裂均在原区间内覆盖每种可能的最低塔高间隔，全部检查使用整数或有理数。

因此对实际路径取相应叶子，逐盘求和得到
$$
 \Omega-369\le C(k_*)+\alpha(k-k_*)+\theta Z
 <B_*+1+16(r_*-r)_++\theta Z\le1+\Delta .
$$
这里用到 $k\le63-r$ 和 (2)。由整数性即得所需结论。$\square$

### A47. 四次覆盖至疏散 64 盘

这是我的推断，不是文献里的原话。以下[四次覆盖候选证明](research/next32/four-64.md)用 17 行证书处理 13824 项比较。

#### 1. 目标与分块

对五柱最短疏散路径，设疏散盘数 $n\le64$，完整覆盖数 $b=4$。则
$$
 V_5(n)\ge32n-1249 .
$$

沿用[五至九次覆盖稿第 1 节](research/next32/middle-64.md)的记号。$n=k+r+1$，其中 $k$ 是旧盘数，$r$ 是新盘数。只取最早的永久底盘落位时刻 $H$ 后移动至多十五步的旧盘构成 $J$。对 $J$ 中一枚盘，记截至第 $i$ 个观察时刻 $t_i$ 的累计步数为 $p_i$，相邻观察之间步数为 $m_i=p_i-p_{i-1}$。这里 $t_0=H$，$t_1,\ldots,t_4$ 分别是四次完整覆盖动作刚结束的时刻，$t_5$ 为终点。若 $L$ 为新盘费用，只须验证
$$
 \Omega-369\le\Delta,\qquad
 \Omega=\sum_{J}(16-p_5),\quad\Delta=L-32r+480 .
$$

从 $H$ 后至允许外柱 $y,z$ 中较早的末用时刻 $T$，按每次覆盖完成动作之前分块，共五个非尾块，长度为 $\ell_1,\ldots,\ell_5$。第 $i$ 块对应的计费区段为 $(t_{i-1},t_i]$。块的首步在 $i\ge2$ 时即观察 $t_{i-1}$ 的新盘动作。块长分档如下，每档用其下端编号。

| 块 | 长度档 |
|---|---|
| 1 | $1,2,3$–$4,\ge5$ |
| 2、3、4 | $1,2,3,\ge4$ |
| 5 | $1,2,\ge3$ |

对每种长度档，用[至 62 盘稿第 2 节](research/next32/middle-62.md)的同一递推计算插入 $d=3,6$ 盘、六次整塔转移时的保证节省 $S_d$。对有上界的档取上端，对无上界的档不计节省。故
$$
 \Delta\ge\max\{90+S_6,\ 98+S_3+16(15-r)\}.
$$
这里第一项来自 $V_4(r+6)\ge32(r+6)-480$ 并扣除 $6\cdot17$，第二项来自 $V_4(r+3)\ge16(r+3)-160$ 并扣除 $6\cdot5$。

#### 2. 旧盘的联合计数

仍按[五至九次覆盖稿第 3 节](research/next32/middle-64.md)定义盘数列 *n*、在柱列 *x*、单端外柱列 *a*、*r*，以及外柱到 $x$ 的 *d* 列。令 $C_i$ 表示计费区段 $i$ 的外柱到外柱直达数，$U_i,W_i$ 分别为 $x$ 至外柱、外柱至 $x$ 的直达数，$G_i$ 为外柱至外柱恰两步的盘数。均只对 $J$ 求和。其余权重列见下表，列名中的 $i$ 应替换为数字。

| 列名 | 取值 | 总上限 |
|---|---|---|
| *h1* | $t_1$ 在外且 $p_1\le2$ 的盘数 | $\ell_1\ge5$ 时 9，否则 18 |
| *ci* | $C_i$ | $i\le4$ 时 $2+(3-\ell_i)_+$，$i=5$ 时 $2+[\ell_5=1]$ |
| *ui* | $U_i$，$2\le i\le5$ | 2 |
| *oi* | $U_i+2W_i$，$2\le i\le5$ | $4+(3-\ell_i)_+$ |
| *fi* | $G_i$，$2\le i\le4$ | $\ell_i\ge4$ 时 7，否则 8 |
| *ji* | $G_i+C_i+U_i+2W_i$，$2\le i\le4$ | $\ell_i\ge4$ 时 11，否则 18 |

前三项由[首块至少五步引理](research/next/one-40.md)、[首块与中间块直达数](research/next/two-41.md)及[末段直达数](research/next/two-42.md)给出。首块较短时，按两堆外盘倒放的三步容量得 18。$G_i\le8$ 见[五至九次覆盖稿第 2 节](research/next32/middle-64.md)，结合 $C_i\le4,\ U_i,W_i\le2$ 即给末行上限 18。下证加强项。

**相反方向的直达数。** 省略下标 $i$。若 $\ell_i=1$，用 $U,W\le2$ 即可。块长至少二时，前两步必用齐本块的三根柱，因为相邻新盘动作若在同一对柱上往返就可删去。块首步避开的两根外柱记为 $w,f$，其中 $w$ 在该块未用，$f$ 在第二步使用。设 $D$ 为从 $f$ 直达 $x$ 的盘数。则 $W\le1+D$ 且 $D\le1$。若 $D=1$，该盘在第二步前已到 $x$，每枚 $U$ 盘必须更早离开，否则就会被压住。

当 $i\le4$ 时，下一覆盖动作必用 $w$，新的两根空闲外柱均在本块的三根柱中。至少一根在第二步或之后使用。若块长至少三，则第二、三步用齐三柱，故两根均在第二步或之后使用。当 $i=5$ 时，两目标柱的末用均不早于 $T$。所以 $D=1$ 时，$\ell_i=2$ 有 $U\le1$，$\ell_i\ge3$ 有 $U=0$。结合 $D=0$ 时的 $W\le1$，得到表中 *oi* 的上限。

**长块的两步与直达。** 设 $2\le i\le4$ 且 $\ell_i\ge4$。令 $F$ 为 $G$ 中从 $f$ 出发的盘数。因目标外柱均在第三步或之后还要使用，这些盘在第二、三步时都已到中转柱且尚未离开，只能在 $w,x$。每个中转柱至多一枚，因同一原柱先走的小盘挡住后走的大盘。故 $F\le2$。另有
$$
 2D+F+U+C\le4
$$
即[至 62 盘稿第 4 节](research/next32/middle-62.md)的联合计数。此处从 $f$ 不可能直达目标外柱，所以该稿从 $w$ 出发的外柱间直达数正是 $C$。

余下 $G-F$ 枚从 $w$ 出发，两个目标外柱均不是 $w$。对于每个目标恰两步至多三条路线，每条至多一枚，而且经另一目标柱中转的两条相反路线不能同时存在，见[五至九次覆盖稿第 2 节](research/next32/middle-64.md)。故 $G-F\le5$，从而 $G\le7$。又 $W\le1+D$，故 $G+C+U+2W\le5+4+2=11$，如表所列。

#### 3. 有理证书

在 $[1,5]$ 上按 $x$ 柱的最小塔高作第一次分裂，取 $j=1,2,3,4$。当 $j=1$ 时，可进一步对 $[2,5]$ 分裂，取 $j'=2,3,4$。使用[大覆盖稿第 2、4 节](research/next32/many-64.md)的规则。每行权重首项是分裂下标串，其余为非零权重的整数分子，公分母 $10^7$。程序将 *oi*、*ji* 展开成单盘的直达数和两步盘数，*h1* 展开为首段外柱到外柱的一步及两步盘数，因为所有旧盘在 $H$ 均不在 $x$。然后按[五至九次覆盖稿的程序](research/next32/check_mid64_flow.py)逐行检查每条单盘轨迹的加权和至少为 $16-p_5$。

按下表给定 $k_*,B$，每行的加权上限 $A(k_*)$ 为各列权重与上限的乘积之和，盘数列取 $k_*$。对每个长度档、每种分裂和每行盘数条件，在适用证书中取加权上限最小者，检查 $A(k_*)<370+B$。最后一列是 $370+B-A(k_*)$ 的最小值，按公分母给出分子。

| 新盘数 | $k_*$ | $B$ | 最小严格余量的分子 |
|---|---:|---|---:|
| $r\ge16$ | 47 | $90+S_6$ | 12139645 |
| $r=15$ | 48 | $\max(90+S_6,98+S_3)$ | 3094476 |
| $r\le14$ | 49 | $114+S_3$ | 25332704 |

权重搜索用过 NumPy 和 SciPy。运行 **python -B research/next32/check_four64_flow.py** 只需 Python 标准库。程序检查 17 行权重，逐一比较 $4^4\cdot3\cdot6\cdot3=13824$ 项。令 $\alpha$ 为盘数权重，程序还检查了 $0\le\alpha\le16$。由 $k\le63-r$ 和第 1 节可得
$$
 \Omega\le A(k_*)+\alpha(k-k_*)<370+B+16(14-r)_+\le370+\Delta .
$$
两边均为整数，故 $\Omega-369\le\Delta$，结论成立。$\square$

### A48. 三次覆盖至疏散 64 盘

这是我的推断，不是文献里的原话。以下[三次覆盖稿](research/next32/three-64.md)在长块内部加入观察，保留 C10 指出的静止盘。与 A41、A42、A45–A47 合并，$n\le64$ 仅剩两次覆盖还需加强。

#### 1. 分块与预算

在反设 $V_5(n)<32n-1249$ 时，取最少盘数反例和相应最短路径，限于 $n\le64$。沿用[至 63 盘合并稿](research/next32/五柱至63盘-合并证明.md)的记号。若有三次完整覆盖，则截至新盘较早的末用时刻 $T$，在每次覆盖完成动作之前切开，得到四个非尾块。长度记为 $\ell_1,\ldots,\ell_4$。以下四位数字串逐位给出长度下界，实际可以更长。

有 $k\le63-r$。只看 $H$ 后费用 $q$ 至多十五步的旧盘组成的集合 $J$，只需证明
$$
 \Omega-369\le\Delta,\qquad \Omega=\sum_{J}(16-q),\quad
 \Delta=L-32r+480 .
$$
按[前稿第 2 节](research/next32/middle-62.md)插入三或六枚小盘，得
$$
 \Delta\ge \max\{119+16(14-r)+S_3,\ 107+S_6\}, \tag{1}
$$
其中 $S_d$ 表示可以保证的节省。所有盘至多移动 31 步。若 $T$ 后还有新盘首次移动，按[三柱计数](research/next32/two-56.md)式 (2) 终落 $z$ 的新盘至多六枚，其余盘截至 $T$ 已整塔移到 $y$。若没有，则 $T$ 前含当步已启动所有 $r$ 枚盘。于是 $r\ge7$ 时
$$
 \sum_i\ell_i\ge\min\{\Phi_4(r-6),V_4(r-1)+1\}. \tag{2}
$$
这里 $\Phi_4$ 是四柱整塔转移费用。取 $r=12,13$ 时，右端分别为 17、25，故最长块至少为 5、7。

列出所需的长度下界串、盘数上限 $k_*$ 和预算 $B$。

| 范围 | 长度下界串 | $k_*$ | $B$ |
|---|---|---:|---:|
| $r\le11$ | 1111 | 52 | 167 |
| $r=12$ | 一位为 5，其余为 1 | 51 | 151 |
| $r=13$，某个非首块长度至少七 | 对应位为 7，其余为 1 | 50 | 135 |
| $r=13$，首块长度至少七，第二块长度至少三 | 7311 | 50 | 135 |
| $r=13$，首块长度至少七，第二块长度至多二，第四块长度至少二 | 7112 | 50 | 136 |
| $r=13$，首块长度至少七，第四块长度为一 | 7111 | 50 | 137 |
| $r=14$ | 下文两组之一 | 49 | 119 |
| $r\ge15$，至少三块长度不小于五 | 三位为 5，其余为 1 | 48 | 107 |
| $r\ge15$，恰两块长度不小于五 | 非首位之一为 7，另一位为 5，其余为 1 | 48 | 112 |

其中 $r=13$ 的后两行分别用第二块或第四块的三盘节省 1 或 2。对 $r\ge14$，按[三个长度条件](research/next32/three-length.md)，至少两块长度不小于五。并且在其第 1 节选首块作为所取段，得到 $\ell_2+\ell_3+\ell_4\ge17$。若恰有两块长度不小于五且其中之一在首位，另一块至少九步。若两块都在后三位，且均至多六步，则后三块合计至多 $6+6+4=16$，也不可能。故可在非首位选一个 7。其余两个短块长度均至多四，若不相邻则六盘共省至少六步，若相邻则共省至少五步。由此表中每行均有
$$
 \Delta\ge B+16(11-r)_+,\qquad k\le k_*+(11-r)_+ .
$$

#### 2. 在长块内部再观察

原有观察为 $H$、三次覆盖完成动作刚结束的时刻以及终点。每逢长度下界为 5 的块，加上该块第三步刚结束的观察。下界为 7 时，再加第五步刚结束的观察。所有观察仍按时间排列。覆盖区段现在从前一块最后所取的观察开始，直到下一块首步结束，或在最后一块直到终点。这里计入起始观察所在的新盘动作，故添加观察后，每个加过观察的块仍有至少三步可用。于是[前稿第 3、4 节](research/next32/middle-62.md)的完整覆盖计数可直接应用到缩短的区段，按缩短后的长度下界使用。未增加观察的首块仍从 $H$ 算起。

用 $x,w,f$ 区分固定底盘柱、块内未用外柱及本步避开的另一根外柱。末端仍用 $x,o$，后者合并两根允许外柱。所有 $x$ 列的累计步数都从 $H$ 算。另有两种新区段。

**从 $H$ 至首块第三步。** 静止盘可以在 $w$。撤去所有有关 $w$ 的到达费用列及原先的首段直达列。终点在 $f$ 的盘逆放到第二步完成疏散，可保留右端单柱费用列。这些盘中只走一步者至多一枚，记为 $\texttt{startf}$。因为 $f$ 在第二步使用，第一、二步合用三柱，能等到第二步以后再直达的原柱只有 $w$。

**同一块内的第一至第三步或第三至第五步。** 称中间的新盘动作为中步。该步使用两端的 $f$ 柱，二者可以是同一根柱。所以两端在 $f$ 的盘不能一步直达。两端同在 $w$ 的盘可以静止，不能只走一步。除 $x,w$ 外不可能静止。撤去两端所有 $w$ 单柱费用列及 $w$ 到 $w$ 的柱对列。其余柱对的直达和两步数、四步正部仍照前稿计算。两端 $f$ 的单柱费用列可用，因为正放或倒放至中步均已疏散。从 $f$ 到 $x$ 与从 $x$ 到 $f$ 两个方向的直达合计至多一枚，记为 $\texttt{cross}$。前者须在中步前到达，后者须在中步后离开，故前者会压住后者。

#### 3. 单盘轨迹的整数核验

从 $H$ 后第一处观察至终点选取 $x$ 上 $J$ 盘最少的时刻，用 $j$ 表示包含该时刻的区间左端下标。任一枚盘若在该区间始终静止于 $x$，它在整个所考察时段都属于不动的底层。故每枚盘或者从第一观察至终点静止于 $x$，或者禁止在 $j$ 至 $j+1$ 之间静止于 $x$。**后一类仍可静止于 $w$**，只要第 2 节允许。

对每个长度串和 $j$，权重文件给一组公分母为 $10^7$ 的非负权重。寻找权重用过浮点线性规划。复算时只用整数，执行

~~~sh
python -B research/next32/check_three64.py
~~~

程序从[前稿核验器](research/next32/check_short_62.py)复用一般列及其贡献，删去第 2 节不适用的列，加入两个新列。在两类轨迹中分别按时间、所在柱类型和累计步数保留最低加权和，逐个检查所有终态的加权和至少为 $16-q$。在第一种新区段内允许 $H$ 至第三步始终不动。第二种新区段在每个 $j$ 都允许 $w$ 柱零步转移。

以 $A(k_*)$ 表示各列上限乘权重的和，盘数项取 $k_*$。对 127 行核验 $0\le\alpha\le16$，其中 $\alpha$ 为盘数权重，并验 $A(k_*)<370+B$。当 $k_*$ 依次为 $52,51,50,49,48$ 时，$370+B-A(k_*)$ 的最小值分别为 $62936535,92749375,2915965,37655437,8544370$ 除以 $10^7$。因此
$$
 \Omega\le A(k_*)+\alpha(k-k_*)<370+B+16(11-r)_+\le370+\Delta.
$$
由整数性得 $\Omega-369\le\Delta$，排除这一分支的最少盘数反例。$\square$

### A49. 八次及以上覆盖取消疏散盘数上限

这是我的推断，不是文献里的原话。[八次及以上覆盖统一稿](research/next32/high-all.md)用 1602 个叶子和对第十九次及以后覆盖的逐段计数，得到不依赖 $n$ 上限的分支结论。仍为计算辅助候选证明。

#### 1. 如何去掉盘数限制

按[合并稿](research/next32/五柱至63盘-合并证明.md)在第一根允许柱的底盘永久落下时刻 $H$ 切开。记该柱为 $x$，旧、新盘数为 $k,r$，费用为 $P,Q,L$，有 $n=k+r+1$。由前段下界及反例盘数最少，
$$
 P\ge1+V_5(k)\ge \max(16k-368,32k-1248) .
$$
两条直线交于 $k=55$。因此取 $K=\min(k,55)$，只需
$$
 16K-Q-369\le\Delta,\qquad \Delta=L-32r+480 . \tag{1}
$$
此后固定任意 $K$ 枚旧盘。费用 $Q$ 仍指所有旧盘费用，因此给所选盘做下界已经够用。

设覆盖数 $b\ge8$，$s=\min(b,18)$。在 $H$、前 $s$ 次覆盖完成动作刚结束时和最后一次观察处分别记 $t_0,\ldots,t_{s+1}$。最后一次观察在 $b=s$ 时取路径终点，在 $b>s$ 时取第 19 次覆盖刚完成的时刻。令 $Q_0$ 为 $H$ 后至 $t_{s+1}$ 的全部旧盘费用。从所选盘中仅保留这一段内走至多十五步的盘集 $J$。对每枚保留盘，用 $p_i$ 表示 $H$ 后至 $t_i$ 的累计费用，$m_i=p_i-p_{i-1}$，$q=p_{s+1}$。于是
$$
 16K-Q_0\le\Omega:=\sum_{J}(16-q).
$$

#### 2. 新盘费用与旧盘直达数

记 $C_i$ 为第 $i$ 段两端均在外柱且只走一步的 $J$ 盘数。$U_i,W_i$ 分别是从 $x$ 到外柱、外柱到 $x$ 的一步盘数，后两列只在 $i\ge2$ 使用。记 $O_i=U_i+2W_i$，只在 $2\le i\le s$ 使用。由[四次覆盖稿第 2 节](research/next32/four-64.md)，对第 $i$ 个非尾块长度 $\ell_i$ 令 $z_i=(3-\ell_i)_+$，有
$$
 C_i\le2+z_i\quad(1\le i\le s),\qquad
 O_i\le4+z_i\quad(2\le i\le s).
$$
这些计数是逐段的，证明与总块数无关。两者共用同一个 $z_i$。取 $s\le15$ 时，末段一定通向终点，令 $z_{s+1}=(C_{s+1}-1)_+$。由末段直达上界 $C_{s+1}\le3$ 可知各 $z_i\in[0,2]$。

记 $Z=\sum_{i=1}^{s+1} z_i$。在 $s\le15$ 的情形，插入三枚虚拟小盘。每个长度为一、二的块分别保证省二、一步。末段的节省用[三至九次覆盖稿第 3 节](research/next32/middle-61.md)的末段构造。将同奇偶编号的节省相加，取较大一组，得
$$
 \Delta\ge86-5s+Z/2\qquad(s\le15).
$$
对任意 $b$，只插入一枚小盘得 $\Delta\ge30-b$。因此对 $s\le17$ 有 $\Delta\ge B_s+\theta_s Z$，其中不用 $Z$ 时把该项置零。具体取值为
$$
 (B_s,\theta_s)=
 \begin{cases}
 (86-5s,1/2),&8\le s\le14,\\
 (13,1/4),&s=15,\\
 (30-s,0),&s=16,17 .
 \end{cases}
$$
在 $s=15$ 取两个下界的平均值。另在 $s=18$ 取 $(B_s,\theta_s)=(12,0)$，此时尚须在第 4 节处理余下的完整覆盖。

#### 3. 单盘核查与联合计费

[核验器](research/next32/check_high_all.py)从[五至九次覆盖核验器](research/next32/check_mid64_flow.py)复用单盘动态规划，从[十次及以上覆盖核验器](research/next32/check_many_flow.py)复用分裂树检查。权重文件的每行是 $s$、一串分裂三元组和分母为 $10^7$ 的非零权重分子。各列如下。

- 盘数列上限 55。在柱列 $x_i$ 依照[原分裂稿第 3 节](research/next32/many-64.md)，对累计步数用四个正部及三步、两步容量。
- $C_i$ 用列名 $c_i$，上限 4，在 $s<18$ 且 $i=s+1$ 时取 3。$U_i,W_i$ 用 $u_i,w_i$，各至多 2。$O_i$ 列名为 $o_i$，上限 6。实际列名用数字下标直接接在字母之后。
- 另按[五至九次覆盖稿第 2、3 节](research/next32/middle-64.md)使用外柱间恰两步列 $f_i$、右端外柱列 $a_i$、左端外柱列 $r_i$ 和从外柱入 $x$ 列 $d_i$。只有 $2\le i\le s$ 使用 $f_i$。当 $b>18$ 时，最后观察处也是一个覆盖切点。其外盘逆放到上一段中使用原柱的时刻，仍做一次疏散，因此右端外柱计数不变。

在 $[1,s+1]$ 内选取 $x$ 上 $J$ 盘最少的状态。包含它的区段左端为 $j$，则在该段静止的盘必在 $x$，且整个区间都在 $x$ 静止。按[原分裂稿第 2、4 节](research/next32/many-64.md)递归处理不相交的子区间。核验器检查每个内部节点包含本次所选区间全部可能的 $j$。对每个叶子，把 $o_i$ 的权重分别按一倍、两倍加到 $u_i,w_i$。逐层取每种柱类型与累计步数的最小加权和，并为整段静止于 $x$ 的情形保留跨越子区间的边。所有终态的加权和都至少为 $16-q$。

记 $c_i,o_i$ 两列权重为 $\gamma_i,\eta_i$，不存在的列权重按零计。若两列的总上限分别为 $M_i,N_i$，均可在各自上限基础上减去 $2-z_i$。当 $\theta_s>0$ 时有
$$
 \gamma_i C_i+\eta_i O_i
 \le\gamma_i M_i+\eta_i N_i-2\min(\gamma_i+\eta_i,\theta_s)+\theta_s z_i .
$$
这由 $0\le z_i\le2$ 直接移项得到。因而计费时只从两列总和中扣除一次，避免把同一块的节省重复使用。设 $A$ 为所有列权重乘总上限之和，减去 $369$ 和 $2\sum_i\min(\gamma_i+\eta_i,\theta_s)$。核验器逐行检查 $A<B_s+1$。求权重时用了浮点线性规划，下表用整数和有理数复算。

| $s$ | 叶子数 | 最大分裂深度 | $A$ 最大值 | $B_s+1$ |
|---:|---:|---:|---:|---:|
| 8 | 38 | 4 | $467636183/10000000$ | 47 |
| 9 | 16 | 2 | $103142799/2500000$ | 42 |
| 10 | 10 | 1 | $361918031/10000000$ | 37 |
| 11 | 11 | 1 | $308571957/10000000$ | 32 |
| 12 | 12 | 1 | $16784389/625000$ | 27 |
| 13 | 24 | 2 | $42758801/2000000$ | 22 |
| 14 | 76 | 3 | $84900439/5000000$ | 17 |
| 15 | 198 | 5 | $34260239/2500000$ | 14 |
| 16 | 675 | 6 | $149448031/10000000$ | 15 |
| 17 | 305 | 5 | $139418057/10000000$ | 14 |
| 18 | 237 | 5 | $128282403/10000000$ | 13 |

在仓库根目录执行 **python -B research/next32/check_high_all.py**，即可复核全部 1602 行。

#### 4. 合计

对 $s\le17$，按实际路径选一个叶子，合计每盘的不等式就有
$$
 16K-Q-369\le\Omega-369\le A+\theta_s Z<1+\Delta .
$$
按整数性即得 (1)。

对 $s=18$，前缀给出 $16K-Q_0-369<13$，即至多 12。若所选 $K$ 枚旧盘在某一切点同时位于 $x$，则从该切点倒放到 $H$ 得到疏散，$Q\ge16K-369$，而 $\Delta\ge0$。否则在第 19 至第 $b$ 个切点各有一枚所选旧盘在外。每次都必须在下一覆盖完成之前或末段结束前至少移动一次。各段计费不重叠，且不占 $Q_0$，故
$$
 16K-Q-369\le12-(b-18)=30-b\le\Delta .
$$
这包括 $b=18$ 的空和情形，命题得证。$\square$

### A50. 两次覆盖至五柱疏散 66 盘

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/two-66.md)对 33 组、52 行权重以及 1086 项比较做了整数核验。

#### 1. 费用目标

以 $A$ 为起柱，$A,B$ 为终点须清空的两柱。首个永久固定的允许柱底盘 $D$ 在时刻 $H$ 到达 $x$。截至 $H$ 除 $D$ 外已启动的旧盘数为 $k$，另有 $r=n-1-k$ 枚未启动的新盘。记 $P$ 为截至 $H$ 的费用，$Q,L$ 为此后的旧盘和新盘费用。最小性和前段下界给
$$
 P\ge1+V_5(k)\ge16k-368+16(k-55)_+,\qquad
 \text{每枚盘至多动 31 步}.
$$

取 $\min(k,55)$ 枚旧盘，其中只留下 $H$ 以后步数 $q\le15$ 的盘，记为 $J$。定义
$$
 \Omega=\sum_{J}(16-q),\qquad \Delta=L-32r+480.
$$
由 $16\min(k,55)-Q\le\Omega$，要证 $P+Q+L\ge32n-1249$，只须
$$
 \Omega-369\le\Delta .\tag{1}
$$

新盘只用 $A,B,y,z$。按最后使用时刻排序，$y$ 早于 $z$，记 $y$ 的末用时刻为 $T$。从新盘第一步起扫描至 $T$，用齐四柱的动作同时作为下一段首步。假定共两次用齐，在这两个动作前各切一次，至 $T$ 得三块，长度为 $u,v,w$，其后为尾块。每块至多用三柱，未用柱依次记为 $a,p,c,y$，相邻两根不同。相邻新盘动作的无序柱对不同，否则同一枚新盘往返可以删去。故块内相邻两步恰用齐三根活动柱。尾块非空，因为最后一步新盘动作必从禁柱到允许柱，否则可略去。

#### 2. 长度与费用的有限分类

用 $\Phi_4$ 记四柱整塔费用。记 $S,E$ 为终落 $y,z$ 的新盘，数目为 $s,e$，费用为 $L_S,L_E$。截至 $T$ 在前两块共启动 $m$ 枚，第三块再启动 $d$ 枚，尾块另有 $h$ 枚新启动，故 $m+d=r-h$。

##### 2.1 三块的启动约束

三柱整塔转移 $l$ 枚盘至少花 $f(l)=2^l-1$ 步，最小盘至少花 $2^{l-1}$ 步（$l>0$）。三柱块内启动 $l>0$ 枚新盘至少花 $g(l)=2^{l-1}$ 步，且 $l\le6$。令 $g(0)=0$，长度上界为 $U$ 时启动盘数上界为 $A(U)=\min(6,\lfloor\log_2 U\rfloor+1)$。

程序把前三块长度各分为 $1$–$2$、$3$–$4$、$5$–$6$、$\ge7$，以上端 $U,V,W$ 检验必要条件。无上界的一档计算时以 500 表示，它大于以下每个被比较的有限阈值。对 $m+d=r-h$ 的每种拆分，检验
$$
 d\le A(W),\qquad m\le\min(11,A(U)+A(V)).
$$

若 $m>6$，则 $p\ne A$。第二块停在 $p$ 的 $t$ 枚盘先在首块完成三柱转移。删去它们，在首块交换 $a,p$，两块交界处两柱都空，故拼成三柱路径，启动其余 $m-t$ 枚。由此 $m\le11$，且对某个 $m-6\le t\le5$ 有
$$
 U\ge f(t),\qquad U+V\ge f(t)+g(m-t).
$$

若 $d\ge2$ 且 $m>A(U)$，有 $p\ne A$。因 $c\ne p,A$，第三块停在 $c$ 上的盘已在上述拼接中完成三柱整塔转移，至多五枚。故第三块所用三柱内还有至少 $b_0=(m-5)_+$ 枚此前已启动的小盘。若 $m\le A(U)$，统一取 $b_0=0$。由[两次覆盖稿第 2 节](research/next32/two-56.md)，检验
$$
 \begin{array}{c|rrrrr}d&2&3&4&5&6\\\hline
 b_0\text{ 上限}&5&4&3&1&0
 \end{array}
 \qquad W\ge1+(g(d)-1)2^{b_0}.
$$
最后一式因为 $d$ 枚新启动盘的动作按连续相同柱对分段，至少有 $g(d)$ 段，每两个相邻段之间较小的 $b_0$ 枚都要整塔换柱。这些条件在程序中由 `possible` 检验。

##### 2.2 两批新盘的费用

[前稿](research/next32/two-56.md)已证 $m+d\le12$。若 $h=0$，有 $r\le12$，且截至 $T$ 已启动全部新盘，故 $U+V+W\ge V_4(r-1)+1$。

若 $h>0$，置 $j=e-h$。按前稿的尾块计数，有
$$
\begin{array}{c|rrrrr}
 h&1&2&3&4&5\\\hline
 j\text{ 上限}&5&4&3&1&0
\end{array}
\quad\Longrightarrow\quad e\le6 .
$$
从尾块第一枚新启动盘的首动起，这 $h$ 枚盘至少有 $f(h)$ 个同柱对段。$j$ 枚较小的 $E$ 盘此前须从 $A$ 齐聚到另一柱，在相邻段之间及最后再向 $z$ 整塔转移，共至少 $f(h)$ 次。故
$$
 \text{尾长}\ge f(h)2^j,\qquad L_E\ge\Phi_4(j)+f(h)2^j. \tag{2}
$$

若 $s\le6$，取 $L_S\ge\Phi_4(s)$。若 $s\ge7$，由前稿第 2 节，$p\ne A,y$。设第二块停在 $p$ 的 $S$ 盘有 $t$ 枚。它们在首、末两个非尾块各做一次三柱整塔转移，故 $t\le4$，$u,w\ge f(t)$。删去这 $t$ 枚，在首块交换 $a,p$，第三块交换 $c,p$，其余 $S$ 拼成一次三柱整塔转移，故
$$
 s-t\le5,\qquad L_S\ge 2f(t)+f(s-t).
$$
特别地 $s\le9,\ r\le15$。

在这条拼接后的三柱路径中，首块最多动过 $A(U)-t$ 枚盘，因未删盘时至多启动 $A(U)$ 枚，其中 $t$ 枚已删。倒放第三块同理。从三柱整塔到任意给定的 $l$ 盘配置，至多花 $f(l)$ 步，依次给最大盘让路、就位、再递归即可。因此可用至多 $f(A(U)-t)$ 和 $f(A(W)-t)$ 步分别替换两端，得
$$
 V+f(A(U)-t)+f(A(W)-t)\ge f(s-t). \tag{3}
$$
程序遍历所有允许的 $t$，取费用下界的最小值为 $l_S$。还要求 $U+V+W\ge l_S+j$，因为 $j$ 枚盘已启动。特别地，若 $s=9,e\ge5$，则 $t=4$，(2)、(3) 给四块实际长度逐项至少为 $(15,25,15,16)$。其余情况用前三块所属档的下端，尾块用 (2) 能保证的 $1,4,7$ 三个下界中最大者。

##### 2.3 预算

按[虚拟六盘的节省](research/next/virtual-six.md)和四柱定理，
$$
 \Delta\ge348-16r+16(r-14)_++\sigma.
$$
$\sigma$ 取首块与第三块节省之和、第二块单块节省、相邻两块长度都至多二时的 12 步节省这三者的最大值。四档的单块节省依次用 $7,3,1,0$。若 $h>0$，再与 $l_S+\Phi_4(j)+f(h)2^j+480-32r$ 取最大值，称所得下界为 $B$。

$r\le9$ 时直接插入三枚小盘，四次转移至多二十步，故 $\Delta\ge V_4(r+3)-20-32r+480\ge436-24r\ge220$。此时各块长度只要求至少一步。

#### 3. 观察和计数列

每组证书指定四块的长度下界和各块要观察的新盘动作序号，观察时刻在动作刚结束时。数字串按块分隔，0 表示不观察该块。首块、尾块若观察则从第三或第五步开始，第二、第三块一定观察，可从第一、第三或第五步开始。若不观察首块，则第二块从第一步开始观察。块内多次观察时，相邻序号之差为二。最后一个观察若不是第一步，则在该块内还至少余两步，尾块还余一步即可。加上起点 $H$ 和整个疏散的终点。

对一枚 $J$ 盘，中间观察状态用 $X,W,F$ 表示，依次为在 $x$、本块未用柱及当步避开的另一外柱。末态为 $X$ 或 $O$，后者合并 $y,z$。从 $H$ 到当前观察的累计步数为 $q_i$，本段走了 $m_i=q_i-q_{i-1}$ 步。以下省去区段末端下标 $i$，记 $m=m_i$。

**零步与一步。** 零步只允许两端同为 $X$ 或同块的 $W$，这两种均不允许一步。另有两种零步例外。首次观察在首块时可从 $H$ 静止于 $W$，末次观察在尾块时可从 $W$ 静止到终点 $O$。理由是同块内 $F$ 必在下一步腾空，跨块时所夹区间连同两端用齐四柱。第三块至尾块的跨越用到 $T$ 处的 $y$ 和尾块头两步的其余三柱。若末次观察在第三块，所在外柱以后须让给新盘或到终点清空。

在同块两观察间，$F$ 到 $F$ 不可能只走一步，两根柱都被中间动作使用。跨块时，称左条件为前一观察后在原块至少还余两步，右条件为后一观察序号至少三。左条件成立时，前端 $F$ 到任何外柱不能一步完成，因原柱下一步必须腾空，目标外柱均在那一步或以后还会使用。若从第三块直接看到终点，目标 $y,z$ 也都在 $T$ 或以后仍会使用，同一结论成立。右条件成立时，外柱到后端 $F$ 也不能一步完成，因原柱最迟在后块第二步腾空，目标柱在后端观察的前一步使用。这些限制不用于从尾块到终点的区段。

##### 3.1 费用列

用下列列名的后缀表示计数函数。`one` 或固定柱对的无后缀表示 $[m=1]$，`two` 表示 $[m=2]$，数字 $3$ 表示 $[m\le3]$，数字 $4,8,16$ 表示相应数减去 $m$ 的正部。$X$ 塔列以 $q_i$ 代替 $m$。

- 盘数列 $n$ 的上限为 $\min(55,65-r)$，$r\le9$ 时统一用 55。
- 在 $X$ 时，从该塔倒放至 $H$ 做一次疏散，因所取盘都小于 $D$。后缀为一步、$3,4,8,16$ 的上限依次为 $3,9,21,97,369$。
- 区段前端 $F$ 的正放列和后端 $F$ 的倒放列分别用前缀 `outF`、`inF`。$W$ 列同理，但同块两次观察之间不计 $W$，首块观察不计从 $H$ 开始的 `inW`，尾块观察不计至终点的 `outW`。每列均能向所计方向截到腾空原柱与另一柱的时刻，用五柱疏散界和三步容量。后缀为一步、$3,4,8$ 的上限依次为 $3,9,21,97$。
- 取两个端点的固定柱对，排除 $X$ 到 $X$、同块的 $W$ 到 $W$。由[前稿的固定柱对论证](research/next32/middle-62.md)第 3 节，直达、两步、四步正部上限为 $1,3,9$。八步正部上限为 49，因为 $d$ 盘整塔转移至少 $2V_5(d-1)+1\ge8d-49$ 步。若两柱实际相同，则中途有使用该柱的新盘动作，前后各一次疏散也足够。后端为 $O$ 时只取直达，上限为二。
- 从两根外柱到 $X$ 的四步正部和恰两步数分别用 `toX4`、`toX2`，上限 $16,5$，由[两外柱到固定柱的计数](research/next32/middle-61.md)第 2 节。
- 首个观察在首块时，前段只走一步到 $F$ 的 `preF` 至多一枚。目标柱在前一步刚被使用过，能等待到那一步才动的旧盘只能来自首块未用柱。若首个观察在第二块首步，则按[斜率 16 的两次覆盖计数](research/next/two-trajectories.md)第 4.2 节，分目标柱的起始外柱直达列 `earlyW`、`earlyF` 各至多 $1+[u\le2]$。末次观察在第三块时，同一节给末段外柱间直达列 `last` 上限为二，若该观察恰为 $T$ 则改为三。

##### 3.2 同时出现的路线

以 $UV$ 表示从状态 $U$ 到 $V$ 的一步盘数，$UV_2$ 表示恰两步盘数，均限于当前区段。每个固定柱对的直达数至多一。以下均为整组旧盘的计数上限。

同块内有
$$
 FX+XF\le1,\qquad FW+WF\le1,\qquad XW+WX\le1
$$
（列名 `ax,aw,xw`）。前两式中，从 $F$ 离开者必须在中间新盘动作前到达，而去 $F$ 者只能在该动作后离开原柱，两者会互相阻挡。末式是两柱上不可能直接交换盘。

跨块时，若左条件成立，从 $F$ 直达 $x$ 者必须先于 $X$ 直达外柱者就位，故 $2FX+XW+XF\le2$（`orientl`）。从第三块直接到终点时，用 $XO$ 代替 $XW+XF$ 得 `ord`。右条件成立时反向有 $2XF+WX+FX\le2$（`orientr`）。

两个条件均成立时，$F$ 至 $F$ 的两步盘在离开前端柱以后、到达后端柱以前，必须等待新盘用齐四根外柱，故只能在 $x$ 中转。此类至多一枚。它与 $FX$ 类起柱相同，必须在左侧下一步前同时到达 $x$，故不能共存。反向同样排除与 $XF$ 共存。由此
$$
 FX+XF+FF_2\le1\qquad\text{（列名 or）}.
$$

若左块在观察后至少还余四步，另有
$$
 FX+FW_2+WW+XW\le2\qquad\text{（列名 joint）}.
$$
右块未用柱在左块倒数两步中必被使用，若右块是尾块，则在 $T$ 使用。故左侧观察后的第一、二步时，$FW_2$ 已经离开起柱而尚未到达终柱，只能在 $x$ 或左块未用柱。$WW,XW$ 此时尚在原柱。后三类都只剩一步去同一终柱，因此每个当前柱至多一枚。若有 $FX$，它已压住 $x$，不允许 $XW$，也不允许同一原柱出发的 $FW_2$ 在此时同样到达 $x$。总数仍至多二。

若右块观察序号至少五，反向有
$$
 XF+WF_2+WW+WX\le2\qquad\text{（列名 joint2）}.
$$
具体地，左块未用柱至迟在右块第二步使用，后端 $F$ 在右块第四步或更晚还被使用。故右块第二、三步时，$WF_2$ 正在中转，$WW,WX$ 已直达，三类均从同一原柱只走了一步，各当前柱至多一枚。它们只能占 $x$ 或右块未用柱。如果有 $XF$，它此时仍在 $x$，与 $WX$ 不相容，也不允许 $WF_2$ 在 $x$ 等待同一终柱，故总数仍至多二。

#### 4. 整数核查

[权重文件](research/next32/two_66_weights.txt)每行依次给出四个长度下界、各块观察串、分裂下标和非零权重。分母为 $10^7$，省略项取零。数值线性规划只用于寻找候选权重。复核时用 [check_two_66.py](research/next32/check_two_66.py) 做以下检查。

按观察次序建立单盘轨迹。用 $(U,p)$ 记录当前柱类型和累计步数，枚举下一柱类型 $V$ 与新步数 $p\le q\le15$，按第 3 节的必要条件删去不允许的边。对每条边加入该段的各列贡献乘以非负整数分子，初值为盘数列的权重。每层每个状态只保留最小加权和，因以后允许的移动和费用只依赖当前状态。

分裂下标为零则不加限制。否则按[最小塔高引理](research/next/trajectories.md)在首个观察至终点的全部时刻中选取 $x$ 上 $J$ 盘最少的一刻，落在第 $j$ 个观察之后至下一观察的一段。凡在该段静止于 $x$ 的盘，必从首个观察至终点一直静止在 $x$。在 $j$ 后的区段禁止 $X$ 到 $X$ 的零步边，并单独保留从首个观察到终点一直在 $x$ 的路径。程序要求分裂组覆盖所有 $j$，各下标都单独核查。

在终点逐一验证所得最小加权和至少为 $10^7(16-q)$。对盘求和以后，若非负权重与各列上限的内积为 $C$，则 $\Omega\le C$（这里已除以分母）。对每种第 2 节允许的情形，从四个长度下界都满足的组中选取一组。分裂组须取各下标内积的最大值。程序验证可得
$$
 C<370+B.
$$
由整数性即得 $\Omega-369\le B\le\Delta$。程序共核验 33 组、52 行，逐项结果如下。末列表示各情形先选最优可用组，再取最小的 $10^7(370+B-C)$。

| $r$ | 情形数 | 最小严格余量的分子 |
|---:|---:|---:|
| $\le9$ | 1 | 132142610 |
| 10 | 558 | 11428287 |
| 11 | 341 | 3713916 |
| 12 | 146 | 2547241 |
| 13 | 33 | 125418 |
| 14 | 6 | 22684655 |
| 15 | 1 | 61000654 |

由 (1) 即排除 $n\le66$ 时的全部两次覆盖反例。$\square$

### A51. 五柱整塔至 65 盘的合并稿

这是我的推断，不是文献里的原话。下文为[整塔至 65 盘的合并稿](research/next32/五柱至65盘-合并证明.md)。已执行[总核验器](research/check/verify_65.py)。仍属计算辅助候选证明。

#### 1. 结论及上界

用 $d_5(N)$ 表示整塔转移最短距离，$V_5(n)$ 表示疏散距离，定义见[前一份合并稿](research/next32/五柱至63盘-合并证明.md)。本稿要证
$$
 V_5(n)=32n-1249\quad(55\le n\le64),
 \qquad d_5(N)=64N-2561\quad(56\le N\le65).
$$
两者由 $d_5(n+1)=2V_5(n)+1$ 等价。结合[前段稿](research/五柱汉诺塔-至56盘的最优性证明.md)，这给出五柱整塔至 65 盘的最优性候选证明。

对给定 $n$，将最小 $a=\max(35,n-27)$ 枚盘用五柱整塔转移至一根允许柱，再用其余四根柱疏散 $t=n-a$ 枚盘。此时 $35\le a\le37,\ 20\le t\le27$。由前段构造和 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)，费用为
$$
 (32a-769)+(32t-480)=32n-1249 .
$$

| 整塔 $N$ | 先转移盘数 | 五柱转移 | 四柱疏散 | $V_5(N-1)$ | $d_5(N)$ |
|---:|---:|---:|---:|---:|---:|
| 63 | 35 | 351 | 384 | 735 | 1471 |
| 64 | 36 | 383 | 384 | 767 | 1535 |
| 65 | 37 | 415 | 384 | 799 | 1599 |

#### 2. 最少盘数反例

若 $V_5(n)<32n-1249$ 在 $n\le64$ 内成立，取最小的 $n$ 和一条对应最短路径。前稿排除了 $n\le62$。删盘投影给出每枚盘至多动 31 次。沿用前稿第 2 节的切分，$H$ 是首个终态底盘永久落位的动作，$k$ 是除此盘外已启动的旧盘数，$r=n-k-1$ 是未启动的新盘数。令 $P$ 为截至 $H$ 的费用，$Q,L$ 为 $H$ 后的旧、新盘费用。这里另用 $a_0$ 表示 $H$ 刚结束时停在起柱的旧盘数。则
$$
 P\ge1+V_5(k)+a_0\ge\max(16k-368,32k-1248)+a_0 .
$$
写 $K=\min(k,55)$，直接分 $k\le55$ 和 $k>55$ 代入，得到只须证
$$
 Q+a_0+L\ge 16K-369+32r-480=31+32r-16(55-k)_+. \tag{1}
$$
特别地，令 $\Delta=L-32r+480$，则 $16K-Q-369\le\Delta$ 足够。新盘只用四根外柱。沿用前稿的完整覆盖计数 $b$，按下表逐项排除反例。

#### 3. 每个分支的依据

以下引用的分支证明及相应证书是本稿的组成部分。表中上限均为疏散盘数。

| $b$ | 上限 | 所用结论 |
|---|---:|---|
| 0 | 无 | [首块静止盘高度递推](research/next32/zero-all.md)直接给出 (1) |
| 1 | 无 | [倒推中间块](research/next32/one-all.md)后截断首块，得到 (1) |
| 2 | 66 | [两次覆盖轨迹稿](research/next32/two-66.md)核对 52 行权重和 1086 项盘数、长度条件 |
| 3 | 64 | [三次覆盖稿](research/next32/three-64.md)用[三个长度条件](research/next32/three-length.md)，在长块内部增加观察，保留未用柱上的静止盘 |
| 4 | 64 | [四次覆盖稿](research/next32/four-64.md)把同柱间的两步盘计数与两个方向的直达数放在一起约束 |
| 5 至 7 | 64 | [五至九次覆盖稿](research/next32/middle-64.md)将三盘和六盘两种虚拟转移费用相结合 |
| 至少 8 | 无 | [八次及以上统一稿](research/next32/high-all.md)递归取最小塔高，检查 1602 行权重，并另计第 19 次覆盖以后的动作 |

从两次覆盖起，各稿给出 $16K-Q-369\le\Delta$。其中三至七次覆盖稿直接对 $k$ 给出这个不等式，因 $K\le k$ 也就足够。故所有情形都得到 (1)，与最少盘数反例矛盾。结合第 1 节即得本稿结论。$\square$

#### 4. 复算和范围

从仓库根目录运行[合并核验器](research/check/verify_65.py)。只使用 Python 标准库，不需要搜索权重时用的数值优化软件。

~~~sh
python -B research/check/verify_65.py
~~~

程序检查各稿列出的有限证书、费用合并以及上界构造。论文中使用的路径分类、删盘投影、容量和换柱论证仍须独立审读。该结果没有给出所有盘数的五柱最优性证明。若要把同一斜率推至其自然端点整塔 84 盘，尚需补全两至七次覆盖的相应下界。

### A52. 两次和四次完整覆盖取消盘数上限

这是我的推断，不是文献里的原话。下文先合并[两次覆盖的长块](research/next32/two-long.md)和[两次覆盖的其余情形](research/next32/two-all.md)，再给[四次覆盖的统一界](research/next32/four-all.md)。三份计算辅助候选证明各附独立整数核验。

#### 1. 只需处理三类长块

沿用[前稿第 1 节](research/next32/two-66.md)。在第一根允许柱 $x$ 的底盘 $D$ 永久固定时刻 $H$ 切分，$D$ 的来柱记为 $u_0$。已启动的其余 $k$ 枚盘称为旧盘，余下 $r$ 枚更大的盘称为新盘。记 $P$ 为截至 $H$ 的费用，$Q,L$ 为此后旧盘和新盘的费用。由前段界和最小性，
$$
 P\ge16k-368+16(k-55)_+,\qquad n=k+r+1 .
$$
每枚盘至多动三十一步。任选 $\min(k,55)$ 枚旧盘，只留下其中 $H$ 以后走 $q\le15$ 步的盘，得集合 $J$。定义
$$
 \Omega=\sum_{d\in J}(16-q_d),\qquad \Delta=L-32r+480 .
$$
则 $Q\ge16\min(k,55)-\Omega$，故只须证
$$
 \Omega-369\le\Delta . \tag{1}
$$

新盘限用 $A,B,y,z$。将 $y,z$ 按末用先后命名，较早的末用时刻记为 $T$。在截至 $T$ 两次完成四柱覆盖的动作之前切开，三块长度依次为 $u,v,w$，另有 $T$ 后的尾块。每块都有一根未用柱，且相邻块的未用柱不同。设落在 $y,z$ 的两组新盘为 $S,E$，枚数为 $s,e$。尾块才启动的有 $h$ 枚，另记 $j=e-h$。

按[前稿第 2.1–2.2 节](research/next32/two-66.md)，截至 $T$ 至多启动十二枚，故 $h\ge r-12\ge2$。有 $e\le6,\ s\le9$，因此 $r\in\{14,15\}$，$s\in\{8,9\}$，$e\ge5$。设 $S$ 盘中在第二块始终停在该块未用柱上的有 $t$ 枚。用 $f(l)=2^l-1$，有
$$
 s-5\le t\le4,\quad u,w\ge f(t),\quad
 v\ge f(s-t)-2f(6-t),\qquad L_S\ge2f(t)+f(s-t).
$$
其中第三项由前稿式 (3) 给出，因为首块及倒放的第三块各至多启动六枚。尾长至少 $f(h)2^j\ge2^{e-1}\ge16$。

若 $s=8$，则 $r=14,e=6$。尾块上限表只允许 $(h,j)=(2,4),(3,3)$，于是 $L_E\ge\Phi_4(j)+f(h)2^j\ge57$。两种 $t$ 均给 $L_S\ge45$，故 $\Delta\ge134$。若 $s=9$，在四柱新盘投影中插入六枚最小盘，在四块前各移一次六盘塔，每次至多十七步，得 $L\ge V_4(r+6)-68\ge32r-356$，故 $\Delta\ge124$。

下表列出长度下界和观察序号。观察取所列新盘动作刚结束时，序号在每一块内重新从一数起。

| 类别 | $(s,t)$ | $(u,v,w,\text{尾长})$ 逐项至少 | 首块 | 第二块 | 第三块 | 尾块 | $\Delta$ 至少 |
|---|---|---|---|---|---|---|---:|
| A | $(8,3)$ | $(7,17,7,16)$ | 3,5 | 5,7,9 | 3,5 | 5,7,9 | 134 |
| B | $(8,4)$ | $(15,9,15,16)$ | 5,7,9 | 5,7 | 5,7,9 | 5,7,9 | 134 |
| C | $(9,4)$ | $(15,25,15,16)$ | 5,7,9 | 5,7,9 | 5,7,9 | 5,7,9 | 124 |

#### 2. 相邻两块之间的合塔

加上起点 $H$ 和全路径终点。在其余每次观察处，旧盘只可能处于 $x$、该块未用柱和当步避开的另一外柱，分别记作 $X,W,F$。终点状态为 $X$ 或 $O$，其中 $O$ 合并 $y,z$。

只在第二块末次观察至第三块首次观察、第三块末次观察至尾块首次观察这两个区间作以下划分。固定一个区间。对每枚 $J$ 盘记两个端点从 $H$ 算起的累计步数为 $p,q'$，区间步数为 $m=q'-p$。左端时已经用齐外部四柱，且 $H$ 时 $x$ 上没有旧盘，故逐盘 $p\ge1$。

令 $X_0$ 为左端在 $x$ 上的全体 $J$ 盘。其中区间内不动者形成底部的一段。若有不动者，取其中最小的盘为 $d_*$。否则取固定底盘 $D$ 为 $d_*$。区间内 $d_*$ 一直留在 $x$ 上。令 $a$ 为 $X_0$ 中动过的盘数，它们是塔顶连续的 $a$ 枚，全部小于 $d_*$。

选取集合 $Y$，由以下两类盘组成。

1. 左端在 $W$、右端在 $X$ 的盘。
2. 两端都在各自块的 $W$，且比 $d_*$ 小的盘。

第一类最终到达 $x$，必小于一直在 $x$ 上的 $d_*$。第二类称为小盘。其余两端均为 $W$ 的盘称为大盘。记 $l=|Y|,\ z=a+l$，并定义
$$
 R=\sum_{X_0\cup Y}(16-p) .
$$

##### 2.1 小盘合塔

若 $z\le20$，有
$$
 R\le369+D_5(z). \tag{2}
$$
这里 $D_5(z)$ 是将五柱上的一座 $z$ 盘塔按指定分配摆到两柱的上界，允许目标之一为原柱。按[零覆盖稿第 3.3 节](research/next32/zero-all.md)取
$$
 D_3(i)=2^i-1,\qquad
 D_b(0)=0,\qquad D_b(i)=\min_{0\le j<i}(2D_b(j)+D_{b-1}(i-j)),\quad b=4,5 .
$$
从 $X_0\cup Y$ 全体在 $x$ 的整塔出发。只有顶上 $a+l$ 枚需要重新分配，就能在这批盘上得到左端的真实状态。再倒放至 $H$。这批盘都小于 $D$，故在 $H$ 时均避开 $x,u_0$，所得路径完成一次五柱疏散。用 $V_5(i)\ge16i-369$ 即得 (2)。相同论证允许只选取 $Y$ 的任意子集。

因此有三个分支，均写成可以按盘相加的形式。

| 分支 | 条件 | 上界 |
|---|---|---|
| 0 | $0\le z\le10$ | $10R-31z\le3690$ |
| 1 | $11\le z\le20$ | $R-8z\le320$ |
| 2 | $z\ge21$ | $R-15z\le180,\quad -z\le-21$ |

前两行用递推得到的 $10D_5(z)\le31z$ 和 $D_5(z)=8z-49$，分别限于各自范围。第三行中，若 $a\le20$，取 $Y$ 中 $20-a$ 枚，利用 $D_5(20)=111$ 得这部分与 $X_0$ 合计至多 $480$，剩下每枚因 $p\ge1$ 至多贡献十五，故 $R\le480+15(z-20)$。若 $a>20$，直接倒放 $X_0$ 只收至多 $369$，于是 $R\le369+15l\le180+15z$。

##### 2.2 大盘的四柱转移

所有大盘在整个区间都不能使用 $x$，因为 $d_*$ 较小且始终未动。而两端的 $W$ 是不同柱，所以将任意一部分大盘单独投影，便是一次四柱整塔转移。由 $\Phi_4(i)\ge8i-31$，只取正贡献盘可得
$$
 \sum_{\text{大盘}}(8-m)_+\le31 . \tag{3}
$$

这一步与合塔同时使用。实际路径为每个 $W$ 到 $W$ 的盘确定了大小类别。核验时允许自由选择两者之一，每种选择都要通过核验。两个区间分别选取分支，共九种组合。

#### 3. 逐边计费及核查

沿用[前稿第 3 节](research/next32/two-66.md)的零步、一步限制以及各项费用列。这里各次跨块观察的左、右条件都满足。程序只在左侧至少还余四步时用 `joint`，只在右侧观察序号至少五时用 `joint2`。基础列还包括盘数至多 55、$X$ 塔向 $H$ 的疏散、空闲外柱的正反向疏散、固定起终柱对计数、两外柱至 $X$ 的计数、首块直达及同块和跨块的合并计数。未使用前稿的最小塔高分裂。

对第 2 节指定的两个跨块区间，加上该分支表和 (3) 的列。对左、右状态为 $U,V$ 的单盘转移，若 $UV=WX$ 或被标为小盘的 $WW$，记 $\eta=1$，否则为零。$R,z$ 的逐盘贡献是
$$
 (16-p)([U=X]+\eta),\qquad [U=X,\ m>0]+\eta .
$$
各列的贡献及上限允许为负，所有权重均非负。

每一类及分支组合给出一行整数分子，公分母 $10^7$。在层间用状态 $(U,p)$ 记录当前柱类型和累计步数，逐边计算各列贡献与权重分子的内积，初始时另付盘数列。每层每个状态只保留最小费用，因为以后可用的边和费用只看此状态。终点累计步数为 $q$ 时，核验所得最小费用至少为 $10^7(16-q)$。这样对真实各盘求和再代入各列上限，就得到 $\Omega$ 的上界。两个区间可能共享同一枚盘，逐边核验针对这枚盘的整条轨迹，不会把它的总步数重复扣除。

运行以下命令可复核全部 27 行。

~~~powershell
python -B research/next32/check_two_long.py
~~~

| 类别 | 九行中最大的 $10^7(\Omega-369)$ 上界 | 取整后的 $\Omega-369$ 上界 | 所需上界 |
|---|---:|---:|---:|
| A | 1310707142 | 131 | 134 |
| B | 1260232853 | 126 | 134 |
| C | 1228065828 | 122 | 124 |

由整数性，每类都满足 (1)，故排除所有 $b=2,\ r\ge14$ 的最少盘数反例。$\square$

#### 两次覆盖中至多十三枚新盘

#### 1. 命题和记号

若 $V_5(n)\ge32n-1249$ 存在反例，取最少盘数及相应的最短路径。本文证明它不能同时有两次完整覆盖和至多十三枚新盘。

沿用[前稿](research/next32/two-66.md)的切分和全部符号。在第一根允许柱 $x$ 的底盘固定时刻 $H$，其他已启动的旧盘数为 $k$，未启动的新盘数为 $r=n-1-k$。旧盘、新盘的后续费用分别为 $Q,L$。任取 $\min(k,55)$ 枚旧盘，只保留其中 $H$ 后步数 $q\le15$ 的盘组成 $J$。按前稿第 1 节，
$$
 P\ge16k-368+16(k-55)_+,\qquad
 \Omega=\sum_{d\in J}(16-q_d),\qquad \Delta=L-32r+480.
$$
所以仍只须证 $\Omega-369\le\Delta$，盘数列的上限统一改为 55。每盘仍至多动 31 次。

四柱投影中，起柱为 $A$，终点清空 $A,B$。新盘中终落 $y,z$ 的两批为 $S,E$，盘数为 $s,e$。$y$ 的末用时刻 $T$ 较早。在两次用齐四柱的动作之前切分，截至 $T$ 得到三块，实际长度为 $u,v,w$，另有 $T$ 后的尾块。不用的柱依次记为 $a,p,c,y$。前两块共启动 $m$ 枚，第三块新启动 $d$ 枚，尾块新启动 $h$ 枚，所以 $r=m+d+h$。采用前稿第 2 节全部必要条件，并增加下面的限制。

#### 2. 十二枚新盘

##### 2.1 若 $h=1$，则 $u+v>8$

否则前两块合计至多启动五枚，因为在四柱上启动第六枚以前至少要 $V_4(5)=8$ 步。故 $d=11-m\ge6$，只可能 $d=6,m=5$。按[前稿第 2.1 节](research/next32/two-66.md)的三柱计数，第三块若启动六枚，所有此前已启动的盘必须停在未用柱 $c$。这五枚从 $A$ 到 $c$ 的四柱整塔转移至少需要 13 步，矛盾。

##### 2.2 若 $h=0$，则 $v\ge5$

反设 $v\le4$。设第一、第二块各启动 $m_1,m_2$ 枚，$m=m_1+m_2$。则 $m_1\le6,m_2\le3$。先排除 $p=A$。此时 $m_2=0$，故 $m_1=d=6$，第一批六枚在第三块开始时都须停在 $c\ne A$。若 $a=c$，单是让六枚进入 $c$ 就已超过第二块长度。若 $a\ne c$，首块结束时 $A,a$ 都没有这六枚盘，因为第二块不用 $A$，且它们在第三块开始时已全部位于 $c$。在首块交换 $A,a$ 就拼成从 $a$ 到 $c$ 的六盘三柱整塔转移，矛盾。

故 $p\ne A$。第二块停在 $p$ 上的盘数记为 $t$，第三块停在 $c$ 上的盘数记为 $t_c$。由于 $m\le9$，有 $d\ge3$，因而 $c\ne A$。以前稿第 2.1 节的拼接得 $t,t_c\le5$。若 $d=6,5$，则 $m=6,7$，分别要求 $m-t_c\le0,1$，均矛盾。故只余 $d=3,4$。

- $d=3$ 时 $m=9$，故 $m_1=6,m_2=3$。在至多四步内启动三枚，必须把此前所有盘冻结在未用柱，因为三枚自身需要四个柱对段，任何留在活动柱内的小盘必须在段间移动。这样 $t=6$，不可能。
- $d=4$ 时 $m=8$。若 $m_2=3$，同理有 $t=m_1=5$。若 $m_2=2$，第二块至少需要 $1+2^{m_1-t}$ 步，所以 $m_1=6$ 给 $t\ge5$。这两种情形下，第三块所用三柱内均有至少五枚已启动的小盘，因为 $p\ne c$。但启动四枚要求至多三枚，仍矛盾。

##### 2.3 若 $h=0,w\le4$，则尾块至少七步

此时 $1\le d\le3$，下限由 $m\le11$。由于 $m\ge9$，有 $p\ne A$。若 $d=2$ 或 $3$，第三块至少需要 $1+2^{10-5}=33$ 步或 $1+3\cdot2^{9-5}=49$ 步，均不可能。

因此 $d=1,m=11$，第二块必有 $t=5$ 枚停在 $p$。第三块启动的唯一新盘为全体最大盘，它只动一次，且从 $A$ 去 $y,z$ 之一。事实上，首次到允许柱即可删除最大盘的后续动作，若先去禁柱 $B$，略去这一步并互换后续的 $A,B$ 即可缩短路径。

最大盘首动时，除 $c$ 以外的小盘必须齐聚在第三根活动柱。这根柱必为 $p$，否则第二块停在 $p$ 的五枚盘都得在第三块先行离开，已有五步。故 $\{p,c\}$ 包含 $B$。若 $p=B$，此刻 $p$ 上至少有 $11-t_c\ge6$ 枚小盘。若 $c=B$，第三块开始时在 $p$ 之外的六枚中至多三枚能在最大盘首动以前移到 $p$，故至少三枚停在 $c$。前一种情况在第三块内至多再用 $w-1\le3$ 步移走 $B$ 上的盘，后一种情况第三块根本不用 $B$。因此在 $T$ 时 $B$ 上至少还有三枚。它们在尾块要做 $B\to z$ 的三柱整塔转移，故至少七步。

#### 3. 十三枚新盘

##### 3.1 尾块至少启动两枚

已经有 $h>0,\ e\le6,\ 7\le s\le9$。按[前稿第 2.2 节](research/next32/two-66.md)，$p\ne A,y$，所有 $S$ 盘均在前两块已启动，且第三块中没有一枚能留在 $c$，因为 $c\ne y$。若 $d\ge2$，第三块所用三柱中至少有七枚已启动的小盘，违反三柱计数。

若 $h=1$，则 $m+d=12$，只有 $d=1,m=11$。此时第二块停在 $p$ 的全部新盘共五枚。第三块唯一新启动盘首动时，除 $c$ 外的小盘都齐聚在一柱，特别是全部 $S$ 盘。该柱只能为 $y$，否则此后还须将至少七枚 $S$ 盘整塔做三柱转移。因此在第二块停在 $p$ 的五枚盘，首块先从 $A$ 到 $p$，第三块又从 $p$ 到 $y$。两次三柱整塔转移要求最小者至少走 $16+16=32$ 步，矛盾。

##### 3.2 三种 $s$ 值

- $s=9,e=4$ 时，按前稿式 (2)、(3)，四块长度依次至少为 $(15,25,15,8)$。
- $s=8,e=5$ 时，第二块停在 $p$ 的 $S$ 盘有三枚或四枚。前稿式 (3) 对应的中块下界分别为 $31-2\cdot7=17$ 和 $15-2\cdot3=9$。尾块由 $h\ge2$ 和式 (2) 得至少 24 步。故四块长度至少为 $(7,9,7,24)$。
- $s=7,e=6$ 时 $h=2,3$，因而尾长至少 48 步，$L_E\ge57$。若 $u,v,w$ 中任一项不大于四，则 $L_S\ge37$。若 $v\le4$，还有 $u,w\ge15$。

证明最后两项。设第二块停在 $p$ 的 $S$ 盘有 $t$ 枚，$2\le t\le4$。若 $u\le4$ 或 $w\le4$，则只能 $t=2$，故 $L_S\ge2\cdot3+31=37$。再设 $v\le4$。若 $t=4$，则 $u,w\ge15$，且 $L_S\ge2\cdot15+7=37$。

若 $t\le3$，仅看 $S$，第二块中有至少四枚活动盘。若其中至少两枚在第二块才启动，则恰有两枚时至少另外两枚活动小盘要在柱对段之间整塔转移，至少花五步。恰有三枚时至少还有一枚小盘在四个柱对段之间移动，至少花七步。启动更多则单是启动费用就超过四步。因此第二块至多启动一枚 $S$ 盘。第三块不能再启动 $S$ 盘，故首块已启动至少六枚 $S$ 盘，单看它们已有 32 步。倒放 $S$ 的整塔投影后，首末两块的论证对称，故第三块也至少有 32 个 $S$ 盘动作。所需结论成立。

#### 4. 合并计费

仍用前稿的 $\Delta$ 下界 $B$，对 $s=7,r=13$ 的指定短块情形先把 $L_S$ 下界提高到至少 37。将前稿的 33 组权重以及[新增的 17 组 44 行权重](research/next32/two_all_weights.txt)一并按前稿第 3–4 节检验。这里只改盘数上限和新盘长度条件，没有新增旧盘计数列。

[检验程序](research/next32/check_two_all.py)调用前稿的逐行检查函数。对每个条件，从适用的组中选出最小费用上界 $C$，分裂组内取所有分裂下标的最大值。下表末列是 $10^7(370+B-C)$ 的最小值。

| 新盘数 | 情形数 | 最小严格余量的分子 |
|---:|---:|---:|
| $\le9$ | 1 | 132142610 |
| 10 | 558 | 11428287 |
| 11 | 341 | 12901684 |
| 12 | 139 | 894222 |
| 13 | 23 | 9675542 |

全部为正，故 $\Omega\le C<370+B$，整数性给 $\Omega-369\le B\le\Delta$。这就排除两次覆盖且 $r\le13$ 的最少盘数反例。结合[四个长块](research/next32/two-long.md)排除 $r\ge14$，即得到全部两次覆盖的结论。$\square$

#### 四次覆盖统一界

#### 1. 目标与截断

**命题。** 若五柱疏散不等式 $V_5(n)\ge32n-1249$ 存在最少盘数反例，则它的最短路径不可能有四次完整覆盖。

沿用[四次覆盖稿](research/next32/four-64.md)的记号。固定第一根永久落下底盘的允许柱 $x$，时刻为 $H$。疏散盘数 $n=k+1+r$，其中旧盘 $k$ 枚，新盘 $r$ 枚。令 $P$ 为截至 $H$ 的费用，$Q,L$ 为此后旧盘、新盘费用。按反例盘数的最小性，各盘至多走 31 步。由 $k<n$ 和[已证斜率 16 下界](research/五柱汉诺塔-至56盘的最优性证明.md)，
$$
 P\ge1+V_5(k)\ge16k-368+16(k-55)_+ .
$$

设旧盘在 $H$ 后的步数为 $q$。只选取 $q\le15$ 的盘，若仍多于 55 枚则任取其中 55 枚，所得集合为 $J$。这最后一步至多舍弃 $(k-55)_+$ 枚正贡献盘，每枚贡献不超过 16。于是
$$
 16k-Q\le\Omega+16(k-55)_+,\qquad
 \Omega=\sum_J(16-q),\qquad\Delta=L-32r+480.
$$
只须证 $\Omega-369\le\Delta$。这使以下计算对所有 $n$ 只需盘数上限 55。

#### 2. 新盘的五块及一个长度限制

新盘在 $A,B,y,z$ 四柱移动，$T$ 为其中较早末用的允许柱 $y$ 的末用时刻。在每个完整覆盖动作之前分块，至 $T$ 含该步共五个非尾块，长度 $\ell_1,\ldots,\ell_5$。每块用至多三柱，下一块首步与前一块合用四柱。相邻新盘动作不能在同一柱对上往返，否则可删去。

先记录[三次覆盖稿第 1 节](research/next32/three-64.md)及[长度条件](research/next32/three-length.md)中同样适用于五块的限制。

- 若 $r\ge12,13,14,15$，则五块步数之和分别至少 $17,25,33,41$。因为若截至 $T$ 全部新盘已启动，至少需要 $V_4(r-1)+1$ 步，否则由[尾段计数](research/next32/two-56.md)式 (2)，最终在 $z$ 的盘至多六枚，其余至少 $r-6$ 枚已经整塔转移到 $y$。
- 任取一块，设其前后至 $T$ 的步数较小者为 $a$，较大者为 $c$。若 $a\le2,c\le16$ 或 $a\le4,c\le8$，则 $r\le13$。若 $a\le4,c\le16$，则 $r\le14$。所引长度条件只要求被选中的一段至多使用三柱。

再补一项。

**引理。** 若 $\ell_3+\ell_4+\ell_5\le6$，则 $r\le14$。

**证明。** 记第一、二块未用的柱依次为 $u,p$。因第二块首步必须引入第一块未用柱，$u\ne p$。当 $p\ne A$ 时，选任意一组新盘，删除其中在第二块停于 $p$ 的盘，再把第一块中 $u,p$ 的名称互换。接口处所余盘不占这两柱，第一块起柱 $A$ 不变，故前两块拼成只用三柱的路径，保留盘的逐盘移动次数不变。

若所有新盘都在 $T$ 前或当步启动，记前两块共启动 $m$ 枚。有 $m\le11$。当 $p=A$ 时只有第一块能启动，至多六枚。当 $p\ne A$ 时，第二块停在 $p$ 的盘在第一块完成三柱整塔转移，至多五枚，删去它们后由上述拼接又至多启动六枚。这两项均因三柱六盘转移要求最小盘至少走 32 步。若 $r\ge15$，则 $m\ge r-6\ge9$。后三块至多六步，故这 $m$ 枚中有一枚始终静止。它比未启动的 $r-m$ 枚盘都小，所在柱不能被这些盘使用。于是后三块对 $r-m$ 枚盘至多用三柱，启动四枚已需八步，矛盾。

若 $T$ 后还有新盘启动，反设 $r\ge15$，则终落 $y$ 的盘组成的集合 $S$ 至少有九枚。只看 $S$，最大的盘不能在第一块启动，因为三柱至多启动六枚。它在第二块结束时已在 $y$，否则从终点倒放至它首次移动就要至少 $V_4(8)+1>6$ 步。因此 $p\notin\{A,y\}$。设第二块停在 $p$ 的 $S$ 盘共 $t$ 枚。它们须在后三块完成从 $p$ 到 $y$ 的整塔转移，故 $\Phi_4(t)\le6$，即 $t\le3$。其余 $|S|-t$ 枚经拼接在三柱上启动最大盘，故 $|S|-t\le6$。只能 $|S|=9,t=3$。后三块中至少 $\Phi_4(3)=5$ 步用于这三枚，余下六枚最多再走一步。这一步若存在，不能使用 $p$，因起初这六枚均不在 $p$，最终全在 $y$。故拼接后这六枚完成三柱整塔转移，仍与 31 步上限矛盾。$\square$

#### 3. 插入盘的预算

与[四次覆盖稿第 1 节](research/next32/four-64.md)相同，记插入三盘或六盘时的保证节省为 $S_3,S_6$，则
$$
 \Delta\ge\max\{90+S_6,\ 98+16(15-r)+S_3\} . \tag{1}
$$

按[至 62 盘稿第 2 节](research/next32/middle-62.md)合用单块节省和相邻两块节省。三块长度全都不超过二时，另用[虚拟六盘稿](research/next/virtual-six.md)的三块节省 $28-3a$，这里 $a$ 是其中二步块的个数。若用前三块，则第五块的单独节省可相加。若用后三块，第一块的单独节省也可相加。因为三块节省用四次转移，另取的单块用其余两次。各个方案中取节省最多者。

此外，末三块长度恰为 $(2,2,3)$ 或 $(3,2,2)$ 时，六盘节省至少 17 步。核验器复用[虚拟六盘核验器](research/next/check_virtual_six.py)的四柱图距离。按同一递推从第一对柱 $\{0,1\}$、初始虚拟塔位于 0 出发，依次加入非重复的动作柱对。与本块合用四柱时切到下一块，分块长度必须吻合指定三元组。两种长度各有 1152 个规范化序列，每种序列的任意终止塔柱均检查费用不超过 $4\cdot17-17=51$。因此在 (1) 中可用此节省。

#### 4. 在第二步或第三步补充观察

第一块不补观察。其余块先在各块首步完成时观察，再按下表在块内增加观察。最初的观察为 $H$，最终的观察为全路径终点。表中 $\ell$ 是块长下界，真实块长可更大。

| $\ell$ | 在本块第几步观察 | 块内区段标记 | 最后剩余长度下界 |
|---:|---|---|---:|
| 1 | 1 | 无 | 1 |
| 2 | 1 | 无 | 2 |
| 3 | 1、2 | $-1$ | 2 |
| 4 | 1、3 | $-2$ | 2 |
| 5 | 1、3、4 | $-2,-1$ | 2 |
| 6 | 1、3、5 | $-2,-2$ | 2 |

最后剩余长度从本块的最后观察动作本身算起。这一部分到下一块首步合用四柱，或到终点时所有外柱均须再用或清空。故从上一块最后观察到下一块首步，以及末段至终点，都能用原先的完整覆盖计数，标为正段，正号还包括 $H$ 到第二块首步。块内相邻观察相隔一步或两步，标为负段。

记各段依次以 $i=1,\ldots,e$ 编号，单盘本段步数为 $m_i$，截至段末累计为 $p_i$。用 $x$ 表示固定底盘柱，$w$ 为本块未用柱，$f$ 为观察当步避开的另一外柱。一块仅一步时任选一根未用柱为 $w$。终态用 $x,o$，其中 $o$ 合并 $y,z$。初态单列为 $h$。对正段，两端均在 $x$ 才能零步。对负段，两端同在 $x$ 或同在 $w$ 才能零步。以上同柱情况均不能只走一步。

以下各列对 $J$ 求和。除盘数列 *n* 上限为 55，其余列均以段号为前缀。记 $g_a(m)=(a-m)_+$（$a=2,4,8,16$），另记 $g_3(m)=[m\le3], g_{-2}(m)=[m=2]$。以下列中 $a=2$ 都只用于步数至少一的情形。

| 标签 | 单盘贡献 | 上限 |
|---|---|---|
| X:$a$ | 末端在 $x$ 时 $g_a(p_i)$ | $a=2,3,8,16,-2$ 时分别为 $3,9,97,369,6$ |
| L:$u$:$a$、R:$u$:$a$ | 前端或后端在 $u=w,f$ 时 $g_a(m_i)$，负段不取 $w$ | $a=2,3,4,8$ 时分别为 $3,9,21,97$ |
| $u$:$v$:$a$ | 起终单柱分别为 $u,v$ 时 $g_a(m_i)$，不取 $x$ 到 $x$ 及负段的 $w$ 到 $w$ | $a=2,4,8,-2$ 时分别为 $1,9,49,3$ |
| in:$a$ | 外柱到 $x$ 时 $g_a(m_i)$，不取首段 | $a=4,-2$ 时分别为 $16,5$ |
| early:$v$ | 首段直达 $v=w,f$ | 首块至少三步时 1，否则 2 |
| early2 | 首段至多两步到外柱 | 首块至少五步时 9，否则 18 |

计数见[至 62 盘稿第 3 节](research/next32/middle-62.md)、[大覆盖稿第 3 节](research/next32/many-64.md)和[三次覆盖稿第 2 节](research/next32/three-64.md)。补充说明如下。

- 固定两柱的八步权重来自任取 $d\ge1$ 枚盘的整塔转移费用 $2V_5(d-1)+1\ge8d-49$。起终实际同柱时，若使用该列，中间须为新盘腾空该柱，前后两次疏散合计至少 $2V_5(d)\ge8d-42$。只需投影到步数不足八的盘。
- 在 $-1$ 段，两次观察用到同一组三柱中的不同柱对。前端 $f$ 在后一次动作时被使用，后端 $f$ 在前一次动作时被使用，故两端 $f$ 的疏散计数仍成立。此时允许从 $f$ 一步直达另一 $f$。在 $-2$ 段，两端 $f$ 都在中间动作时被使用，故 *f:f:2* 上限改为零。两类负段都允许 $w$ 静止，所以所有依赖 $w$ 必须腾空的列均已撤去。

#### 5. 直达的先后次序

只在非首段计。用 $D$ 表示从 $f$ 直达 $x$ 的盘数，$U$ 为 $x$ 直达外柱数，$F$ 为 $f$ 直达外柱数。始终 $D\le1,U\le2,F\le2$。

- 负段的 *cross* 为 $D$ 加上从 $x$ 直达后端 $f$ 的盘数，上限为 2。在 $-2$ 段改为 1，因为前者必须早于中间动作，后者必须晚于该动作，二者兼有则前者压住后者。
- 正段中不含首末段时，*weak* 为 $D+U$，*fout* 为 $F$。剩余长度下界为 1 时取上限 3 和 2；下界为 2 时取上限 2 和 1。确实，前端 $f$ 必须在剩余部分第二步前腾空，而目标外柱中至少一根在第二步或之后仍要使用。故 $F\le1$，且 $D=1$ 时至多一枚 $U$ 盘能赶在该盘到达 $x$ 前离开。
- 末段 *last* 为外柱至外柱直达数，*orient* 为 $2D+U$。若剩余长度下界为 1，分别用 3、4，否则用 2、2。前一个上限见[末段论证](research/next/two-42.md)。若至少两步，$y,z$ 的新盘末用时刻都不早于剩余部分的第二步，从而 $D=1$ 时 $U=0$，且 $F=0$。故末段 *f:o:2* 的上限从 2 改为 0。另取 *x:o:2* 上限 2。

#### 6. 分档和核验

首块取 $1$–$2,3$–$4,\ge5$ 三档。其余各块先取 $1,2,3,\ge4$ 四档，共 $3\cdot4^4=768$ 类。若某类没有直接通过，将其中每个 $\ge4$ 细分为 $4,5,\ge6$。第 4–5 节的观察及计数用各档下端，第 2 节的长度排除用各档上端。第 3 节节省取上端，长度不设上限或在五步以上时保守地取零。对各类中能由第 2 节保证的 $r$ 上限代入 (1)，得预算 $B\le\Delta$。若无上限，只用 $90+S_6$。

首个 $H$ 后观察至终点，取 $x$ 上的 $J$ 盘数最少的时刻，落在第 $j$ 次和第 $j+1$ 次观察之间，$1\le j<e$。按[最小塔高论证](research/next32/three-64.md)，单盘要么从第一次观察至终点静止于 $x$，要么在这个间隔不能静止于 $x$。**负段中的 $w$ 始终允许静止。**

证书首项是各段的正负号串，第二项为 $j$，再列出非零权重的整数分子，公分母 $10^6$。程序分上面两种情况，对每个位置和累计步数保留最小加权费用，所取边允许的必要条件见第 4 节。对所有终态检查该费用至少 $16-p_e$。上限为零的直达列也照常计入单盘费用，实际路径的该列总贡献必为零。故程序可对同一正负号串复用单盘不等式，在具体长度档中另算上限。

运行 **python -B research/next32/check_four_all.py**。寻找权重使用了 NumPy 和 SciPy，核验仅使用 Python 标准库。程序核对 251 行权重。对每个长度档及每个 $j$，在适用行中取权重乘各列上限总和最小者，记为 $A$。有 20 类需要细分，最终共核验 838 类。直接通过及细分后通过的两组中，$370+B-A$ 的最小值分别为 $75576/10^6,1356204/10^6$。于是
$$
 \Omega\le A<370+B\le370+\Delta.
$$
由整数性得 $\Omega-369\le\Delta$，排除四次完整覆盖的最少盘数反例。$\square$

### A53. 三次覆盖至疏散 66 盘

这是我的推断，不是文献里的原话。以下[计算辅助候选证明](research/next32/three-66.md)按所有可能的新盘数复核尾部短块的预算，使用 204 行权重。

#### 1. 目标与两端的长度条件

设 $V_5(n)<32n-1249$ 在 $n\le66$ 时成立，取最少盘数反例的最短路径。每枚盘至多移动三十一次。沿用前稿的 $k,r,H,T$ 及 $S,E$，令 $s,e$ 为最终分别落在 $y,z$ 上的新盘数，$h$ 为尾块才启动的盘数。取任意 $K=\min(k,55)$ 枚旧盘，保留 $H$ 以后走至多十五步的盘集 $J$。写
$$
 \Omega=\sum_{d\in J}(16-q_d),\qquad \Delta=L-32r+480 .
$$
其中 $q_d$ 为盘 $d$ 在 $H$ 后的费用。按[统一归约](research/next32/high-all.md)第 1 节，只需 $\Omega-369\le\Delta$。

假定三次完整覆盖，令四个非尾块的长度依次为 $u,v,w,t$，末块截至 $T$。由[三个长度条件](research/next32/three-length.md)，限制任一块前后的总步数。另由[三次覆盖前稿](research/next32/three-64.md)式 (2)，当 $r\ge12,13,14,15$ 时，四块总长分别至少 $17,25,33,41$。还有
$$
 r\ge13,14,15\quad\Longrightarrow\quad
 \min(u+v+w,v+w+t)\ge13,17,21\ \text{（依次）}.
$$
若 $h=0$，首块和末块各至多启动六枚盘。因此前三块或后三块中至少启动 $r-6$ 枚，费用分别至少 $V_4(r-7)+1$。这里将后三块新启动的盘单独投影，从起柱整塔开始。若 $h>0$，则 $s\ge r-6\ge7$。按前稿第 2 节的三柱尾块计数，对 $S$ 正放或倒放，最后一块都不能新启动任何 $S$ 盘，故同一估计仍成立。

#### 2. 两个短尾情形

**若 $w+t\le4$，则 $r\le13$。** 反设 $r\ge14$。若 $h=0$，前两块至多启动 11 枚，见[两次覆盖稿](research/next32/two-66.md)第 2.1 节。末两块至少启动三枚，至多启动三枚，因为四柱上启动第四枚需 $V_4(3)+1=5$ 步。如果这三枚的动作使用全部四柱，则此前所有已启动盘都必须在此期间至少移动一次，超出四步。如果只用三柱，它们自身需要四步，已占满末两块。但第三块与第四块首步合用四柱，矛盾。

若 $h>0$，则 $s\ge8$。全部 $S$ 盘在前两块已经启动，否则最大的 $S$ 盘在末两块首次移动，随后还要把所有较小盘放到上面，至少需要 $s$ 步。首块至多启动六枚，故第二块未用柱 $p$ 不是 $A$。也不可能是 $y$，因为最大的 $S$ 盘不能在首块移动，若在末两块才到达 $y$，同样至少需要 $s$ 步。

设第二块停在 $p$ 的 $S$ 盘有 $j$ 枚。它们在末两块完成 $p$ 到 $y$ 的四柱转移，故 $\Phi_4(j)\le4$，即 $j\le2$。删去这 $j$ 枚，在首块交换未用柱和 $p$，拼成一条不使用 $p$ 的三柱路径。其余 $s-j$ 枚在前两块全部启动，故 $s-j\le6$。只剩 $s=8,j=2$。末两块至少三步用于这两枚，余下六枚至多只差一步到达 $y$。这一步若有，起终柱都不是 $p$，仍可在原三柱上完成。于是六枚盘完成三柱整塔转移，最小者至少移动 32 次，矛盾。

**若 $v+w+t\le4$，则 $\Delta\ge158$。** 第 1 节给 $r\le12$。当 $r\le11$，虚拟三盘的标准下界已给 $\Delta\ge167$。若 $r=12$，首块只能启动六枚，因此 $h=0$ 不可能。若 $s\ge7$，对 $S$ 倒放，最后一块不能再启动任何盘，前三块至少需要十三步。故 $s=e=6$。这两批的费用分别至少为 $\Phi_4(6)=17$ 和[尾块计数式 (2)](research/next32/two-66.md)给出的 45。于是 $\Delta\ge62+480-384=158$。

#### 3. 首块至多两步盘

按[四次覆盖稿](research/next32/four-all.md)使用首个覆盖动作刚结束时在外柱、且从 $H$ 算走至多两步的盘数列。首块长至少五步时上限为九。补证长三或四步时上限为十。

在首块第二步刚结束时观察。首块未用柱记为 $a$，当步避开的活动柱记为 $f$。首个覆盖动作避开的两柱均为首块的活动柱。在第二步位于 $x,a$ 的计数盘此后还须各走至少一步。从这两柱直达两根目标柱者至多四枚。其后走两步者此前未动，只可能在 $a$。从同柱出发、恰走两步到指定的两根异柱者至多五枚，见[一次覆盖稿第 5.2 节](research/next/one-40.md)。

余下计数盘在第二步位于 $f$。它们此前至少移动了一次，且第三步要用 $f$，故必须在第三步前直接到达目标柱。三根活动柱中只有一根未被第三步使用，因此至多一枚。总数至多十枚。

#### 4. 长度分档及核验

首块按 $1$–$2$、$3$–$4$、$\ge5$ 分档。其余各块按 $1,2,3,\ge4$ 分档。若现有权重尚不足，把后三块中的 $\ge4$ 细分为 $4,5,\ge6$。用上端的长度施加第 1–2 节必要条件，将尚可能的 $r$ 上限截至 15，记为 $r_*$，其中 15 包含 $r\ge15$。置
$$
 k_*=\min(55,65-r_*),\qquad
 B=\max\{107+S_6,119+16(14-r_*)+S_3\}.
$$
若后三块合计至多四步，再将 $B$ 提至至少 158。节省 $S_3,S_6$ 沿用[三次覆盖前稿](research/next32/middle-62.md)第 2 节，另取[四次覆盖统一稿](research/next32/four-all.md)验证的三块节省。由此 $\Delta\ge B$。若 $r<r_*$，程序对每个 $0\le r\le r_*$ 分别代入 $k=\min(55,65-r)$ 与相应预算，用 $r$ 替换上述公式中的 $r_*$。若 $r\ge15$，按 15 这一行即可，因为三盘项在 $r_*=15$ 时至多 $103+4=107$，不超过六盘项，且 $k$ 只会下降。

按各块长度下端设置观察，完全采用[四次覆盖统一稿](research/next32/four-all.md)的正负区段约定、计数列和最小塔高分裂，只将非尾块数改成四，首块长三或四步的至多两步列改用第 3 节的上限。对每个长度档和每个最小塔高区间，验证存在一行非负权重，使所有单盘轨迹的加权和至少为 $16-q$，并验证各列上限与权重的内积严格小于 $370+B$。权重搜索用了浮点优化，复核只用 Python 标准库。

运行 **python -B research/next32/check_three66.py**。程序检查 204 行权重，首轮的 192 档中有 21 档细分，最后共 258 档，最小严格余量为 $85672/10^6$。由于左端为整数，单盘不等式求和后有 $\Omega-369\le\Delta$，故排除这一分支的最少盘数反例。$\square$

### A54. 五至七次覆盖统一界，三次覆盖至十三枚新盘的统一界

这是我的推断，不是文献里的原话。以下[五至七次覆盖](research/next32/five-seven.md)、[三次覆盖至十二枚新盘](research/next32/three-small.md)、[恰十三枚新盘](research/next32/three-13.md)均不限制疏散盘数。计数列在[两次覆盖至 66 盘稿](research/next32/two-66.md)补充，程序支持四块或五块。

#### 1. 目标

**命题。** 若 $V_5(n)\ge32n-1249$ 有最少盘数反例，则其最短疏散路径不会有 $5,6,7$ 次完整覆盖。

仍令 $P$ 为第一根允许柱 $x$ 固定底盘时刻 $H$ 及以前的费用，$Q,L$ 分别为其后旧盘、新盘费用。疏散盘数 $n=k+1+r$，旧盘 $k$ 枚，新盘 $r$ 枚。按[四次覆盖通用稿第 1 节](research/next32/four-all.md)，每盘至多移动 31 步。旧盘中只保留 $H$ 后移动 $q\le15$ 步者，若超过 55 枚则任取其中 55 枚，得到 $J$。因为
$$
 P\ge16k-368+16(k-55)_+,\qquad
 16k-Q\le\sum_J(16-q)+16(k-55)_+,
$$
只须证
$$
 \Omega-369\le\Delta,\qquad
 \Omega=\sum_J(16-q),\qquad \Delta=L-32r+480 .
$$

#### 2. 第一个或最后一个非尾块以外的步数

新盘末用两根允许外柱的较早时刻记为 $T$，对应的柱为 $y$。在每次完整覆盖的完成动作前切开，到 $T$ 含该步共得 $b+1$ 个非尾块，长度为 $\ell_1,\ldots,\ell_{b+1}$。各块内部至多使用三柱。令
$$
 h=\min\left\{\sum_{i=1}^b\ell_i,\ \sum_{i=2}^{b+1}\ell_i\right\}.
$$
若 $h\le16$，则 $r\le13$。以下给出[长度条件](research/next32/three-length.md)在此处所需的简单特例。

在这种条件下，至 $T$ 的新盘序列可分为两段，一段至多使用三柱，另一段至多十六步，顺序任选其中符合条件者。从整塔启动的盘，在三柱段至多启动六枚，因为启动第七枚先要在三柱内转移六枚，最小盘要移动至少 32 次。至多十六步的段至多启动七枚，因为四柱启动第八枚要 $V_4(7)+1=17$ 步。这些界可分别投影到本段内首次移动的盘。因此若新盘全在 $T$ 前或当步启动，就有 $r\le6+7$。

否则按[尾段计数](research/next32/two-56.md)第 2 节式 (2)，在 $y$ 终落的盘有至少 $r-6$ 枚。这些盘从起柱至 $y$ 的整塔转移在 $T$ 及以前已经完成。若 $r\ge14$，则至少八枚。正放看第一段，其中最大盘不可能移动。倒放看第二段，同一最大盘也不可能移动。与整塔转移矛盾。

#### 3. 每种长度档的预算

首块按 $1$–$2,3$–$4,\ge5$ 分三档，其余各块按 $1,2,3,\ge4$ 分四档。每个 $b$ 共 $3\cdot4^b$ 种长度档。按上端计算 $h$ 的上界 $\bar h$，无上界的档在与 16 比较时用 17 代替即可。由[虚拟盘插入](research/next32/middle-61.md)有
$$
 \Delta\ge V_4(r+d)-(b+2)\Phi_4(d)-32r+480+S_d,\qquad d=3,6.
$$
这里 $S_d$ 是保证的转移节省，按[至 62 盘稿第 2 节](research/next32/middle-62.md)计算，只合用单块和两相邻块的节省。先以档上端代入，无上限的档自身取零。在各项对应的转移互不重叠的前提下，用递推求最大保证节省。

取 $V_4(a)\ge\max(32a-480,16a-160)$。若 $\bar h\le16$，对 $d=3$ 还可用前节 $r\le13$ 给出 $16(20-r+3)\ge160$。于是
$$
 \Delta\ge B=\max\{192-17(b+2)+S_6,\ c-5(b+2)+S_3\},
 \qquad c=\begin{cases}160&\bar h\le16,\\96&\bar h>16.\end{cases}
$$

#### 4. 观察与计数

使用[四次覆盖通用稿第 4–6 节](research/next32/four-all.md)的计数，在第二块至第 $b+1$ 块逐块实施。首个观察是 $H$，末端是整条路径终点。每个非首块在第一步刚结束时观察一次。长度三的块还在第二步刚结束时观察，长度至少四的块还在第三步刚结束时观察。因此新增加的区段分别为该稿的 $-1$ 或 $-2$ 段，原有的覆盖区段是正段。增加观察后，计入最后一次观察的新盘动作本身，有额外观察的块仍剩至少两步，未增加观察的非首块则按一或两步的原长度算。

对每个观察处在 $x$ 的盘，除了原有的累计步数列，还加上 *X:4* 一列，单盘贡献为 $(4-p_i)_+$，上限 21。这里 $p_i$ 是从 $H$ 起累计的步数。只留正贡献的盘，从该时刻倒放到 $H$ 正是一次五柱疏散，用 $V_5(a)\ge4a-21$ 即得。其余列、各段允许的零步和一次移动及上限均与所引第 4–5 节相同，理由只取决于相邻两次观察，与总块数无关。

从 $H$ 后第一次观察至整条路径终点，取 $x$ 上 $J$ 盘数最少的时刻，在第 $j$ 与第 $j+1$ 次观察之间。每枚 $J$ 盘在这段若静止于 $x$，便从第一次观察到终点一直静止于 $x$。**静止于未用外柱 $w$ 的盘不受这个分裂限制。** 这就给出与[前稿](research/next32/four-all.md)完全相同的两类单盘轨迹。各段正负号串和 $j$ 决定逐盘核验所需的转移，长度档内的额外限制则由各列上限体现。

#### 5. 核验和结论

权重文件每行以区段正负号串和下标 $j$ 开始，其余为非零权重的整数分子，公分母 $10^6$。寻找权重时用过 NumPy 和 SciPy。运行 **python -B research/next32/check_five_seven.py** 只需 Python 标准库及同一仓库内的核验文件。

程序逐行确认权重非负，按所在柱类型和累计步数保留最小加权费用，对两类轨迹所有终态检查该费用至少为 $16-q$。对每个长度档和每个 $j$，按第 3–4 节的预算和列上限核对适用权重乘列上限之和 $A$，验证 $A<370+B$。结果如下。最后一列是 $370+B-A$ 的最小值乘以 $10^6$。

| 覆盖数 | 权重行数 | 长度档数 | 比较次数 | 最小严格余量分子 |
|---:|---:|---:|---:|---:|
| 5 | 240 | 3072 | 23040 | 698766 |
| 6 | 576 | 12288 | 110592 | 2545717 |
| 7 | 1344 | 49152 | 516096 | 552455 |

因此对真实路径取对应的长度档和 $j$，再对 $J$ 求和即有
$$
 \Omega\le A<370+B\le370+\Delta .
$$
由整数性得到 $\Omega-369\le\Delta$，命题成立。$\square$

#### 三次覆盖至十二枚新盘

#### 1. 记号与目标

设 $V_5(n)\ge32n-1249$ 存在最少盘数反例，取一条相应的最短路径。每枚盘至多移动三十一步。按[四次覆盖统一稿第 1 节](research/next32/four-all.md)的切分，记第一根永久放好底盘的柱为 $x$，该时刻为 $H$，其余已动盘和未动盘分别为旧盘和新盘，各有 $k,r$ 枚。把截至 $H$ 的费用记为 $P$，以后的旧盘、新盘费用分别为 $Q,L$，有 $n=k+1+r$。由前段界和最小性，
$$
 P\ge16k-368+16(k-55)_+.
$$
任选 $\min(k,55)$ 枚旧盘，只保留其中在 $H$ 后步数 $q\le15$ 的盘组成 $J$。令
$$
 \Omega=\sum_J(16-q),\qquad\Delta=L-32r+480 .
$$
由 $Q\ge16\min(k,55)-\Omega$，只须证 $\Omega-369\le\Delta$。

只看新盘，它们在 $A,B,y,z$ 四柱上从 $A$ 整塔出发，终点只占 $y,z$。记较早末用的允许柱为 $y$，其末用时刻为 $T$。本稿假定截至 $T$ 恰有三次完整覆盖，在各次完成动作之前切开，得到四个非尾块，长度为 $\ell_1,\ldots,\ell_4$。每块至多用三柱。$T$ 后称为尾块。以下长度均只数新盘动作。

#### 2. 首块以后至少还需七步

**引理。** 若 $r\ge12$，则 $\ell_2+\ell_3+\ell_4\ge7$。

反设后三块合计至多六步。首块至多启动六枚，因要启动第七枚就须在三柱上完成六枚盘的整塔转移，其最小者至少走三十二步。

若截至 $T$ 已启动所有新盘，至少六枚盘在后三块才启动。因此恰有六枚，且它们在这段各走一步。每枚只能从 $A$ 直达另一柱，并在这段内不再动。从同一柱到同一目标柱，先走的小盘会挡住后走的大盘，故至多有三枚，矛盾。

若尾块还有新启动盘，记终落 $y,z$ 的新盘分别为 $S,E$ 两批，枚数为 $s,e$。按[尾块的三柱计数](research/next32/two-56.md)式 (2)，$e\le6$，于是 $s\ge6$。只看 $S$，它们在截至 $T$ 的动作中完成从 $A$ 到 $y$ 的整塔转移。

若 $S$ 中最大盘在首块后才启动，至少需要六步，因为该盘最后到达 $y$ 后，其他 $S$ 盘均须再到 $y$。这迫使 $s=6$ 且六枚各走一步。至多三根起柱可向 $y$ 直达，每根至多一枚，矛盾。因此首块已启动全部 $S$ 盘，必有 $s=e=6,\ r=12$，首块没有任何 $E$ 盘动作。由同一尾块计数，$e=6$ 时至多三枚在尾块才启动，故后三块至少三步用于 $E$，至多三步用于 $S$。

$y$ 一定在首块用过，否则六枚都须在后三块到达 $y$。将 $S$ 的盘从小到大记为 $S_1,\ldots,S_6$。后三块中不能有 $S_i$ 的动作且 $i\ge3$。否则该盘最后到达 $y$ 及其上方各盘随后到达至少要 $i$ 步，只有 $i=3$ 且三枚各走一步才可能。这三枚只能从首块所用三柱中除 $y$ 外的两柱直达 $y$，仍不可能。

所以首块末尾 $S_3,\ldots,S_6$ 已在 $y$ 上，只有最小两枚可能还要调整。可用首块原来的三柱补成整塔，且 $S_1$ 费用不超过后三块的实际值。

- 若 $S_2$ 已在 $y$，按需将 $S_1$ 直接移到 $y$。
- 若 $S_2$ 不在 $y$，设首块三柱中异于 $y$ 和 $S_2$ 当前柱的为 $c$。先按需把 $S_1$ 移至 $c$，再移 $S_2$ 到 $y$，最后移 $S_1$ 到 $y$。当 $S_1$ 起初在 $c$ 时，实际至少要动一次。否则它在 $y$ 或压在 $S_2$ 上，实际必须先让路再归位，至少动两次。

拼接后得到六盘三柱整塔转移，最小盘至多走三十一步，矛盾。引理得证。

另有 $\ell_1+\cdots+\ell_4\le12$ 时 $r\le10$。否则若截至 $T$ 全部启动，单是启动第十一枚就要 $V_4(10)+1=33$ 步。若尾块仍有新启动盘，至少五枚已经完成从 $A$ 到 $y$ 的四柱整塔转移，须 $\Phi_4(5)=13$ 步。两者均不可能。

#### 3. 复用整数权重

首块长度分成 $1$–$2,3$–$4,\ge5$，其余三块各分成 $1,2,3,\ge4$，共 $192$ 档。用每档上端和第 2 节得到新盘数上界 $r_*\le12$。插入三枚虚拟小盘，五次整塔转移的总费用至多 25。按[三次覆盖至 64 盘稿第 1 节](research/next32/three-64.md)，单个一步块、二步块分别省二、一步，未相邻的块可同时取。以 $G$ 表示这种节省的最大保证值。故
$$
 \Delta\ge16(r+3)-160-25+G-32r+480
 \ge119+16(14-r_*)+G=:B .
$$

以每档下端决定观察。使用[四次覆盖统一稿第 4–6 节](research/next32/four-all.md)的计数，把非尾块数改为四。第一块不另观察，其余各块在首步观察，长度档为三时加第二步，至少四时加第三步。块内费用列、跨块费用列、末段费用列和最小塔高的分裂都只依赖于相邻位置与相应长度条件。故四个非尾块仍适用。盘数上限一律 55，首块三至四步时，首段到外柱且至多两步的盘数仍取宽界 18。

[核验器](research/next32/check_three_small.py)调用 [check_three66.py](research/next32/check_three66.py) 的读入和单盘核验部分，逐行验证 204 行权重。此处不采用 66 盘时的旧盘数上限或预算网格，直接由本稿第 2 节及三盘节省给出预算。对每档及每个合法的最小塔高分裂下标，按本稿的上限重新计算各适用行的内积，取最小者，再对分裂下标取最大值，记为 $A$。运行

~~~powershell
python -B research/next32/check_three_small.py
~~~

得到下表。

| $r_*$ | 档数 | $10^6(370+B-A)$ 最小值 |
|---:|---:|---:|
| 10 | 53 | 15460110 |
| 11 | 17 | 5915248 |
| 12 | 122 | 552670 |

所以 $\Omega\le A<370+B\le370+\Delta$，由整数性达到所需结论，排除所有三次覆盖且 $r\le12$ 的最少盘数反例。$\square$

#### 三次覆盖恰十三枚新盘

#### 1. 归约

取 $V_5(n)\ge32n-1249$ 的最少盘数反例及相应最短路径。设 $b=3,r=13$。沿用三次覆盖稿第 1 节，仅在任意选取的 $\min(k,55)$ 枚旧盘中保留后段费用 $q$ 至多十五步的盘，记为 $J$。只须证
$$
 \Omega-369\le\Delta,\qquad
 \Omega=\sum_J(16-q),\qquad \Delta=L-32r+480 .
$$
四个非尾块的长度为 $u,v,w,t$，另有尾块。五位数字串表示这五块的逐项长度下界。称长度至少五的非尾块为长块。由[虚拟三盘插入](research/next32/middle-62.md)有
$$
 \Delta\ge16(20-r+3)-5\cdot5=135 .
$$
若有非尾块至多两步，还可省至少一步，即 $\Delta\ge136$。以下证明所有实际路径都满足第 3 节中某组条件。

#### 2. 长块位置

在新盘较早的末用时刻 $T$ 以前（含当步）共有 $u+v+w+t\ge25$ 步，故有一块至少七步。由[三次覆盖稿第 1 节](research/next32/three-66.md)，前三块、后三块各合计至少十三步。尾块首次启动的盘数为 $h$。终落 $y,z$ 的新盘数分别为 $s,e$。

**情形一，$h>0,e\ge4$。** 由[尾长下界](research/next32/two-66.md)式 (2)，尾块长度至少 $(2^h-1)2^{e-h}\ge2^{e-1}\ge8$。若后三块有一块至少七步，直接用该位置的 7 和尾块的 7。否则首块至少七步，后三块合计至少十三步，其中一块至少五步。用首块和该块的 5 及尾块的 7。

**情形二，$h>0,e\le3$。** 此时 $s\ge10$。按[三柱区段长度限制](research/next32/three-length.md)第 3 节，至少两块为长块，且 $v+w+t\ge17$。这里解释为何可用该稿原为 $r\ge14$ 叙述的限制。只看终落 $y$ 的整塔转移，该节对 $h>0$ 的证明只要求 $s\ge8$。也可从十枚以上的这组中任选八枚，保留原来的四段分界看其投影。每段仍至多用三柱，删盘只会缩短两端。四块总长又至少 $\Phi_4(10)=49$。

**情形三，$h=0$。** 十三枚全已启动，故总长至少 $V_4(12)+1=49$。首块至多启动六枚。若后三块只用十六步或更少，则至多启动七枚，因为启动八枚至少需要 $V_4(7)+1=17$ 步。故恰好首块启动六枚，后三块启动七枚。这七枚在三柱上不能全部启动，所以它们用齐四柱，原六枚也得在后三块各至少动一次。合计至少 $V_4(6)+1+6=19$ 步，矛盾。故 $v+w+t\ge17$。

本情形也有至少两个长块。否则唯一长块不在首尾，因为任一端以外的三块合计至少十三步。若长块在第三位，则该块前至多八步、之后至多四步。由[三柱区段长度限制](research/next32/three-length.md)第 2 节的表，到长块末至多启动九枚，余下至多再启动三枚。若长块在第二位，至长块末至多启动八枚，余下至多八步。余下若启动至少五枚，只看这批盘的投影，在三柱上至少要十六步。在四柱上启动六枚至少要 $V_4(5)+1=9$ 步，故只能是五枚用齐四柱。此前八枚已启动盘都必须各让路一次，也超出八步。两种情况都不可能。

后两种情形中，若恰好有两个长块，后三块中必有一个长块至少七步。否则后三块至多 $6+6+4=16$ 步。

#### 3. 统一核验

按上述情形列出二十组长度下界及所需预算。

- 情形一有六组，分别在后三个非尾块中的一位取 7 或 5。前者取首位 1，后者取首位 5。尾位均取 7。
- 若至少有三个长块，取其中三位为 5，共四组。
- 若有两个长块，在非首位取一个 7，在另一位置取一个 5，共九组。其中特列 57111，此时若第三、第四块有一块至多两步，取预算 136。若两块均至少三步，另列 57331，取预算 135。其余各组的预算也都是 135。未指定的长度下界均取 1。

各组按[两次覆盖稿第 3–4 节](research/next32/two-66.md)用五块观察串。增加一个中间块并不改变相邻两观察的条件，每次跨块仍用齐四柱。每行以 $10^7$ 为分母，盘数列上限一律 55。用 **python -B research/next32/check_three13.py** 在每组每种最小塔高分裂下核对单盘轨迹，权重寻找用过浮点优化，复核全用整数。共 58 行，各列上限乘权重之和严格小于 $370+$ 预算，最小严格余量为 $2911286/10^7$。所以 $\Omega-369$ 作为整数不大于预算，排除了这一分支。$\square$

### A55. 整塔至 67 盘及后续分支的压缩

这是我的推断，不是文献里的原话。见[合并证明](research/next32/五柱至67盘-合并证明.md)。三次覆盖的尾块无启动情形另有[两行整数证书](research/next32/three-still.md)，其余情形可用[四块转移引理](research/next32/three-large-s.md)及[长度表](research/next32/three-large-length.md)继续缩小范围。

#### 1. 结论及上界

用 $d_5(N)$ 表示整塔转移最短距离，$V_5(n)$ 表示疏散距离，定义见[前一份合并稿](research/next32/五柱至65盘-合并证明.md)。本稿要证
$$
 V_5(n)=32n-1249\quad(55\le n\le66),
 \qquad d_5(N)=64N-2561\quad(56\le N\le67).
$$
两者由 $d_5(n+1)=2V_5(n)+1$ 等价。结合[前段稿](research/五柱汉诺塔-至56盘的最优性证明.md)，这给出五柱整塔至 67 盘的最优性候选证明。

对给定 $n$，将最小 $a=\max(35,n-27)$ 枚盘用五柱整塔转移至一根允许柱，再用其余四根柱疏散 $t=n-a$ 枚盘。此时 $35\le a\le39,\ 20\le t\le27$。由前段构造和 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)，费用为
$$
 (32a-769)+(32t-480)=32n-1249 .
$$

| 整塔 $N$ | 先转移盘数 | 五柱转移 | 四柱疏散 | $V_5(N-1)$ | $d_5(N)$ |
|---:|---:|---:|---:|---:|---:|
| 63 | 35 | 351 | 384 | 735 | 1471 |
| 64 | 36 | 383 | 384 | 767 | 1535 |
| 65 | 37 | 415 | 384 | 799 | 1599 |
| 66 | 38 | 447 | 384 | 831 | 1663 |
| 67 | 39 | 479 | 384 | 863 | 1727 |

#### 2. 最少盘数反例

若 $V_5(n)<32n-1249$ 在 $n\le66$ 内成立，取最小的 $n$ 和一条对应最短路径。前稿排除了 $n\le64$。删盘投影给出每枚盘至多动 31 次。沿用前稿第 2 节的切分，$H$ 是首个终态底盘永久落位的动作，$k$ 是除此盘外已启动的旧盘数，$r=n-k-1$ 是未启动的新盘数。令 $P$ 为截至 $H$ 的费用，$Q,L$ 为 $H$ 后的旧、新盘费用。这里另用 $a_0$ 表示 $H$ 刚结束时停在起柱的旧盘数。则
$$
 P\ge1+V_5(k)+a_0\ge\max(16k-368,32k-1248)+a_0 .
$$
写 $K=\min(k,55)$，直接分 $k\le55$ 和 $k>55$ 代入，得到只须证
$$
 Q+a_0+L\ge 16K-369+32r-480=31+32r-16(55-k)_+. \tag{1}
$$
特别地，令 $\Delta=L-32r+480$，则 $16K-Q-369\le\Delta$ 足够。新盘只用四根外柱。沿用前稿的完整覆盖计数 $b$，按下表逐项排除反例。

#### 3. 每个分支的依据

以下引用的分支证明及相应证书是本稿的组成部分。表中上限均为疏散盘数。

| $b$ | 上限 | 所用结论 |
|---|---:|---|
| 0 | 无 | [首块静止盘高度递推](research/next32/zero-all.md)直接给出 (1) |
| 1 | 无 | [倒推中间块](research/next32/one-all.md)后截断首块，得到 (1) |
| 2 | 无 | [两次覆盖统一稿](research/next32/two-all.md)和[长块补充](research/next32/two-long.md) |
| 3 | 66 | [三次覆盖至疏散 66 盘](research/next32/three-66.md)，共 258 档、204 行权重 |
| 4 | 无 | [四次覆盖统一稿](research/next32/four-all.md)检查 838 档 |
| 5 至 7 | 无 | [五至七次覆盖统一稿](research/next32/five-seven.md)使用 2160 行权重 |
| 至少 8 | 无 | [八次及以上统一稿](research/next32/high-all.md)递归取最小塔高，检查 1602 行权重，并另计第 19 次覆盖以后的动作 |

从两次覆盖起，各稿给出 $16K-Q-369\le\Delta$。各稿允许直接选取 $K$ 枚旧盘。故所有情形都得到 (1)，与最少盘数反例矛盾。结合第 1 节即得本稿结论。$\square$

#### 4. 复算和范围

从仓库根目录运行[合并核验器](research/check/verify_67.py)。只使用 Python 标准库，不需要搜索权重时用的数值优化软件。

~~~sh
python -B research/check/verify_67.py
~~~

程序检查各稿列出的有限证书、费用合并以及上界构造。论文中使用的路径分类、删盘投影、容量和换柱论证仍须独立审读。该结果没有给出所有盘数的五柱最优性证明。下面说明下一步的精确范围。

#### 5. 余下六种组合

考虑任意盘数下同一斜率的最少反例。表中唯一仍限制盘数的是三次覆盖。按[低盘数情形](research/next32/three-small.md)、[十三枚情形](research/next32/three-13.md)及[尾块没有新盘启动的情形](research/next32/three-still.md)，必须有 $r\ge14$ 且尾块仍有盘启动。令终落两根允许外柱的新盘数依次为 $s,e$。由[四块整塔转移引理](research/next32/three-large-s.md)及[尾块三柱计数](research/next32/two-66.md)，$s\le10,e\le6$。故只余
$$
 (s,e)\in\{(8,6),(9,5),(10,4),(9,6),(10,5),(10,6)\}.
$$
[两块长度下界](research/next32/three-large-length.md)还限制了这些盘能在哪些块内启动。以上是反例的必要条件，尚未说明这些组合能否实现。若六种均能排除，同一构造取 $a\le56$ 可到整塔 84 盘。

### A56. 三次覆盖的六组组合缩至一组

这是我的推断，不是文献里的原话。见[分支证明](research/next32/three-many.md)。A55 第 5 节六组中只剩 $(s,e)=(8,6)$。

#### 1. 四块的长度

截至 $T$ 的四块长度依次记为 $u,v,w,z'$，未用柱依次为 $a,p,q,c$。只看 $S$，这是从 $A$ 到 $y$ 的整塔转移。按[四块转移引理](research/next32/three-large-s.md)，$s\le10$，且各块使用的未用柱条件在倒放时保持。下面证明
$$
 (u\ge7,\ v\ge9)\quad\text{或}\quad(w\ge9,\ z'\ge7),
 \qquad \min(u+v,w+z')\ge11 .
$$

首块至多启动六枚，倒放末块同理。因此最大盘只能在第二、三块移动。若最大盘在第二块移动，则 $p\ne A$。设第二块停在 $p$ 的 $S$ 盘有 $t$ 枚。按四块转移引理的证明，删掉这批盘并在首块交换 $a,p$，前两块拼成一次三柱路径，启动 $s-t$ 枚，故 $t\ge s-6\ge3$。这批盘首块从 $A$ 到 $p$ 至少需 $2^t-1$ 步，后两块至少也需 $2^t-1$ 步。确实，在第四块交换 $q,c$ 后拼成三柱路径，若终柱仍为 $p$，则中途 $p$ 全空，前后各至少 $2^{t-1}$ 步。两次转移中该批最小盘各至少走 $2^{t-1}$ 次，故 $t\le4$。

在最大盘首动时，其余 $s-t-1$ 枚活动盘齐聚在第三根活动柱上，底下是次大盘。该次大盘在首块不可能移动，故在第二块才移到此柱。取它在最大盘首动前最后一次移到此柱的动作，此时上方的 $s-t-2\ge3$ 枚活动盘都在另一柱。它们还须在最大盘首动前整塔转移。因此 $v\ge1+7+1=9$，同时 $u\ge7$。最大盘在第三块移动时倒放即得另一侧结论。

再反设 $w+z'\le10$。最大盘此时在第二块已到达 $y$，故 $p\ne y$。后两块用于冻结盘的步数至少 $2^t-1$，所以 $t=3$，其余 $s-t=6$ 枚盘在后两块总共至多走三步。前两块拼成的三柱路径可依[至多三步的补齐论证](research/next32/three-small.md)第 2 节，沿用原三柱把这六枚补到 $y$ 整塔，最小盘次数不增加。这里确实可用该论证，因为接口处这六枚盘只在不含 $p$ 的三柱上，且其中一柱为 $y$。这与六盘三柱整塔转移最小盘至少动 32 次矛盾。倒放同理排除 $u+v\le10$。

#### 2. 费用与整数核验

由 $s\le10$ 有 $e\ge r-10$。依[尾长公式](research/next32/two-66.md)式 (2)，尾块至少 $(2^h-1)2^{e-h}\ge2^{e-1}$ 步。因此 $r=14$ 时至少八步，$r\ge15$ 时至少十六步。

沿用[三次覆盖稿](research/next32/three-small.md)的 $\Omega,\Delta$。$r=14$ 时插入三枚小盘给 $\Delta\ge119$。$r\ge15$ 时插入六枚小盘，五次转移共至多 85 步，由四柱界
$$
 \Delta\ge V_4(r+6)-85-32r+480+\sigma\ge107+\sigma.
$$
这里 $\sigma$ 仅取最短非尾块的[单块节省](research/next/virtual-six.md)。四个长度各按 1–2、3–4、5–6、7–8、至少 9 分档，对应节省取 $7,3,1,0,0$。用上端检验第 1 节的必要条件，下端选取适用的观察方案。

[核验器](research/next32/check_three_many.py)对[权重](research/next32/three_many_weights.txt)按[十五步轨迹稿](research/next32/two-66.md)第 3–4 节逐行检查，非尾块改为四块，盘数上限用 55。设 $B$ 为上述 $\Delta$ 的下界，$C$ 为适用权重给出的 $\Omega$ 的最小上界，每组取所有分裂下标中的最大值。共检查 15 组 116 行、112 个情形，$10^7(370+B-C)$ 最小值为 4560733。故由整数性，$\Omega-369\le B\le\Delta$，排除所述反例。$\square$

### A57. 三次覆盖的最后一组与整塔至 84 盘的合并稿

这是我的推断，不是文献里的原话。先列[最后一组证明](research/next32/three-86.md)，再给出[合并证明](research/next32/五柱至84盘-合并证明.md)。两份均是待审稿。

#### 1. 在尾块首枚新启动盘之前截断

设 $R$ 为尾块中首次启动一枚从未移动过的盘的动作。由[尾块计数](research/next32/two-66.md)式 (2) 及其前面的表，$1\le h\le3$。从 $R$ 起含当步至少花
$$
 F_h=(2^h-1)2^{6-h}
$$
步。这里数的是新盘动作。仅看尾块首次启动的 $h$ 枚最大盘，它们完成三柱整塔转移，连续相同柱对合段后至少有 $2^h-1$ 段。其余 $6-h$ 枚较小的终落 $z$ 盘在相邻段之间、以及末段之后都须在三柱上整塔转移，故有上式。

记 $R$ 的目标柱为 $C$。在 $R$ 前一刻，全部 $14-h$ 枚较小新盘都避开 $A,C$，其中八枚已经终落 $y$。因此到这一刻为止，它们完成了一次四柱疏散，禁柱为 $A,C$。这里无需预先指定 $C$ 是哪根柱，因为四柱疏散距离在重命名下不变。

还可在这个前缀中插入六枚最小的虚拟盘。在四个非尾块前分别移到该块未用柱，第四块后移到 $y$，余下直到 $R$ 之前的动作都避开 $y$。即使 $R$ 是尾块第一步，也先把六盘移到 $y$ 再截断。此时 $C\ne y$，所以这次构造完成了 $20-h$ 枚盘的疏散。五次虚拟转移至多用 $85-S_6$ 步，$S_6$ 为[虚拟六盘引理](research/next/virtual-six.md)给出的节省。由此
$$
 L\ge\max\{V_4(14-h),V_4(20-h)-85+S_6\}+F_h.
$$

| $h$ | $F_h$ | $V_4(14-h)$ | $V_4(20-h)$ | $\Delta=L+32$ 的下界 |
|---:|---:|---:|---:|---|
| 1 | 32 | 56 | 144 | $\max(120,123+S_6)$ |
| 2 | 48 | 48 | 128 | $\max(128,123+S_6)$ |
| 3 | 56 | 40 | 112 | $\max(128,115+S_6)$ |

故一律有 $\Delta\ge123+\min(5,S_6)$。如有非尾块至多两步，单块节省至少七。如有两个非尾块各至多四步，相邻时查双块表至少省五，不相邻时两次节省相加至少六。这两类取预算 128，其余只取 123。

#### 2. 长度条件

设非尾块依次长 $u,v,w,t$。由[三柱区段限制](research/next32/three-length.md)，至少两块长达五步，且 $u+v+w,v+w+t$ 均至少十七步。由[四块转移长度表](research/next32/three-large-length.md)可知
$$
 (u\ge3,\ v\ge5,\ u+v\ge23)\quad\text{或}\quad
 (t\ge3,\ w\ge5,\ w+t\ge23).
$$

另有 $\min(u+v,w+t)\ge5$。只看八枚终落 $y$ 盘的转移，必要时倒放并重记起终柱，使后两块合计至多四步。此时最大盘只能在第二块首次移动，且在第二块已到终柱。第二块未用柱 $p$ 异于起终柱。按[四块转移引理](research/next32/three-large-s.md)删去在 $p$ 冻结的盘并重命名首块，前两块在三柱上启动至多六枚，所以至少冻结两枚。它们在后两块从 $p$ 整塔转至终柱，四步内至多转移两枚。因此恰有两枚，占去至少三步。余下六枚若还差一步就完成整塔转移，该步两端都异于 $p$，故仍可在原来的三柱上补齐。六盘三柱整塔转移的最小盘至少动 32 次，矛盾。这个论证只用八枚盘的投影，倒放时无需改变原路径的尾块定义。

#### 3. 单盘核验

四个长度各按 $1$–$2$、$3$–$4$、$5$–$6$、$7$–$8$、至少 $9$ 分档。以上端检验第 2 节条件，尾块长度取下界 32。以各档下端逐项比较，凡权重所需长度不超过它们即可采用。按[轨迹稿第 3、4 节](research/next32/two-66.md)检查所有单盘路径，盘数列上限为 55。执行 **python -B research/next32/check_three_86.py**，核对 52 行证书及 218 个长度档。各档选出的加权上界严格小于 $370+$ 预算，最小严格余量为 $9126179/10^7$。由整数性，$\Omega-369\le\Delta$。这就排除了最后一组。$\square$

#### 合并证明

#### 1. 结论

记 $d_p(N)$ 为 $p$ 柱整塔转移距离，$V_p(n)$ 为从起柱 $A$ 的整塔出发，最后同时清空 $A$ 和指定柱 $B$ 的最短距离。本文给出的新下界为
$$
 V_5(n)\ge32n-1249\qquad(n\ge0).
$$
它与 Frame–Stewart 构造在 $55\le n\le83$ 时相合。故由 $d_5(n+1)=2V_5(n)+1$ 得到
$$
 \boxed{d_5(N)=64N-2561\qquad(56\le N\le84)}.
$$
加上前段稿，这把五柱整塔最优性的候选证明覆盖到 84 盘。对更大盘数这里只得到下界。

#### 2. 最少盘数反例与切分

若下界有反例，取盘数最少者的一条最短疏散路径。[至 67 盘稿](research/next32/五柱至67盘-合并证明.md)已排除 $n\le66$，其证明不依赖该稿第 5 节列出的后续问题。删除一枚走了至少 32 步的盘就会得到更小的反例，因此每枚盘至多走 31 步。

沿用[共同切分](research/next32/五柱至63盘-合并证明.md)第 2 节。令 $H$ 为允许柱的终态底盘首次永久落位的动作，落位柱为 $x$。在 $H$ 已启动的盘中，除这枚底盘外还有 $k$ 枚旧盘。未启动的 $r=n-1-k$ 枚称作新盘。令 $P$ 为至 $H$ 含当步的步数，$Q,L$ 分别为以后旧盘、新盘的步数，$a_0$ 为 $H$ 后一瞬在起柱上的旧盘数。

第 $k+1$ 枚盘首次移动前，上面 $k$ 枚盘已经完成一次疏散，此后 $a_0$ 枚旧盘还需各回到起柱一次。由前段稿的全局下界 $V_5(k)\ge16k-369$ 和反例最小性，
$$
 P\ge1+V_5(k)+a_0\ge\max(16k-368,32k-1248)+a_0.
$$
令 $K=\min(k,55)$，则只需证明
$$
 Q+a_0+L\ge16K-369+32r-480. \tag{1}
$$
两式相加恰为 $P+Q+L\ge32n-1249$。

新盘大于已固定底盘，只用 $A,B$ 和另外两根允许柱 $y,z$。将较早被新盘最后使用的允许柱记为 $y$，末用时刻记为 $T$，未使用则取 $T=H$。从第一步新盘动作起扫至 $T$，每用齐四根外柱计一次完整覆盖，完成覆盖的当步同时作为下一段首步。覆盖总数为 $b$。

#### 3. 除三次覆盖以外的分支

| 覆盖次数 | 证明依据 |
|---|---|
| 0 | [静止盘高度递推](research/next32/zero-all.md) |
| 1 | [中间块倒推与首块截断](research/next32/one-all.md) |
| 2 | [至多十三枚新盘](research/next32/two-all.md)及[至少十四枚新盘](research/next32/two-long.md) |
| 4 | [四次覆盖的计数](research/next32/four-all.md) |
| 5 至 7 | [虚拟盘费用和轨迹权重](research/next32/five-seven.md) |
| 至少 8 | [递归取最小塔高](research/next32/high-all.md) |

上表各稿已无盘数上限。零次和一次覆盖直接给出式 (1)，其余均给出 $16K-Q-369\le\Delta$，其中 $\Delta=L-32r+480$。

#### 4. 三次覆盖的最后一个分支

固定任意 $K$ 枚旧盘，保留其中在 $H$ 后走 $q_d\le15$ 步的盘集 $J$，记 $\Omega=\sum_{d\in J}(16-q_d)$。则 $16K-Q\le\Omega$。以下穷尽所有三次覆盖的情形，分别给出 $\Omega-369\le\Delta$。

1. 若 $r\le13$，用[至多十二枚](research/next32/three-small.md)和[恰十三枚](research/next32/three-13.md)。
2. 若 $r\ge14$ 且 $T$ 后没有首次启动的盘，用[尾块无启动](research/next32/three-still.md)。
3. 余下设尾块有 $h>0$ 枚盘首次启动。终落 $y,z$ 的新盘数分别记为 $s,e$。由[四块转移引理](research/next32/three-large-s.md)及[三柱尾块计数](research/next32/two-66.md)，$s\le10,e\le6$。若 $s\ge9$，用[至少九枚的证明](research/next32/three-many.md)。
4. 最后只能是 $s=8,e=6$。在尾块首个启动未动盘的动作之前截断。这时较小的 $14-h$ 枚盘已经完成一次四柱疏散，禁柱是起柱与该动作的目标柱。[八枚与六枚的证明](research/next32/three-86.md)由此得到 $\Delta\ge123+\min(5,S_6)$，再用 52 行权重核对 218 档。

故式 (1) 对所有分支都成立，最少盘数反例不存在。

#### 5. 上界、复算与下一处缺口

当 $55\le n\le83$，取 $a=\max(35,n-27),\,t=n-a$。把最小 $a$ 盘用五柱移至一根允许柱，再用其余四柱疏散 $t$ 盘。因 $35\le a\le56,\ 20\le t\le27$，由前段构造和 [Bousch 四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)得
$$
 d_5(a)+V_4(t)=(32a-769)+(32t-480)=32n-1249.
$$
与第 4 节所得下界相合。$\square$

| 整塔盘数 | 先转移盘数 | 其余疏散盘数 | 疏散费用 | 整塔费用 |
|---:|---:|---:|---:|---:|
| 56 | 35 | 20 | 511 | 1023 |
| 67 | 39 | 27 | 863 | 1727 |
| 68 | 40 | 27 | 895 | 1791 |
| 84 | 56 | 27 | 1407 | 2815 |

在仓库根目录运行[合并核验器](research/check/verify_84.py)，只需 Python 标准库。

~~~sh
python -B research/check/verify_84.py
~~~

核验器检查各稿的有限证书、尾块截断的常数、上界分拆和递推数值。路径分类、换柱与计数不等式的适用条件仍需人工或形式化审查。

对整塔 85 盘，本文下界为 2879，Frame–Stewart 上界为 2943。若要取到上界，须把 $V_5(84)$ 的下界从 1439 提高到 1471。下一条待证的直线是 $V_5(n)\ge64n-3905$，它与本文下界交于 $n=83$。

### A58. 84 盘证明的依赖缩减和多次覆盖的第二套核验

这是我的推断，不是文献里的原话。见[复审笔记](research/audit84/high.md)与[按静止段倒推的核验器](research/audit84/check_high.mjs)。[合并核验](research/check/verify_84.py)已改为直接运行至 35 盘和 56 盘的有限计算及斜率 32 最终版的全部分支。本节不把已通过的算术核验解释为整份证明的形式化验证。

#### 1. 缩短依赖链

设 $n$ 是 $V_5(n)\ge32n-1249$ 的最少反例盘数。只用[至 56 盘稿](research/五柱汉诺塔-至56盘的最优性证明.md)给出的 $V_5(n)\ge16n-369$ 即知 $n\ge56$。任取其最短路径。删去任一枚盘，余下仍为疏散，因此各盘至多走 31 步。全体最大盘只走一步。它若首次移至允许柱，其后它的动作都能略去，其他盘比它小。若首动从禁柱 $A$ 至禁柱 $B$，当时其余盘均避开 $A,B$，可略去这一步并在余下路径互换 $A,B$ 的名称，仍为疏散，与最短性矛盾。

沿用合并稿的 $H,D,x,k,r,P,Q,L,a_0$。按从小到大编号，首次移动的先后顺序必为编号顺序。因此 $D$ 有可能比第 $k+1$ 枚小，但截至 $H$ 仍只启动了最小的 $k+1$ 枚。第 $k+1$ 枚首次移动前，较小的 $k$ 枚同时空出了该步的起终柱。当步一结束，最小 $k+1$ 枚中无一在 $A$。所以 $H$ 后一瞬在 $A$ 的 $a_0$ 枚旧盘，每枚都在这一步之后至 $H$ 之间有至少一次回源动作。既不重复计费，也不要求这 $a_0$ 枚比 $D$ 小。因而
$$
 P\ge1+V_5(k)+a_0\ge\max(16k-368,32k-1248)+a_0.
$$
在任一观察时刻 $x$ 上的旧盘必比 $D$ 小，倒放至 $H$ 时，这批盘确实空出 $x$ 及 $D$ 的来柱。对于较大的旧盘，仍比所有新盘小，因此新盘投影中的相邻往返一律可删。最后一步新盘动作若在 $y,z$ 之间也能删去，所以只要有新盘，其末步就从禁柱到允许外柱。若一根允许外柱从未用过，约定其末用时刻为 $H$。若没有新盘，按零覆盖处理。

只有 $b=0,1$ 的最终稿先单独处理 $n\le62$。[零次](research/next32/zero-62.md)和[一次](research/next32/one-62.md)均给出
$$
 Q+a_0+L\ge 8k+24r-361 .
$$
一次时由 $Q\ge8k-181$ 及 $L\ge24r-180$ 得到，后式对 $r\le8$ 使用 $L\ge8r-39$。于是总费用至少 $24n-753$，减去目标为 $496-8n\ge0$。$n\ge63$ 用对应的统一稿。其余分支以 $K=\min(k,55)$ 为容量，无须先得到整塔 63、65、67 盘的结论。旧稿中被引用的局部引理仍需保留。

#### 2. 多次覆盖的局部条件

对[五至七次覆盖](research/next32/five-seven.md)，若除第一块或最后一块外，至 $T$ 只剩至多十六步，分成三柱段与短段。两者各自对本段才启动的盘投影，首态均为整塔。三柱段不能启动七枚，短段不能启动八枚，因为 $V_4(7)+1=17$。若 $T$ 后才首次启动的盘存在，尾段计数给出终落 $z$ 的盘至多六枚。若 $r\ge14$，则至少八枚已整塔转到 $y$。正放第一段与倒放第二段均不可能移动这批盘中的最大盘，不论哪段是三柱段，都得矛盾。故短段条件下 $r\le13$，可以用 $V_4(r+3)\ge16(r+3)-160$。

对[至少八次覆盖](research/next32/high-all.md)，再核对四个边界。

- 第一步以前旧盘至多占三根外柱。首段的外柱直达上限仍为四，因为任一目标外柱在此前块里出现过，起点不能是首步用过的两柱。第二步引入的柱若作起点，只能去第一步独有的柱。第三步又用该柱，便也无法直达。这给出 $4,3,2$ 的分档上限。
- 两切点各有两根可用外柱，两组不能完全相同。若恰有一根公共柱，在新盘使用公共柱的动作上，两个端点在旧盘投影中都为空，因此可以只对所计盘在该动作以后换名。[两步计数](research/next32/middle-64.md)中交换与倒放的论证不需要换名后的新盘路径仍然合法。
- 在 $s=b$ 时，末段左端的外盘若其柱此后不再被新盘使用，则该柱必为禁柱，终点两禁柱均空。右端在允许外柱的盘倒放至相应末用时刻也得到疏散。若 $s=18<b$，末观察改为第十九个切点，右端可用外柱在当前覆盖中都出现过，倒放仍可用，此时不使用末段直达上限三。
- 若全部所选旧盘在某一切点都在 $x$，直接倒放即可。否则第十九至最后一个切点各自都留下至少一枚所选外盘，下一段内必动。计费区间左开右闭，覆盖的公共边界动作属于新盘，既不计两次也不重复使用第十九个切点以前的费用。

#### 3. 独立计算

使用 Node.js 运行 **node research/audit84/check_high.mjs**。该[核验器](research/audit84/check_high.mjs)只读取两份权重文件，没有导入项目内的 Python 程序。它检验给定数学约束下的有限不等式，不负责证明约束本身。

**按连续静止段倒推。** 位置层为观察时刻。对于每个单盘状态，记录当前柱型和累计步数 $p<16$。以末端费用为零，向起点倒推，每走一步额外加一单位，故起点要验证的是加权和加实际步数至少为 16。对 $x$ 上零步的部分，直接枚举连续静止的最大区间 $[i,k]$，其后若还有区段，下一段必须移动。对分裂 $a:j:t$，凡 $i\le j<k$，要求 $i\le a$ 且 $k\ge t$。这与原证明的静止条件等价。所有跨越的 $x$ 观察逐次计费。块内不用柱 $w$ 的静止仍按单个区段处理，不被此限制删除。由此逐层枚举了每一条满足条件的轨迹。

**分裂树。** 同一前缀的节点必须选同一活动区间 $[a,t]$，且 $a\le j<t$。给每个选择分配父节点质量的 $1/(t-a)$，逐叶相加。程序排除重复、越界和叶子互为前缀的情形。有限树有任何缺支都会损失正质量，因此根质量为一且叶质量和恰好为一，等价于所有选择均得到处理。计算用大整数，公分母取 $(s!)^s$，因为每个选择至少移除一个间隔。

**上限与余量。** 五至七次覆盖逐档搜索互不重叠的虚拟转移，八次及以上逐段对 $z_i=0,1,2$ 直接求最坏代价。普通整数项的输入权重分子之和逐行限制在 $10^{12}$ 以下。每列上限至多 369，单盘系数至多 16，各项及其和均在精确整数范围内。结果如下。

| 覆盖数 | 行数 | 最小严格余量 |
|---|---:|---:|
| 5 | 240 | $698766/10^6$ |
| 6 | 576 | $2545717/10^6$ |
| 7 | 1344 | $552455/10^6$ |
| 至少 8 | 1602 | $199122/10^7$ |

前面三类分别检查 23040、110592、516096 个长度档与分裂下标组合。最后一类最小余量出现在 $s=14$。四类结果均与原核验一致。

### A59. 35、56 盘的基础复审与两至四次覆盖的反向核验

这是我的推断，不是文献里的原话。本轮复审保留原来的候选结论。对 [35、56 盘的基础稿](research/audit84/base.md)补核了切分、移柱、短段费用和有限容量，另对[旧盘轨迹](research/audit84/paths.md)作了反向验算。详细推导见两份复审稿。以下写出新核验的正确性论证。

在一行整数权重固定时，给每个单盘轨迹记费用为原加权和加上实际移动次数乘以分母。对观察点 $i$、所在柱型和累计步数 $p\le15$，记从此状态到终点所需的最小剩余费用为 $G$。终态为零。已知下一层的值时，枚举所有允许的下一柱型与步数增量 $m\le15-p$，把本段费用加上下一层的 $G$，取最小值。每条允许轨迹都且只按它的下一段被分到某个候选项，故由倒序归纳得到初始的最小费用。另对从首次观察一直静止在 $x$ 的盘验算，覆盖最小塔高分裂的另一类。最小费用不低于十六倍分母即给出所需单盘不等式。

[反向核验器](research/audit84/check_paths.py)对 9 个输入文件的 806 行分别核对轨迹和上限，最紧的四次覆盖粗档余量为 $75576/10^6$。新盘预算由[另一个核验器](research/audit84/check_new.py)检查，包括两次覆盖的 1062 项、四次覆盖的 4656 个粗细档，以及虚拟六盘的 5739 条柱对序列。以上只检查指定的不等式及归约，未对所有汉诺塔路径做穷举。

### A60. 84 盘稿的新盘投影复审

这是我的推断，不是文献里的原话。参见[新盘投影复审](research/audit84/new.md)。复核未发现使主结论失效的路径或分档遗漏。统一检查中，把零次和一次覆盖的旧盘数下限放宽到 $55-r$，36 个零次覆盖预算最迟至第 21 层排空。一次覆盖 $r=8,9,10$ 时得到的长度上限为 $7,10,16$，分别小于所需的 $23,11,18$。这条复核路线直接从 $n\ge56$ 开始。新稿给出完整局部推导，以下记录应始终遵守的条件。

#### 1. 共同起点

若 $V_5(n)<32n-1249$，取最少盘数及该盘数的一条最短疏散。前段下界 $16n-369$ 给 $n\ge56$。删去任何盘都保留疏散，故各盘至多走 31 步。最大盘第一次到允许柱以后可以删掉它的后续动作。若它先从起柱 $A$ 去另一禁柱 $B$，删去该步并在后续路径交换 $A,B$，接口处其余盘都避开两柱，末态仍清空两柱。故最大盘恰走一步。

令 $H:u_0\to x$ 为首个终态底盘 $D$ 永久落位。设此时除 $D$ 外已有 $k$ 盘启动，尚有 $r=n-k-1$ 枚新盘。启动依盘从小到大进行，所以新盘比 $D$ 和其余旧盘都大。**不要求 $D$ 是最后启动的盘。** 第 $k+1$ 枚盘首次移动前，前 $k$ 枚已做一次疏散。此步之后 $A$ 上没有已启动盘，故到 $H$ 时回到 $A$ 的 $a$ 枚旧盘另各花一步。由最小性，前缀费用至少 $\max(16k-368,32k-1248)+a$。此后旧盘与新盘费用分别为 $Q,L$。在 $H$ 以后任取 $\min(k,55)$ 枚旧盘，只计它们的 $Q,a$，下文仍用 $k$ 表示所取枚数。有
$$
55-r\le k\le55,\qquad
Q+a+L\ge G(k,r):=16k-369+32r-480
\tag{1}
$$
即够。这里只需第二个不等式待证，第一项由 $n\ge56$ 和截取规则得到。

新盘只在 $A,B,y,z$ 上移动。相邻两步新盘动作不可能共用同一无序柱对，否则它们是同盘往返，删去两步也不妨碍中间较小的旧盘。若 $r>0$，最后一步新盘动作一定从禁柱到允许柱，否则连该步也可删。因此允许柱按末次使用先后命名为 $y,z$ 时，无须处理同一末用时刻。未用时取 $H$。在 $y$ 的末用时刻 $T$ 之前含当步，累计用齐四柱时，在补齐的那一步**之前**切开，令该步计入下一块。覆盖数 $b$ 给出 $b+1$ 个非尾块，之后接不用 $y$ 的尾块。若一个块仅一步，取它未用的任一柱即可。下一块首步会用到前块遗漏的每根柱，相邻未用柱必异。按终态在 $y,z$ 将新盘分作 $S,E$ 两组，大小为 $s,e$。

##### 1.1 先截断，再压缩柱对

记 $f(d)=2^d-1$，$g(0)=0$，$g(d)=2^{d-1}$（$d\ge1$）。在三柱上转移 $d$ 盘，考察最大盘首步前、末步后的两次小塔转移，归纳得总费至少 $f(d)$，最小盘至少走 $g(d)$ 次。故能转移至多五枚，从整塔出发至多启动六枚。

对一批较大的盘单独投影，把连续相同无序柱对合成一段。每段都是同一盘往返，可以缩成一步或零步。整塔转移至少有 $f(d)$ 段。如果只要求启动 $d$ 枚，则**先截到第 $d$ 枚首动当步**，再压缩各段。末段中只出现一次该盘，因同柱对段只涉及一盘，压缩不能删掉该步。压缩后仍先转移了上方 $d-1$ 枚整塔，故至少有 $g(d)$ 段。对完整路径先压缩再断言所有盘已启动会有抵消风险。

若该块还有 $i$ 枚更小的盘处于同一活动三柱，每个大盘动作时它们必须齐聚在第三柱。相邻段避开的柱不同，故段间至少各做一次 $i$ 盘整塔转移。若大盘最后全部到某终柱，且小盘也须在终柱，末段以后另有一次。若首段前小盘已从 $A$ 齐聚到另一柱，则最小盘先至少走 $\min(i,2)$ 步。理由是当 $i\ge2$ 时，最小盘的第一步先于其余各盘的首动，若只走一步就会挡住后来到达的较大盘。

因此在同一三柱块中新启动 $d\ge2$ 枚时，此前已启动而在活动三柱上的 $i$ 枚需满足
$$
\min(i,2)+(g(d)-1)g(i)\le31,\qquad
\text{块长}\ge 1+(g(d)-1)2^i .
$$
尾块有 $h>0$ 枚首次启动时，这 $h$ 枚是最大的盘，都属于 $E$。取 $j=e-h$，从第一枚新启动盘的动作 $R$ 起计，按整塔转移而非只启动计段，得到
$$
\min(j,2)+f(h)g(j)\le31,\qquad
\text{从 }R\text{ 起的长度}\ge f(h)2^j,\quad
L_E\ge\Phi_4(j)+f(h)2^j .
\tag{2}
$$
这里 $\Phi_4(j)$ 用在 $R$ 前，因为 $j$ 枚在 $R$ 时齐聚非源柱。代入 $d=2,\ldots,6$ 或 $h=1,\ldots,5$，两表的活动小盘上限都依次为 $5,4,3,1,0$。特别有 $e\le6$。

##### 1.2 换柱的适用条件

第一块不用 $a_1\ne A$，第二块不用 $p\ne A$。删去第二块开始时在 $p$ 上的全部保留盘。接口剩余盘同时避开 $a_1,p$。只在第一块交换 $a_1,p$，起点仍是 $A$，接口保持不变，前两块都不用 $p$。删掉的盘只在第二块冻结，其费用仍可单独在第一块估计。对称的末端拼接要求最后一块不用的柱异于终柱。各项条件都继承自原路径，投影后允许空块。

例如三块完成一座 $s\ge7$ 盘整塔的转移，第三块不能有首次启动的盘，否则式 (2) 施于整座塔给 $s\le6$。倒放也有此限制。因此中间块所不用的 $p$ 异于起终柱。若在 $p$ 冻结 $t$ 枚，首末两块各转移该塔一次，故 $t\le4$。删去这些盘后在首末两块分别换柱，余下 $s-t\le5$。首末两块长分别至少 $f(t)$，总费用至少 $2f(t)+f(s-t)$。若首末两块按长度至多各启动 $a,c$ 枚（末块倒放），则中块长至少
$$
f(s-t)-f(a-t)-f(c-t).
\tag{3}
$$
因为在拼接后的三柱路径中，可把两端各自的活动盘从相应整塔摆成指定配置。摆放 $q$ 枚至多 $f(q)$ 步。若最大盘要移动，先把小塔移到第三柱，把最大盘送到目标，再递归摆放其余盘。若最大盘不必移动，直接递归即可。

### A61. 整塔 85 盘

这是我的推断，不是文献里的原话。依赖 A57 的全局下界。详见[五柱 85 盘稿](research/next64/五柱85盘.md)。

#### 1. 新斜率与首个待证点

目标为
$$
 V_5(n)\ge64n-3905 .
$$
前稿给出 $V_5(n)\ge32n-1249$，已覆盖 $n\le83$。若在 $n\le84$ 有反例，则必有 $n=84$，最短疏散中每盘至多走 63 步，否则删去该盘得到更小的反例。

沿用[切分与记号](research/audit84/high.md)。$H$ 为首个允许柱底盘永久落位的时刻，该柱记为 $x$，从小到大最先启动的 $k+1$ 枚盘中，除该底盘以外的 $k$ 枚称为旧盘，尚未启动的 $r$ 枚称为新盘。$P$ 为截至 $H$ 含当步的费用，$Q,L$ 分别为其后旧盘和新盘的费用。有 $k+r=83$，$P\ge1+V_5(k)\ge32k-1248$，故只须证
$$
 Q+L\ge32k+64r-2593 . \tag{1}
$$
另写 $\Delta=L-64r+1344$。式 (1) 等价于 $32k-Q-1249\le\Delta$。新盘在 $A,B,y,z$ 四柱从 $A$ 起步，终点只占 $y,z$。记两根允许外柱中较早末用的为 $y$，其末用时刻为 $T$，未用则为 $H$。对新盘计至 $T$ 的完整覆盖次数 $b$，每次覆盖完成的动作兼作下一段首步。

#### 2. 零次及一次覆盖

三柱上转移七枚盘要求最小盘至少移动 64 次，因此最多转移六枚，整塔出发至多启动七枚。

**零次覆盖。** 记最终落在 $y,z$ 的盘数为 $s,e$，$s+e=r$。由[三柱拼接](research/next32/zero-62.md)第 1 节，两批均可投影成三柱整塔转移，故 $s,e\le6$ 且 $L\ge2^s+2^e-2$。用 $k=83-r$，式 (1) 只需 $Q+L\ge8k+40r-601$。

当 $r=0$，在 $H$ 其余四柱上的旧盘全要移动。禁柱最终为空，允许柱的当前底盘也不能永久不动，否则早于 $H$ 就已固定。每组 $j$ 枚盘的最大者首动时，其余 $j-1$ 枚已完成疏散。因此每组至少走 $8j-104$ 步，给出 $Q\ge8k-416$。

当 $1\le r\le8$，在新盘第一步刚结束时切开。位于 $x$ 的旧盘倒放到 $H$，每组 $j$ 枚至少走 $8j-97$ 步。余下两根空闲外柱上的旧盘各有一个共同方向使全组移动。若该柱自 $H$ 起曾无旧盘，倒放到这一时刻即可。否则 $H$ 时的旧盘底盘仍在原位，以后必动，迫使全组正向移动。因此两组各可用 $8j-104$，合计 $Q\ge8k-305$。当 $r\le7$ 足够，$r=8$ 时再加 $L\ge30$。

当 $r\ge9$，截至 $T$ 必用过三柱，否则只能没用过 $y$ 或只用过 $A,y$，后者因相邻柱对不重复而至多一步，均有 $r\le7$。在 $T$ 切开。两根空闲外柱中有一根在此前已使用，故可逆放得到疏散。两根均可正放至下次使用，若不再使用则必为禁柱，正放至终点即可。对 $x$ 上的组和只取正向的组各用 $8j-97$，对双向组用 $2(4j-21)$，得 $Q\ge8k-236$。在 $r=9,10,11,12$ 时 $L$ 分别至少 $46,62,94,126$，均有 $L\ge40r-365$。

**一次覆盖。** 在唯一覆盖完成处，两根空闲外柱均可正反投影为疏散。结合 $x$ 组，得 $Q\ge8k-181$，故只须 $L\ge40r-420$。证明 $r\le13$ 即可，因为插入十枚虚拟小盘，三次四柱转移各至多 49 步，给
$$
 L\ge V_4(r+10)-147\ge32r-307\ge40r-420 .
$$

将截至 $T$ 的两块未用柱记为 $a,p$，有 $a\ne A,p\ne y,a\ne p$。若尾段没有新启动盘，$p=A$ 时至多启动七枚。若 $p\ne A$，第二块停在 $p$ 的盘在第一块转移，至多六枚。删去它们并在首块交换 $a,p$，接口两柱都空，剩余至多再启动七枚。若尾段有 $h$ 枚新启动，则 $h\le6$，最终落在 $z$ 的 $e$ 枚中另外 $j=e-h$ 枚在尾段要做至少 $2^h-1$ 次三柱转移。若 $e\ge8$，其最小者至少走 $(2^h-1)2^{j-1}\ge64$ 步。故 $e\le7$。按[一次覆盖的两块拼接](research/next32/one-62.md)第 2 节有 $s\le6$。其中 $p=A,a=y$ 时，从正反两端都要在三柱上启动全部 $s$ 枚，若 $s\ge7$ 最小者两端合计至少 $2^{s-1}$ 步，也被排除。由此 $r\le13$。

#### 3. 可随覆盖数选择的盘数截断

在 $b+1$ 个非尾块和尾块之前分别转移 $d$ 枚虚拟小盘，末次停至 $y$，见[虚拟盘引理](research/next/virtual-six.md)。设 $\Phi_4(d)$ 为四柱整塔费用。由 $V_4(t)\ge\max(32t-480,64t-1344)$ 得
$$
 \Delta\ge B+32(27-d-r)_+,\qquad B=64d-(b+2)\Phi_4(d). \tag{2}
$$
取 $K=56+d$，$\ell=\min(k,K)$，只选任意 $\ell$ 枚旧盘，步数为 $Q'$。因 $k-K=27-d-r$，若能证
$$
 32\ell-Q'-1249\le B ,
$$
则把其余旧盘的费用按零计也已足够。等价地，只须 $16\ell-Q'-369\le B-16(\ell-55)$。这一步允许继续使用前一斜率的十五步轨迹，超过十五步的盘对左侧的未扣常数部分贡献非正。

#### 4. 二至十七次覆盖

按[至少八次覆盖稿](research/next32/high-all.md)的计数列，观察 $H$、每个覆盖完成时刻及终点，取 $s=b$。这里不使用分裂，不使用短块节省，只用每个区段的局部上限。第二至末段的 $U,W$ 各至多二，$U+2W$ 至多六。外柱两步盘上限八只在第二至倒数第二段使用。上述计数的证明只依赖相邻切点，故也适用于 $2\le b<8$。盘数列上限改为 $K$。

每个 $b$ 用[一行有理权重](research/next64/weights85.txt)，按累计步数及是否在 $x$ 两种状态检查所有轨迹。以 $A$ 表示各列上限乘权重求和再减 369，核验器逐行证明 $16\ell-Q'-369\le A$。下表依覆盖数从小到大列出两行整数。因左侧为整数且 $\ell\le K$，比较即得第 3 节目标。

| $b$ | $d$ | $K$ | $\lfloor A\rfloor$ | $B-16(K-55)$ |
|---|---:|---:|---|---|
| 2–3 | 10 | 66 | 252, 193 | 268, 219 |
| 4–9 | 6 | 62 | 151, 123, 102, 85, 73, 63 | 170, 153, 136, 119, 102, 85 |
| 10–17 | 3 | 59 | 55, 49, 44, 39, 35, 31, 28, 25 | 68, 63, 58, 53, 48, 43, 38, 33 |

#### 5. 至少十八次覆盖

取 $d=1,K=57$，故 $B=62-b$。若某个覆盖切点全部 $\ell$ 枚都在 $x$，则 $Q'\ge V_5(\ell)\ge32\ell-1249$，直接用 $Q\ge Q'$ 与 $\Delta\ge0$。当 $k>K$ 时须再补 $32(k-K)$。此时 $r<26$，不用虚拟盘直接用 $L\ge32r-480$，得 $\Delta\ge32(27-r)>32(k-K)$，故仍足够。

否则选取第十九个覆盖刚完成时刻为前缀终点，$b=18$ 时改用整条路径终点。记这段所选旧盘的费用为 $Q'_0$。复用[前稿](research/next32/high-all.md)中 $s=18$ 的 237 个分裂叶子，仅把盘数列从 55 改为 57。加权上限扣 369 后最大为 $129509587/10^7<13$。由整数性得 $16\ell-Q'_0-369\le12$。第十九至第 $b$ 个切点均有一枚所选旧盘在外，向下一个切点或终点各至少移动一次，合计至少 $b-18$ 步。于是
$$
 32\ell-Q'-1249\le12+16(\ell-55)-(b-18)\le62-b .
$$
所有分支均满足式 (1)。

#### 6. 结论与复算

在五柱上先把最小 56 盘移到一根允许柱，再在其余四柱疏散 28 盘。费用 $1023+448=1471$，与下界相合。因此
$$
 V_5(84)=1471,\qquad d_5(85)=2943.
$$
在仓库根目录运行 **python -B research/next64/check85.py**。[程序](research/next64/check85.py)使用 Python 标准库复核整数权重和费用。搜索权重使用了浮点优化，核验不依赖数值优化结果的精度。$\square$

### A62. 带逐盘限额的四柱分块引理

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/blocks.md)。设 $j\ge5$，每盘至多 $2^j-1$ 步。下表为上界，未主张最优。

#### 1. 假设和结果

设整数 $j\ge5$。每盘至多移动 $M=2^j-1$ 次，令 $g(0)=0,\ g(d)=2^{d-1}$（$d\ge1$），$f(d)=2^d-1$。四柱路径从起柱 $A$ 的完美塔出发，按时间分成 $m$ 块，第 $i$ 块不用柱 $p_i$，满足
$$
p_1\ne A,\qquad p_i\ne p_{i+1}\quad(1\le i<m).
$$
各块可以为空，多于一根柱未用时，只需能作出上述选择。定义 $A_m$ 为这类路径中启动盘数的上确界。另要求终态是一座位于 $Y\ne A$ 的完美塔，且 $p_m\ne Y$，定义 $T_m$ 为此时塔高的上确界。启动指该盘原先未动过而首次移动。正放取前几块满足 $A_m$ 的首端要求，整塔转移倒放也满足首端要求，因为末块允许 $Y$。

| 块数 $m$ | $A_m$ 上界 | $T_m$ 上界 | 覆盖数 $b=m-1$ | 五柱疏散中新盘数 $r$ 上界 | $j=6$ |
|---:|---:|---:|---:|---:|---:|
| 1 | $j+1$ | $j$ | 0 | $2j$ | 12 |
| 2 | $2j+1$ | $j$ | 1 | $2j$ | 12 |
| 3 | $2j+1$ | $2j-1$ | 2 | $3j-1$ | 17 |
| 4 | $3j$ | $2j$ | 3 | $3j+1$ | 19 |
| 5 | $3j+1$ | $2j+1$ | 4 | $3j+2$ | 20 |
| 6 | $3j+3$ | $2j+1$ | 5 | $3j+3$ | 21 |
| 7 | $3j+4$ | $3j-1$ | 6 | $4j$ | 24 |
| 8 | $4j+1$ | $3j$ | 7 | $4j+1$ | 25 |
| 9 | $4j+2$ | $3j+1$ | 8 | $4j+2$ | 26 |

应用于[五柱疏散切分](research/next64/五柱85盘.md)时，$m$ 只数截至 $y$ 末用时刻的非尾块。尾块不再用 $y$。非尾块各至多用三柱，完成一次覆盖的动作计入下一块，故下一块首步引入上一块漏用的每根柱。原来的分块和未用柱在删盘投影后保留。$T=H$ 即无非尾动作时，第一块可以为空，任选一根异于 $A,y$ 的未用柱即可。新盘终落 $y,z$ 的两组依次记为 $S,E$。

#### 2. 三柱动作和通用递推

三柱转移 $d>0$ 盘，最大盘首动前、末动后均须转移上方 $d-1$ 盘，递推得总费至少 $f(d)$，最小盘至少走 $g(d)$ 步。三柱启动 $d$ 盘，最大者首动前须转移其余 $d-1$ 枚，故 $A_1\le j+1,T_1\le j$。

考虑某一块有 $d\ge2$ 枚盘首次启动，另有 $i$ 枚较小且此前已启动的盘留在这三根活动柱上。只看这 $d$ 枚，**先截到其中最大者首次移动的当步**，再将连续相同无序柱对的动作并段。每段只有单盘往返，压缩成一步或零步，末段仍保留最大者的首动，因此至少有 $g(d)$ 段。段间较小的 $i$ 枚必须从一根柱整塔换到另一根。在首段前它们已从 $A$ 聚至非源柱，最小者至少走 $\min(i,2)$ 步，因为若有两枚或以上，最小者只动一次会挡住后来到达的大盘。于是
$$
\min(i,2)+(g(d)-1)g(i)\le M,\qquad d+i\le j+2.
\tag{1}
$$
第二个界在 $i=0$ 时由 $A_1$ 给出。$i>0$ 时若 $d+i\ge j+3$，由 $g(d)-1\ge 2^{d-2}$ 得段间费至少 $2^j$。若取等 $d+i=j+2$，则 $i\ge3$，因为 $i=1,2$ 时左侧分别至少为 $1+2^j-1$ 和 $2+2(2^{j-1}-1)$。

若 $h>0$ 枚在尾块才启动且最终整塔到 $z$，此前已启动的另 $i$ 枚也在该块的三柱中并最终到 $z$，则有
$$
\min(i,2)+f(h)g(i)\le M,\qquad h+i\le j+1 .
\tag{2}
$$
因为 $h$ 枚转移有至少 $f(h)$ 段，最后一段之后还要再转移一次其余小盘。$i>0$ 时 $f(h)g(i)\ge 2^{h+i-2}$，$i=0$ 时 $h\le j$。若 $h+i=j+1$，同样排除 $i=0,1,2$。

令第 $m$ 块首次启动 $d$ 枚。$d\le1$ 时前 $m-1$ 块的上限加一即可。$d\ge2$ 时 $p_m\ne A$，冻结在 $p_m$ 的盘都已在前 $m-1$ 块完成一座从 $A$ 到 $p_m$ 的塔转移，且 $p_{m-1}\ne p_m$。其余已启动盘用式 (1)。由此
$$
A_m\le\max\{A_{m-1}+1,T_{m-1}+j+2\}\quad(m\ge2).
\tag{3}
$$
整塔转移中选取最大盘的任一动作。若发生在前 $\lceil m/2\rceil$ 块，正放至该前缀已全部启动。否则倒放至前 $\lceil m/2\rceil$ 块也已全部启动。故
$$
T_m\le A_{\lceil m/2\rceil}.
\tag{4}
$$

#### 3. 两块和三块的关键情形

##### 3.1 两块

写前两块未用柱为 $a,p$。若 $p=A$，启动数至多 $j+1$。否则在 $p$ 冻结的 $U$ 盘已在第一块完成三柱整塔转移，故 $|U|\le j$。删除 $U$，第一块末剩余盘避开 $a,p$。交换第一块的 $a,p$，起点不变，与第二块接口仍合，拼成三柱路径。故 $A_2\le j+(j+1)=2j+1$。

若两块完成到 $Y$ 的整塔转移，因 $p\ne Y$，接口无盘在 $p$。交换第一块 $a,p$ 并拼接，若新起柱异于 $Y$，仍是三柱整塔转移。若相同，必为 $p=A,a=Y$，接口时 $Y$ 全空。设塔高 $t\ge2$，则前后分别从 $Y$ 正放、倒放要启动全部盘，最小盘至少走 $2g(t-1)=g(t)$ 步。故 $T_2\le j$，并且无论哪种情形，最小盘均至少走 $g(t)$ 步，$t=1$ 时用原转移至少一步。

##### 3.2 一次齐聚所需的费用

设第三块不用 $c\ne A,p$，前两块恰好启动了 $j+i$ 枚，第三块开始时其中有 $j$ 枚位于 $c$，记为 $F$。其余 $i>0$ 枚称为活动盘。假定活动盘在第三块内某一刻齐聚在一根非源活动柱。从全路径起点到此刻，**活动盘中最小者至少移动 $g(i)$ 次**。

当 $i=1,2$ 时，用齐聚时的最低费用 $\min(i,2)$ 即可。以下 $i\ge3$，所以 $p\ne A$。第二块停在 $p$ 上的 $U$ 盘全属活动盘，且 $i-1\le |U|\le i$，下界来自第 3.1 节的拼接。$|U|=i$ 时第一块已经足够。否则记唯一未冻于 $p$ 的活动盘为 $b_0$，$U$ 中最大者为 $D$。

若 $b_0>D$，则 $U$ 自 $p$ 还要整塔换柱一次。齐聚目的地异于 $p$ 时由终点迫使。若目的地为 $p$，$b_0$ 在第三块开始时不在 $p$，其后入柱时 $U$ 必须齐聚第三柱。因此活动盘中最小者至少走 $2g(i-1)=g(i)$ 步。

若 $b_0<D$，设 $F$ 中小于 $D$ 的有 $v$ 枚。$D$ 的盘号为 $i+v$（从 1 开始），它在第一块启动，故 $i+v\le j+1$。若 $v=0$，删去 $U$ 的两块拼接中 $F$ 是一座 $j$ 盘三柱转移塔。$b_0$ 在它们首动前和相邻柱对段之间至少走了 $1+(2^j-2)=M$ 步，不能再移动。第三块开始时它不在 $p$，而比它大的 $D$ 在 $p$。此后 $D$ 无法进入 $b_0$ 所在柱，活动盘不能齐聚，矛盾。

设 $v\ge1$。第一块在 $D$ 首动前，整体最小盘已走至少 $2^{i+v-2}$ 步。若最小盘属活动盘，则这已不少于 $g(i)$。否则它属于 $F$。在删去 $U$ 的拼接中，大于 $D$ 的 $j-v$ 枚 $F$ 都在 $D$ 首动后才启动，并完成从 $A$ 到 $c$ 的三柱转移。其相邻柱对段之间，较小 $v$ 枚 $F$ 和 $b_0$ 每次整塔换柱，末段之后最小盘还须去 $c$。三项时间不重叠，合计至少
$$
2^{i+v-2}+(2^{j-v}-2)2^v+1
=2^j+1+2^v(2^{i-2}-2)>M,
$$
矛盾。引理得证。

##### 3.3 三块启动数

若第三块启动 $d\ge2$ 枚，第 3.1 节及式 (1) 只剩总数 $2j+2$ 待排除。此时冻结在第三块未用柱 $c$ 的有 $j$ 枚，另有 $i+d=j+2$，$i\ge3$。在该块第一枚新启动盘首动时，活动的 $i$ 枚已齐聚到非源柱。由第 3.2 节及式 (1) 的段间计数，最小活动盘合计至少走 $g(i)+(g(d)-1)g(i)=2^j$ 步，矛盾。

若 $d=1$ 且总数为 $2j+2$，则前两块共启动 $2j+1$ 枚。由第 3.1 节，恰有 $j$ 枚 $U$ 在第二块冻结于 $p$。在第三块唯一新启动盘首动时，除 $c$ 上的盘外，已启动盘都齐聚到非源柱。这根柱必须是 $p$，否则 $U$ 再转移一次，最小者累计至少 $2g(j)=2^j$ 步。同样，任何大于 $U$ 全体的盘不能在第三块进入 $p$，否则当步要求 $U$ 整塔让开。$U$ 的最大者最晚是第 $j+1$ 枚，故齐聚数至多 $j+1$。$c$ 上的盘从前两块整塔转移而来，至多 $j$ 枚。只能分别取等，第 3.2 节给 $g(j+1)=2^j$ 步，矛盾。若 $d=0$，用 $A_2$。这证明 $A_3\le2j+1$。

##### 3.4 三块整塔转移

只看塔高 $s\ge j+2$。最后一块不能有新启动盘，否则其余盘也都在活动三柱内，式 (2) 给 $s\le j+1$。倒放也成立。故中块未用柱 $p$ 异于起终柱，否则正放或倒放只能靠一块启动全部盘。中块冻结 $u$ 枚，首末块各转移它们一次，$u\le j-1$。删去后，在首末块分别交换该块未用柱和 $p$，因接口处两柱皆空，起终点也未改变，余下 $s-u$ 枚完成三柱转移。故 $s\le2j-1$。若 $s=2j-1$，最小盘或属于冻结的 $j-1$ 枚，或属于余下的 $j$ 枚，在两种情况下都至少走 $g(j)$ 步。

#### 4. 四至九块

**四块整塔。** 只看 $s\ge 2j+1$，必要时倒放，使最大盘在第二块移动。若第二块未用柱 $p$ 冻结 $u$ 枚，则 $u\le j$，删后前两块拼接启动 $s-u\le j+1$ 枚。故只剩 $u=j$。记第三、四块未用柱为 $q,c$。只看这 $j$ 枚，第三块从 $p$ 整塔开始，第四块以 $Y$ 整塔结束，且 $p\ne q,c\ne Y$。交换第四块的 $q,c$，接口两柱都空。若新终柱不同于 $p$，后两块合计至少用最小盘 $g(j)$ 次。若终柱为 $p$，也有中途清空 $p$ 的时刻。原终柱非 $p$ 时必有 $Y=q,c=p$，接口即空。原终柱为 $p$ 时，最大盘在第二块结束时不在 $p$，其后入柱时 $p$ 上这 $j$ 枚全须离开，且换名不动 $p$。故有一次清空、复原，合计仍至少 $2g(j-1)=g(j)$ 次。加第一块已达 $2^j$，矛盾。得到 $T_4\le2j$。

**四、五块启动。** 基于式 (3)，若四块达到 $3j+1$ 或五块达到 $3j+2$，最后一块均须启动 $d\ge2$ 枚，冻结盘数 $t$ 分别为 $2j-1,2j$，另外 $i+d=j+2$，$i\ge3$。先证四块情形，再在五块使用已改进的 $A_4$。

将最后的冻结柱记为 $c$。其上 $t$ 枚在此前完成到 $c$ 的整塔转移，倒数第二块不用的柱异于 $c$。由于 $t\ge j+2$，由式 (2) 这 $t$ 枚在倒数第二块开始前已经全部启动。倒数第二块至多再启动一枚盘。否则两枚新启动盘分成至少两个柱对段，其间 $t$ 枚要在三柱上整塔换柱，矛盾。因此四块时 $t+i\le A_2+1\le2j+2$，五块时 $t+i\le A_3+1\le2j+2$。五块已矛盾。四块时只能 $i=3$，前两块恰好启动 $2j+1$ 枚，第三块启动一枚。

四块的这个等号情形，第二块未用柱 $p$ 冻结了 $j$ 枚 $U$，而 $p\ne c$，后一条由 $t$ 枚的三块转移得出。第三块唯一新启动盘首动时，$t$ 枚都齐聚在 $c$，否则尚须整塔转到 $c$。$U$ 都比这枚新启动盘小，且在第三块开始时位于活动柱 $p$，因而也同时聚在 $c$。$U$ 在第一、三块分别完整转移一次，矛盾。故 $A_4\le3j,A_5\le3j+1$。

**五、六块整塔和六、七块启动。** 式 (4) 给出 $T_5,T_6\le A_3\le2j+1$。连续两次用式 (3) 得 $A_6\le3j+3,A_7\le3j+4$。

**七块整塔。** 反设 $s\ge3j$。最前、最后三块各至多从相应整塔启动 $2j+1$ 枚，最大两枚都只能在中块移动。因此中块不用柱 $p$ 异于起终柱。冻结于 $p$ 的 $t$ 枚在两端各完成一次三块整塔转移。由第 3.4 节，$t\le2j-2$，否则最小者两端各付至少 $g(j)$ 次。中块的 $s-t\ge j+2$ 枚中，最大两枚要完成三柱整塔转移，至少有三个柱对段。其余 $s-t-2\ge j$ 枚都在活动柱中，在段间至少做两次三柱转移，最小者至少走 $2^j$ 步，矛盾。故 $T_7\le3j-1$。

**八、九块。** 式 (4) 给 $T_8\le A_4\le3j$，$T_9\le A_5\le3j+1$。式 (3) 给 $A_8\le\max(3j+5,4j+1)=4j+1$，$A_9\le4j+2$。

#### 5. 返回五柱的新盘数

若尾块无首次启动，则 $r\le A_m$。否则，$S$ 在非尾块已整塔转移，末块允许 $y$，故 $|S|\le T_m$，再由式 (2) 有 $r\le T_m+j+1$。由此直接得到表中 $m\ge4$ 的各项。当 $m=3$，若 $r=3j$，则 $|S|=2j-1$，尾块首次启动 $h\ge 3j-A_3\ge j-1$ 枚，于是 $|E|-h\le2$，与式 (2) 的取等条件矛盾。因此 $r\le3j-1$。

当 $m=1$，令 $w\in\{B,z\}$ 为非尾块未用柱。$S$ 完成一次三柱整塔转移。$E$ 在接口避开 $y,w$，在第一块交换 $y,w$ 后与尾块拼接，仍为三柱整塔转移。故 $r\le2j$。

当 $m=2$，只剩 $r=2j+1$。$s=|S|\le j$。若尾块启动 $h>0$ 枚，则 $s=j$ 且 $i=|E|-h=j+1-h\ge3$。在尾块首枚新启动盘动作时，第 3.2 节适用，$c=y$。余下 $i$ 枚较小 $E$ 盘中最小者至此已花 $g(i)$ 次，随后还须 $f(h)g(i)$ 次，合计 $2^j$，矛盾。若 $h=0$，第二块冻结 $j$ 枚于 $p$。这些盘全在 $E$，它们不能在尾块转移到别柱，故 $p=z$。任何大于它们全体的盘也不能在尾块进入 $p$，因为会迫使冻结盘先整塔让开。冻结最大者至多排第 $j+1$，故 $|E|\le j+1$，只能 $s=j, |E|=j+1$。在尾块终点应用第 3.2 节，得 $g(j+1)>M$，矛盾。

表中 $j=6$ 适用于 $V_5(n)<64n-3905$ 的最少盘数反例，因为删去一枚走至少 64 步的盘会得到更小的反例。以上只限制新盘数，仍须另证旧盘和新盘的合计费用下界。

### A63. 五柱斜率 64 下排除一次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/one.md)。结合[整数复核](research/next64/check_one.py)，排除斜率 64 最小反例中恰有一次覆盖的情形，对反例盘数不设上限。

#### 1. 切分及目标

起柱为 $A$，另一根终点禁柱为 $B$。记第一根允许柱的终态底盘永久落位的动作为 $H:u_0\to x$，该底盘为 $D_*$。除 $D_*$ 外已启动的有 $k_0$ 枚，称为旧盘，尚未首动的有 $r$ 枚，称为新盘。记截至 $H$ 含该步的费用为 $P$，其后全部旧盘费用为 $Q_0$，全部新盘费用为 $L$。故 $n=k_0+1+r$。

由 $V_5(n)\ge32n-1249$ 得 $n\ge84$。每枚盘至多走 63 步，否则删去这枚盘就得到更小反例。在第 $k_0+1$ 枚盘首动以前，较小的 $k_0$ 枚已完成一次疏散。$H$ 时位于 $A$ 的 $a_0$ 枚旧盘各自在那次疏散以后还必须回到 $A$。把第 $k_0+1$ 枚盘的首动也计上，由最小性及前段下界得
$$
P\ge1+V_5(k_0)+a_0
\ge 64k_0-3904+32(83-k_0)_++a_0 .
$$
任取 $k=\min(k_0,83)$ 枚旧盘，以下只计这批盘在 $H$ 后的费用 $Q$ 及它们在 $a_0$ 中的份额 $a$。因为 $Q+a\le Q_0+a_0$，只须证明
$$
Q+a+L\ge 63+64r-32(83-k),\qquad 83-r\le k\le83. \tag{1}
$$

新盘只能用 $A,B,y,z$。记 $y$ 为两根允许外柱中较早末用者，$T$ 为它被新盘最后使用的时刻。相邻新盘动作的无序柱对不同，否则可删去同盘往返，穿插的旧盘都较小，仍可合法移动。只看新盘动作，直至 $T$ 含当步，假定仅在 $C$ 第一次用齐四柱，并从 $C$ 当步重新开始计数后再未用齐。首块在 $C$ 以前，长 $u$。中块从 $C$ 到 $T$ 两端均含，长 $d$。尾块在 $T$ 以后。三块各自避开一柱，依次记为 $c,p,y$。有 $c\ne A$，$p\ne c,y$，因为 $C$ 用到 $c$，$T$ 用到 $y$。

#### 2. 至多十二枚新盘

将最终在 $y,z$ 上的新盘分为 $S,E$ 两批，枚数为 $s,e$。尾块才首次启动的 $h$ 枚是最大的一批，都属于 $E$。记 $j=e-h$，$m=s+j=r-h$。令
$$
f(v)=2^v-1,\qquad g(0)=0,\qquad g(v)=2^{v-1}\ (v\ge1).
$$
三柱整塔转移 $v\ge1$ 枚至少花 $f(v)$ 步，最小者至少花 $g(v)$ 步。后者由最大盘首动前、末动后各一次上方整塔转移归纳。三柱从整塔出发启动 $v$ 枚至少花 $g(v)$ 步，因为第 $v$ 枚首动前必须完成其上方整塔转移。故三柱整塔转移至多六枚，启动至多七枚。

##### 2.1 尾块

设 $h>0$，记尾块首个启动未动盘的时刻为 $R$。从 $R$ 起只看最大的 $h$ 枚，完成一次三柱整塔转移，所以 $h\le6$。将投影中使用同一无序柱对的连续动作合为极大段。每段都是同一盘往返，可压缩成零步或一步，故至少有 $f(h)$ 段。另 $j$ 枚 $E$ 盘在每一段的大盘动作时只能齐聚在第三柱。它们在相邻段之间及末段以后，合计至少完成 $f(h)$ 次三柱整塔转移。最后一次是为了从最后一个大盘动作避开的柱到达 $z$。

此前这 $j$ 枚已从 $A$ 齐聚到另一柱，至少花四柱整塔费用 $\Phi_4(j)$。最小者若存在，至少已动一次。$j\ge2$ 时它至少已动两次，因第一次离开 $A$ 时较大的同批盘尚未启动，若直接永久落到齐聚柱就会挡住它们。因此
$$
\begin{array}{c|rrrrrr}
h&1&2&3&4&5&6\\ \hline
j\text{ 的上限}&6&5&4&3&1&0
\end{array}
\qquad
L_E\ge \Phi_4(j)+f(h)2^j . \tag{2}
$$
超过各上限，最小者的费用依次至少是 $2+64,2+96,2+112,2+120,2+62,1+63$，均超过 63。故 $e\le7$。尾长至少 $f(h)2^j$。当 $h=0$ 时这项为零，$L_E\ge\Phi_4(j)$ 直接由整塔投影得出，不使用表中 $j$ 的上限。

##### 2.2 首块和中块

若 $p\ne A$，中块不用的 $p$ 是 $B,z$ 之一。设中块始终留在 $p$ 的新盘集为 $U$，$|U|=t$。它们都属于较早启动的 $j$ 枚 $E$ 盘，首块已完成三柱整塔转移，故 $t\le\min(j,6)$。删去它们后，首块与中块交界处 $c,p$ 都空。在首块交换 $c,p$，起柱不变，拼接后前两块全程不用 $p$，各枚保留盘的移动次数不变。因此 $m-t\le7$。只投影 $S$，在这三柱上完成从 $A$ 到 $y$ 的整塔转移，故 $s\le6$ 且 $L_S\ge f(s)$。

若 $p=A$，置 $t=0$。中块不能启动，首块已启动 $m\le7$ 枚。只看 $S$，交界处 $A,c$ 同空。若 $c\ne y$，交换首块中的 $A,c$ 后，与中块拼成从 $c$ 到 $y$ 的三柱整塔转移。若 $c=y$，首块正放、中块倒放都要从整塔启动全部 $s$ 枚。当 $s\ge2$，合计至少 $2g(s)$ 步，最小者至少 $2g(s-1)$ 步。$s=0,1$ 时直接计费。故仍有 $s\le6$ 和 $L_S\ge f(s)$。

于是 $h>0$ 时有 $r=s+e\le13$，$h=0$ 时有 $r=m\le7+t\le13$。

##### 2.3 排除十三枚

**若 $h=0$。** 必有 $t=6,p\ne A$。$U$ 的最小者在首块已动至少 32 次，尾块中不能再把这六枚在三柱上整塔转往别柱。因此 $p=z$，否则终态就要求这样的转移。任何比整个 $U$ 大的盘也不能在尾块进入 $z$，因为它进入时六枚都须齐聚在另一柱。首块至多启动七枚，第 8 至 13 枚都大于整个 $U$，在 $T$ 时又不在 $z$，因此它们必须全去 $y$，恰好用完 $s\le6$ 的名额。

前七枚除 $U$ 外还剩一枚 $b$。在第 2.2 节拼成的三柱路径中，六枚较大的 $S$ 盘整塔转移至少有 63 个柱对段。$b$ 在它们首动前至少动一次，又在相邻段之间至少动 62 次。它在 $T$ 不在 $z$，还须再动一次，矛盾。

**若 $h>0$。** 此时 $s=6,e=7$，由 (2) 有 $3\le j\le6$，故 $m=6+j>7$，$p\ne A$。在 $R$ 以前，较小的 $j$ 枚 $E$ 盘中最小者至多走
$$
63-f(h)2^{j-1}=2^{j-1}-1
$$
步。由 $m-t\le7$ 得 $t\ge j-1$，而 $t=j$ 则首块内已超过这一上限。故 $t=j-1$。记唯一不在 $U$ 的早启 $E$ 盘为 $b$，$U$ 中最大者为 $D'$。

若 $b>D'$，则 $U$ 中最小者在首块已动至少 $2^{t-1}$ 次，在 $T$ 与 $R$ 间还要动至少 $2^{t-1}$ 次。确实，$R$ 时的齐聚柱若非 $p$，则 $U$ 已整塔转移。若是 $p$，则 $b$ 在 $T$ 以后进入 $p$ 时，更小的 $U$ 必须齐聚在另一柱。两种情况合计都超过 $2^{j-1}-1$。

若 $b<D'$，令 $v$ 为小于 $D'$ 的 $S$ 盘数。$D'$ 的新盘编号为 $j+v\le7$，故 $0\le v\le4$。若 $v=0$，则 $b$ 小于六枚 $S$ 盘，在三柱拼接中前两块就已走至少 63 步，$R$ 后还须动，矛盾。否则 $D'$ 在首块首次移动以前，新盘中最小者已走至少 $2^{j+v-2}$ 步。若最小者属于 $E$，已超过 $R$ 前上限。若它属于 $S$，再看三柱拼接中大于 $D'$ 的 $6-v$ 枚 $S$ 盘，它们都在 $D'$ 首动以后才启动。其相邻柱对段之间，更小的 $v$ 枚 $S$ 盘与 $b$ 每次都要整塔转移。最后一段结束后，最小者还须进入 $y$。总费用至少
$$
2^{j+v-2}+(2^{6-v}-2)2^v+1
\ge 2^{v+1}+64-2^{v+1}+1=65,
$$
矛盾。综上 $r\le12$。

#### 3. 中块的旧盘费用

取
$$
V(t)=\max(t,2t-3,4t-21,8t-97,16t-369,32t-1249),
\qquad W(t)=(\Phi_4(t+1)-1)/2.
$$
分别为五柱下界、四柱疏散距离。每次新盘动作后作观察。中块任一观察时，$k$ 枚所选旧盘在 $x,p$ 和另一空闲外柱上的枚数依次记为 $g,w,i$。由[复审笔记第 2 节](research/audit84/paths.md)，观察前、后分别至少花 $V(g)+V(w)+V(i)$ 及 $V(w)+V(i)$ 步。对 $x$ 塔倒放到 $H$，对两根外柱倒放至上次使用，正放至下次使用或终点即可。此处不需计入回源费 $a$。因而
$$
Q\ge (16g-369)+2(8w-97)+2(8i-97)=16k-757.
$$
若 $r\le8$，再加 $L\ge r$ 就够。将此界减去 (1) 右端，最小值在 $k=83,r=8$，仍为 4。

以下设 $9\le r\le12$。由第 2 节，$0\le s,h\le6$，$0\le j=e-h$，$0\le t\le\min(j,6)$，$m-t\le7$。令
$$
J=\max(f(s)+j, f(t)+g(m-t)),\qquad
L_*=\max(J,f(s)+\Phi_4(j))+f(h)2^j .
$$
则 $u+d\ge J,\ L\ge L_*$。第一项来自 $S$ 全部转移与 $j$ 枚首动，第二项来自冻结的 $t$ 枚及拼接后的 $m-t$ 枚启动。$p=A$ 时 $t=0$，首块本身已有这项启动费用。尾块与 $L_E$ 下界见 (2)。

反设 (1) 不成立。则
$$
Q+a\le B=62+64r-32(83-k)-L_* .
$$
若 $B<16k-757$ 即排除。否则中块每次观察后的旧盘费用必在
$$
[V(i)+V(w),\ B-V(k-i-w)-V(i)-V(w)] \tag{3}
$$
内。相邻两观察的自由活动柱不同，两点间费用至少
$$
\tau(i,i')=\max(i+i'-1,V(i),V(i')).
$$
前一柱首步离开和后一柱末步到达至多重复计一枚直达盘，正放与倒放各有一次疏散。

从中块末次观察往回推。对于给定 $i$，遍历 $0\le w\le k-i$ 取 (3) 全部非空区间。首层取这些区间最小左端，记为 $b_1(i)$。下一层对每个 $i$ 计算 $\min_{i'}(b_l(i')+\tau(i,i'))$，取各区间内不小于此值的最小数，再对区间取最小，记作 $b_{l+1}(i)$。不能满足约束的状态删去。按层归纳，实际中块长 $d$ 必能保留到第 $d$ 层，且 $C$ 后的旧盘费用至少为 $b_d=\min_i b_d(i)$。程序逐层计算至全空。因此 $H$ 到 $C$ 的所选旧盘费用加 $a$ 至多为
$$
B'=B-b_d .
$$

#### 4. 首块长度与旧盘费用

##### 4.1 长度分档

首块至多启动七枚。故 $d\ge g((m-7)_+)$。若 $j=0$ 则 $d\ne1$。否则 $C=T$，新盘从未用过的 $c$ 初为空，故 $C$ 把一枚新盘放到 $c$。此时早启的全是 $S$ 盘，$c=y$，而 $s=r-h\ge3$ 枚不可能在这一步同时放到 $y$。

中块至多启动 $\lfloor\log_2 d\rfloor+1$ 枚，故
$$
u\ge u_*=\max\left(J-d,\ f(t),\
g\bigl((m-\lfloor\log_2 d\rfloor-1)_+\bigr)\right).
$$
程序逐项验证 $u_*\ge10$。以 $10,14,26,31,40,60$ 中不超过 $u_*$ 的最大数为 $u_0'$。下文令 $B_*$ 表示同一 $(k,u_0')$ 档所有 $B'$ 的最大值。实际首块可能比 $u_0'$ 长，只需证明连 $u_0'$ 步也容不下。

##### 4.2 单个观察的双向下界

选首块第 3 至第 $u-2$ 步为内点，共 $u-4$ 个。内点两侧各还至少有两次首块新盘动作，相邻动作的空闲活动柱不同。内点处旧盘按所在柱 $x,c,\pi$ 分为 $X,Z,F$，其中 $\pi$ 为当步避开的另一活动柱，$i=|F|$。从内点倒放至 $H$ 的费用加 $a$ 记为负向费用，从内点正放至 $C$ 的费用记为正向费用。两者之和至多 $B_*$。$X$ 的疏散方向为负向，$Z$ 的疏散方向为正向，因 $C$ 使用 $c$。

设 $E(0)=D_0(0)=0$，对 $t>0$ 取
$$
E(t)=V(t-1)+1,\quad D_0(t)=2V(t-1)+1 .
$$
这里 $E(t)$ 表示从一柱出发使 $t$ 枚盘全部启动的下界，$D_0(t)$ 为整塔转移下界。两者取自最大盘首动及末动时的疏散。

**中间柱。** 在每个方向上，$F$ 的盘费都至少为
$$
T(i)=\min_{0\le b\le i}\{\max(V(i),D_0(i-b)+V(b))+b\}.
$$
在正向取特殊柱 $x$，负向取特殊柱 $c$。到相邻观察时，原 $\pi$ 已被使用，所以 $F$ 已完成一次疏散。若其中 $i-b$ 枚到了特殊柱，它们已做一次整塔转移，其余 $b$ 枚另做一次疏散。该 $b$ 枚在相邻观察时，要么在另一固定柱上，要么在新的空闲活动柱上。前者须在本方向末端腾空，正放时 $C$ 使用 $c$，倒放时 $H$ 的 $x$ 没有旧盘。后者在下一个观察动作就必须让开。所以 $b$ 枚都要再动一次。

**静止盘。** 在 $X,Z$ 各自与疏散方向相反的一侧，直到该侧末端未动者称为静止盘。程序每档先验证 $B_*<16k-596$。若没有静止盘，每组大小 $v$ 在两侧合计至少 $V(v)+E(v)\ge16v-201$；$F$ 两侧至少 $2V(i)\ge16i-194$。合计至少 $16k-596$，矛盾。

取最小静止盘为 $f_*$，所在组称为 $U$，另一固定柱组称为 $U'$。其盘数依次是 $\alpha,\beta$，满足 $\alpha+\beta+i=k$。$U$ 中小于 $f_*$ 的 $p'$ 枚在该组的非疏散方向均动过，$0\le p'<\alpha$。$U'$ 中小于 $f_*$ 的 $y'$ 枚在该组的非疏散方向也均动过，$0\le y'\le\beta$。记沿 $U$ 疏散方向的总费用为 $A_1$，相反方向为 $A_2$。则
$$
\begin{aligned}
A_1&\ge \max\{V(\alpha)+E(y'),\ V(\alpha+y')-D_5(p'+y')\}+T(i)=:L_1,\\
A_2&\ge \max\{V(\beta),\ W(\beta-y')+V(y')\}+E(p')+T(i)=:L_2. \tag{4}
\end{aligned}
$$

第一行第一项用 $U$ 的疏散及 $U'$ 的 $y'$ 枚盘全部启动。第二项把这 $y'$ 枚与 $U$ 合塔。从 $U$ 所在柱的整塔出发，只需把顶上 $p'+y'$ 枚按本内点的分布摆好，再播放真实投影。$U=X$ 时，补入的盘都小于 $f_*<D_*$，所以在 $H$ 时也避开 $x,u_0$。$U=Z$ 时，$C$ 的两端避开全部旧盘。故合塔投影确实完成五柱疏散。分塔费用上界 $D_5$ 采用
$$
D_3(t)=f(t),\quad D_b(0)=0,\quad
D_b(t)=\min_{0\le v<t}(2D_b(v)+D_{b-1}(t-v)),\qquad b=4,5 .
$$
三柱上若最大盘须移柱，可先将其上方移到第三柱、移动最大盘、再递归摆放。若最大盘无须移动，只递归摆放上方盘。四、五柱时选起柱与两根指定柱以外的暂存柱，先暂存最小 $v$ 枚，其余盘少用一柱摆放，最后分配暂存盘。两根指定柱可含起柱。

第二行利用 $f_*$ 在该方向全段静止，$U'$ 中较大的 $\beta-y'$ 枚不能使用 $U$ 柱。$U'=Z$ 时，$C$ 使用的两根外柱在剩余四柱内。$U'=X$ 且较大盘非空时，有 $f_*<D_*$，故 $u_0\ne c$，否则 $f_*$ 在 $H$ 会妨碍 $D_*$ 离开。因而 $x,u_0$ 也在剩余四柱内。故该批有四柱疏散界，较小的 $y'$ 枚另有五柱疏散界。再加 $U$ 中 $p'$ 枚的全部启动费和 $F$ 组费用，得到 (4)。

##### 4.3 只按一个盘数递推

对每个 $i$ 枚举 $\alpha=1,\ldots,k-i$，$\beta=k-i-\alpha$，以及 $p',y'$。在 $L_1+L_2\le B_*$ 的条件下，令 $\lambda(i)$ 为 $\min(L_1,L_2)$ 的最小值。无可行参数则删去 $i$。程序用
$$
V(\alpha)+V(\beta)+2T(i)+E(p')+E(y')\le B_*
$$
预先筛选，该式由 (4) 相加得出，且 $E$ 单调。因 $U$ 可以是两根固定柱之一，每个内点的负向费用一定落入
$$
[\lambda(i), B_*-\lambda(i)] .
$$
首层 $c_1(i)=\lambda(i)$。对下一层计算
$$
c_{l+1}(i)=\max\{\lambda(i),\min_{j}(c_l(j)+\tau(j,i))\}.
$$
超过区间右端者删去。相邻两个内点的负向费用之差就是其间所选旧盘的步数，至少为 $\tau(j,i)$。故由归纳，任何真实路径的每一内点对应状态都会保留。忽略固定柱上盘数和静止盘数在相邻内点间的联系只会放宽可行条件。

#### 5. 有限核验

在仓库根目录运行 `python -B research/next64/check_one.py`。程序仅用整数，逐项计算第 3 节中块递推、首块长度分档和第 4 节递推。下表格内为各档的 $B_*$ 及首个全空层，以斜线分隔。横线表示在中块或新盘条件处已排除。$k<75$ 的所有参数也均已排除。

| $k$ | $u_0'=10$ | 14 | 26 | 31 | 40 | 60 |
|---:|---:|---:|---:|---:|---:|---:|
| 75 | — | — | — | — | — | 338/1 |
| 76 | — | — | — | — | — | 378/1 |
| 77 | — | — | — | 370/1 | — | 418/1 |
| 78 | — | — | 362/1 | 410/1 | 362/1 | 458/4 |
| 79 | — | — | 410/1 | 450/1 | 426/1 | 498/10 |
| 80 | 362/1 | 418/1 | 458/1 | 490/6 | 487/4 | 538/19 |
| 81 | 410/1 | 458/1 | 506/6 | 530/12 | 532/12 | 578/33 |
| 82 | 458/1 | 498/3 | 553/15 | 570/20 | 571/21 | 610/40 |
| 83 | 506/3 | 538/8 | 586/21 | 602/27 | 605/29 | 642/56 |

共 36 档，全部至迟在第 $u_0'-4$ 层为空。因实际内点至少有 $u_0'-4$ 个，反设不可能成立。故 (1) 在一次完整覆盖时成立。$\square$

### A64. 斜率 64 下排除零次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/zero.md)。[整数程序](research/next64/check_zero.py)使用相邻两堆交集和尾段补盘。盘数不限。

#### 1. 反例与三柱投影

五柱初态为 $A$ 上整塔，终点 $A,B$ 同空。记末态各非空柱的底盘中最早完成末动的盘为 $D_*$，该步为 $H:u_0\to x$。其余允许柱记为 $y,z$。截至 $H$ 已启动 $k_0+1$ 枚，除 $D_*$ 外的 $k_0$ 枚为旧盘。剩下 $r=n-1-k_0$ 枚为新盘，全部更大，故不能再用 $x$。新盘在外柱 $A,B,y,z$ 做四柱疏散。用到一根柱指以它为动作的任一端点。将 $y,z$ 按新盘末次用到的时间排序，较早的 $y$ 对应时刻 $T$，未用作 $H$。零覆盖表示 $(H,T]$ 内新盘动作没有用齐四根外柱。

由前段下界 $V_5(n)\ge32n-1249$ 得 $n\ge84$。每盘至多走 63 步，否则删去该盘给更小反例。最大盘只动一次，因其首步若去允许柱可删除它后续动作，若去 $B$ 可删去首步并在余下动作中交换 $A,B$，小盘在接点避开两柱。相邻两次新盘动作不能使用同一无序柱对，否则是同盘往返，删去后不影响期间更小的旧盘动作。

记 $P$ 为截至 $H$ 的路径长度，$a_0$ 为此刻位于 $A$ 的旧盘数。第 $k_0+1$ 枚首动以前已有最小 $k_0$ 枚的一次疏散，刚首动后所有已启动盘都离开了 $A$。故
$$
P\ge 1+V_5(k_0)+a_0
 \ge 64k_0-3904+32(83-k_0)_++a_0.
$$
第二个不等式使用最小性与前段下界，$t_+=\max(t,0)$。任取 $k=\min(k_0,83)$ 枚旧盘，只计所取盘在 $H$ 后的动作数 $Q$ 和回源费 $a$，即所取盘中在 $H$ 时位于 $A$ 的枚数。记新盘总步数为 $L$。因此只需
$$
Q+a+L\ge G(k,r):=63+64r-32(83-k),
 \qquad 83-r\le k\le83. \tag{1}
$$

若 $T>H$，新盘前段必用 $A,y$，故 $B,z$ 中有一根未用柱 $w$，另一根记为 $v$。$T=H$ 时任选 $w$。记最终去 $y,z$ 的新盘为两批 $S,E$，枚数 $s,e$，步数 $L_S,L_E$。$S$ 在 $A,y,v$ 完成整塔转移，$E$ 的前段在 $T$ 时避开 $y,w$，在其投影中交换前段的 $y,w$ 后与后段拼接，也成了三柱整塔转移。三柱上 $j\ge1$ 枚转移至少 $f(j)=2^j-1$ 步，其中最小者至少走 $2^{j-1}$ 次，取最大盘首动前和末动后的两段归纳即得。令 $f(0)=0$，则
$$
s,e\le6,\qquad r=s+e\le12,\qquad
L_S\ge f(s),\quad L_E\ge f(e).
$$
新盘前段至多启动七枚，启动第八枚前需转移七盘塔，其最小者已走 64 步。前段的动作数记为 $u$，$u\ge f(s)$。若 $u\ge2$，每对相邻新盘动作都恰好用齐三根活动柱 $A,y,v$。

#### 2. 从第二批的真实动作补盘

本节假定 $e\ge3$，且 $E$ 中最大盘为全体最大盘，它与 $E$ 次大盘均在 $T$ 后才启动。记全体最大盘唯一一步为 $R:A\to z$。当步另 $e-1$ 枚 $E$ 盘全部在 $B$。于是拼接后的 $E$ 投影分成三段，上面 $e-1$ 枚从 $A$ 到 $B$，$R$ 本身，再从 $B$ 到 $z$。除可能被换名的第一段开头外，下述所复制动作全部在 $T$ 以后，柱名都是真实柱名。

在 $w$ 上补 $d$ 枚大于全部旧盘的虚拟盘，从 $H$ 起静止，直至选定的真实动作发生时按原时刻复制。复制的动作自身必须从 $w$ 整塔出发。它们与所取旧盘可同时执行，因为真实新盘动作时所有旧盘都避开两端。若 $w=B$ 则观察至终点，若 $w=z$ 则观察至 $R$。届时虚拟盘与全部旧盘都避开 $w,A$。令 $c$ 为实际复制步数，以下得到
$$
L_E-c\ge f(e)-f(d)+\xi. \tag{2}
$$

**$w=B$。** 取 $d=\min(4,e-1)$，只复制 $R$ 后转移中较大的 $d$ 枚，取 $\xi=0$。若 $e=6$ 略去最小一枚，它至少付了 $16=f(5)-f(4)$ 步。其余情形复制整段。

**$w=z$。** 在 $R$ 以前的 $e-1$ 盘转移中，可以取以下某一组参数，
$$
1\le d\le e-2,\qquad \xi=2^{e-1}-2^{d+1}. \tag{3}
$$
为证此式，先看一段 $m\ge2$ 盘从 $A$ 至 $B$ 的三柱整塔转移。最初 $m=e-1$，其最大盘首次移动在 $T$ 后。若有最大盘的 $A\to B$ 动作，此时较小 $m-1$ 枚齐聚在 $z$，只复制该步以后至这段末尾它们去 $B$ 的投影。该步以前至少 $f(m-1)$ 步，再加当步即 $f(m)-f(m-1)$。所得 $d=m-1$。

若没有这样的直达，最大盘首步只能从 $A$ 到 $z$，之后第一次去 $B$ 必为 $z\to B$。这两步时小盘塔分别在 $B,A$。第一步以前和两步之间合计至少两次 $m-1$ 盘整塔转移，连同两步至少花
$$
2f(m-1)+2=f(m)-f(m-1)+2^{m-1}.
$$
第二步以后只投影较小的 $m-1$ 枚，它们从 $A$ 转到 $B$。若 $m>2$，递归处理这个后缀，每递归一次额外获得 $2^{m-1}$ 步。若 $m=2$，直接复制最大盘的 $z\to B$ 一步并保留至 $R$，未复制费用仍至少 $f(2)-f(1)$。因此停在 $m=d+1$ 时累计额外费用为 $\sum_{j=d+2}^{e-1}2^{j-1}=2^{e-1}-2^{d+1}$。加回 $R$ 和此后的转移，得 (2)、(3)。虚拟盘在选定区间之后可以不动，未选中的真实新盘不在所构造的投影里。

特别地，$e=6$ 时也可采用较短的两分法。首层有直达则 $(d,\xi)=(4,0)$。若无直达，只复制上述 $z\to B$ 一步。该段总长度至少 $f(5)+16$，故可取 $(1,16)$。第 5 节使用这两项。若同时在 $B,z$ 计费，分别选取 $R$ 之后和之前的动作，两份未复制费用按各自原区间计算，$R$ 本身只计一次。以下加总只用两份互不相交的复制步数，无须让两座虚拟塔互相避让。

#### 3. 两侧的整塔与静止盘

##### 3.1 基本费用

程序中的整数下界为
$$
\begin{aligned}
 V(t)&=\max(t,2t-3,4t-21,8t-97,16t-369,32t-1249),\\
 W(t)&=\max(t,2t-2,4t-12,8t-48,16t-160,32t-480,64t-1344).
\end{aligned}
$$
前者是已用各段的五柱疏散界，后者由四柱整塔公式和 $d_4(t+1)=2V_4(t)+1$ 得到。$W(t)$ 最后一条线从 $t=27,V_4(27)=384$ 起与斜率 32 的线衔接。定义
$$
\begin{aligned}
D_0(0)&=E_0(0)=0,\\
D_0(t)&=2V(t-1)+1,\quad E_0(t)=V(t-1)+1\quad(t\ge1),\\
K(t)&=\max(E_0(t),2t-2,t).
\end{aligned}
$$
$D_0$ 是五柱整塔费用下界。$E_0$ 是一堆中所选 $t$ 枚都动过一次的费用下界，因为其中最大者首动以前，其余已避开该动作两端。

另需一个**上界** $D(t)$，从五柱上一座 $t$ 盘整塔出发，按预定盘位将其分配到至多两根柱上。定义 $D_3(t)=f(t)$ 及
$$
 D_b(0)=0,\qquad D_b(t)=\min_{0\le j<t}\{2D_b(j)+D_{b-1}(t-j)\}
 \quad(b=4,5;\ t\ge1),\qquad D=D_5 .
$$
三柱时，最大者终态不换柱则只摆放较小盘。若需换柱，先把较小盘整塔移到第三柱，移动最大盘，再递归摆好较小盘。四、五柱时有异于起柱和两根目标柱的暂存柱，把上方 $j$ 枚整塔搬去，下方盘少用一柱摆好，最后再把顶上 $j$ 枚分配好。这个递推不假定任意盘数的五柱最优性。

##### 3.2 两个时间方向

在 $H$ 后某个不晚于 $T$ 的新盘动作刚完成时，将所取旧盘分到 $x,w$ 以及当次空闲的活动柱 $\pi$ 上，记为 $X,Y,F$。$Y$ 包括可能补在 $w$ 的虚拟盘。以该观察为界，倒放至 $H$ 称负向，正放至终点称正向。负向的费用包含回源费 $a$，每枚 $H$ 时位于 $A$ 的盘各加一。正向含复制费 $c$。记合计盘数和费用为
$$
 N=k+d,\qquad Z=Q+a+c.
$$
这里 $N$ 是本节的局部总数。不补盘时 $d=c=0$。

$X$ 堆向负向做疏散。因为 $H$ 时 $x$ 上只有 $D_*$，其后到过 $x$ 的盘都小于 $D_*$，在 $H$ 时均避开 $x,u_0$。$Y$ 堆向正向做疏散。$w=B$ 时到终点即可，$w=z$ 时可取此后新盘首次使用 $z$ 的时刻，该时刻存在，因 $z$ 末用不早于 $T$ 且前段未用 $z$。若补盘，则按第 2 节选择末端。上述各堆的任一子集也能做同一疏散。正向疏散若在 $R$ 或某个动作处停止，旧盘的费用仍允许一直算到终点。

每堆与其疏散方向相反的方向称为另一方向。每堆中在另一方向确实移动的任意 $t$ 枚至少花 $K(t)$。其中 $2t-2$ 的依据是 $X$ 正向只动一次者只能去 $y,z$。$Y$ 负向只动一次且不付回源费者只能去 $\{B,y,z\}$ 中除 $w$ 外的两柱。每个固定起终柱对只许一枚直达，因先走的小盘会挡住大盘。虚拟盘负向不动。

##### 3.3 最小静止盘

在另一方向没有移动的盘称为静止盘。在各自堆中它们形成底部的一段。取两堆静止盘中最小的一枚 $z_*$，所在堆为 $U$，对面堆为 $U'$。令两堆大小依次为 $\alpha,\beta$，另一方向确实动过的枚数为 $p,q$。$U$ 中恰好顶上的 $p$ 枚小于 $z_*$，$U'$ 中小于它的有 $b\le q$ 枚。虚拟盘大于所有真实旧盘，参与这一比较。若 $z_*$ 为虚拟盘，$U=Y$，$U'=X$ 全部比它小。

沿 $U'$ 疏散方向，大于 $z_*$ 的 $\beta-b$ 枚盘不能用 $U$ 所在柱，因为 $z_*$ 在该方向静止。若 $U'=X$ 且这批盘非空，则 $z_*<D_*$，故 $w\ne u_0$，否则它会妨碍 $H$ 的动作。若 $U'=Y$，所复制动作和疏散末端要求腾空的两柱都不含 $x$。因此这一疏散至少花
$$
 \max\{V(\beta),W(\beta-b)+V(b)\}.
$$
$\beta=b$ 时只需第一项。

沿 $U$ 疏散方向，还能将 $U'$ 中小于 $z_*$ 的任意 $\ell\le b$ 枚与 $U$ 合塔。先从 $U$ 柱上 $\alpha+\ell$ 枚整塔出发，至多付 $D(p+\ell)$ 把顶上的 $p+\ell$ 枚按观察时的真实状态摆回两柱。其后按原路径投影。若 $U=X$，所加盘都小于 $z_*<D_*$，在 $H$ 同样避开 $x,u_0$。若 $U=Y$，额外的真实盘在复制动作时均避开两端，在疏散末端也避开指定两柱。故这一方向中 $U$ 和所加盘的费用至少为 $V(\alpha+\ell)-D(p+\ell)$。

#### 4. 活动柱的两向费用

在至少有三步的前段内取观察，令 $i=|F|$。若某个方向有相邻观察，该观察使用 $\pi$，故沿此方向 $F$ 已做一次疏散。若在某方向没有相邻观察，但该柱在该方向有新盘使用，仍可在相应动作截出疏散。正向若此后不再使用 $\pi$，则 $\pi$ 只能是 $A,B$ 之一，终点也给疏散。

取 $X,Y$ 中的一堆 $J$，沿其另一方向从观察出发。若 $F$ 在这个方向能做疏散，则 $F$ 与 $J$ 中任取确实移动的 $t$ 枚，合计至少花 $V(i)+K(t)$。若还有相邻观察，并且届时不在 $J$ 柱的这些盘在其后均须移动，称本方向可用下列加强式。程序中对应函数为 $T_i,C(i,t)$，
$$
\begin{aligned}
T_i&=\min_{0\le j\le i}
 \left(\max\{V(i),D_0(i-j)+V(j)\}+j\right),\\
C(i,t)&=\min\{T_i+E_0(t)+t,\ V(i)+i+K(t)\}. \tag{4}
\end{aligned}
$$

条件在以下两个位置成立。若负向还有两个前序观察，则在前一个观察时，不在 $J$ 柱的盘只能在 $x$ 或当时避开的活动柱。前者到 $H$ 时须离开，后者在再前一次观察就要让开。正向只需还有一个后继观察。届时不在 $J=x$ 柱的旧盘处于外柱，因该观察不晚于 $T$，该柱或者还会被使用，或者最终清空。这里正向实际计至终点，即使 $Y$ 的疏散只截至 $R$，其他盘的正向费用仍计至终点。

为证明 (4)，设相邻观察时 $F$ 中恰有 $j$ 枚不在 $J$ 柱。其余 $i-j$ 枚整塔转移，另 $j$ 枚已做疏散且还要再动。全体 $F$ 在相邻观察以前也做过疏散，故全程费用至少 $T_i$。若所取 $t$ 枚在相邻观察时都动过，则其中最大者首动以前及当步至少花 $E_0(t)$。该步刚结束时这 $t$ 枚全在外，已回原柱者另花一步，尚在外者仍须动，合计再加 $t$。$t=0$ 时直接取零。若仍有一枚没动，则已到 $J$ 柱的 $F$ 盘都压在它上方，以后必须离开。于是 $F$ 至少花 $V(i)+i$，所取的盘至少花 $K(t)$。

设 $U$ 的疏散方向采用的联合费用函数为 $C_1(t)$，相反方向用 $C_2(t)$。两者可分别取 $C(i,t)$ 或基本式 $V(i)+K(t)$。若只计两堆 $X,Y$ 而暂不计 $F$，可取 $C_1=C_2=K$。在各方向所能计入的旧盘费、回源费和复制费之和分别记为 $A_1,A_2$。由第 3 节，$0\le p<\alpha,\ 0\le b\le q\le\beta$，且
$$
\begin{aligned}
A_1 &\ge V(\alpha)+C_1(q),\\
A_1 &\ge V(\alpha+\ell)-D(p+\ell)+C_1(q-\ell)
        &&(0\le\ell\le b),\\
A_2 &\ge\max\{V(\beta),W(\beta-b)+V(b)\}+C_2(p). \tag{5}
\end{aligned}
$$
合塔中的 $\ell$ 枚都属于 $q$ 枚活动盘，故剩下 $q-\ell$ 枚与 $F$ 的联合费用没有重计。若两堆都无静止盘，可用
$$
 V(\alpha)+V(\beta)+C_1(\beta)+C_2(\alpha)
$$
作为总下界。此时任意指定一堆作为 $U$ 即可。只要至少补一枚盘，虚拟盘在负向静止，必有最小静止盘。

#### 5. 小分支的统一核算

写 $M=k+d$，同时在两根柱补盘时取 $M=k+d_B+d_z$。以下函数均为含补盘动作的下界。转为 $Q+a+L$ 时，按 (2) 加回未复制部分以及第一批的费用。

- $P(x,w)$ 由 $X,Y$ 堆高 $x,w$ 在式 (5) 中取 $C_1=C_2=K$，在两个方向、所有可选参数及无静止盘情形取最小总下界。此处不需保留静止堆高，故用 $q=b$ 放宽，每次取 $\ell$ 的最大收益。程序名为 `pair`。
- $J_1(M),J_2(M)$ 在 $\alpha+\beta+i=M$ 上取式 (5) 及无静止盘情形的最小总下界。$J_1$ 仅正向用加强式，负向用基本式，故 $C_1,C_2$ 的两种顺序都算。$J_2$ 两向都用加强式。两者均可将 $q$ 降为 $b$，第二行只取 $\ell=b$。对应 `checkpoint`。$K,C(i,\cdot)$ 均非减，故这些放宽成立。
- 在旧盘分三堆且堆高分别为 $x,w,i$ 时，定义
$$
\begin{aligned}
B_0(M)&=\min\{V(x)+E_0(w)+E_0(i)\},\\
B_1(M)&=\min\{P(x,w)+E_0(i)\},\\
B_2(M)&=\min\max\{P(x,w)+V(i),P(x,i)+V(w)\},\\
B_3(M)&=\min\{P(x,w)+2V(i)\},
\end{aligned}
$$
每一项对所有非负 $x+w+i=M$ 取最小。它们依次为 `low` 函数的 `no-new`、`no-y`、`two-pegs`、`basic` 四种取值。

**无新盘。** 最大盘已在 $H$ 或以前首动且只动一次，故它必在 $H$ 从 $A$ 到 $x$。旧盘只能在 $B,y,z$，$B$ 上的做一次疏散，另两柱每盘以后都要动，因为末态底盘尚未固定，或该柱最后为空。用 $B_0(k)$。

**$r>0,T=H$。** 在新盘第一步观察，$x$ 堆照旧，$B,z$ 中未用的那一根作 $Y$。若为 $z$，以后它必用到，因为所有新盘最终都去 $z$。此时 $y$ 堆从 $H$ 到观察之间若曾空出，则倒放时每盘都动。否则 $H$ 时其底盘仍在，且之后必动，故其上每盘也必动。于是可用 $B_1(k)+f(r)$。

**$T>H$ 且只用两柱。** 只可能是 $A,y$ 的一步，故 $s=1,e=r-1$。在 $T$ 时三堆在 $x,B,z$。$B,z$ 分别可作为 $Y$，第三堆还可计普通正向疏散。两种总下界取最大值正是 $B_2$ 中的比较，绝不把两个含同一 $X$ 的估计相加。$r\le5$ 用 $B_2(k)+2^{r-1}$。$r=6$ 在 $B$ 补四枚。$r=7$ 在 $B$ 补四枚，在 $z$ 再取 $(d,\xi)=(4,0)$ 或 $(1,16)$。只有最小新盘在 $T$ 前或当步动过，故第 2 节适用。

**已用三柱。** 在 $T$ 取观察，空闲活动柱此前用过，正反均可做疏散，故可用 $B_3(k)$。若 $s\ge2$，前段至少三步，第 2 步的正向可用加强式，负向可截至第 1 步，故可用 $J_1$。若至少四步，第 3 步可两向加强，故可用 $J_2$。$r=8$ 时最大盘一定在 $T$ 后才启动，故属于 $E$。若 $E$ 次大盘已启动，共至少启动七枚，前段至少 64 步，还要加 $R$ 及 $e-1$ 盘转移。否则 $s=2,e=6$ 可按第 2 节补盘，$s=6,e=2$ 只用两向加强即可。

以下为 `test_small` 在所有 $83-r\le k\le83$ 核对 (1) 的结果。最后一列是列出的下界减 $G(k,r)$ 后的最小值。

| 条件 | $Q+a+L$ 的下界 | 最小余量 |
|---|---|---:|
| $r=0$ | $B_0(k)$ | 296 |
| $1\le r\le6,\ T=H$ | $B_1(k)+f(r)$ | 4 |
| 只用两柱，$1\le r\le5$ | $B_2(k)+2^{r-1}$ | 38 |
| 只用两柱，$r=6$ | $B_2(k+4)+32-15$ | 11 |
| 只用两柱，$r=7$ | $B_2(k+4+d)+64-15-f(d)+\xi$ | 0 |
| 三柱，$r\le6$ | $B_3(k)$ | 33 |
| 三柱，$r=7,s=1$ | $B_3(k)+64$ | 33 |
| 三柱，$r=7,s\ge2$ | $J_1(k)+22$ | 6 |
| $r=8$，已启动七枚 | $J_2(k)+64+2$ | 4 |
| $r=8,s=6$ | $J_2(k)+66$ | 4 |
| $r=8,s=2$ 且 $E$ 次大盘未启动 | $J_1(k+d)+66-f(d)+\xi$ | 12 |

例如 $r=7,k=83$ 仅用两柱时，$B_2(91)=477$，给 $477+64-15-15=511$。若只在 $z$ 补一枚，$B_2(88)=450$，给 $450+64-15-1+16=514$。这里把两种分堆估计取最大值对紧的一行有用。

#### 6. 剩下的 58 组高度递推

剩下 $8\le r\le12,\ 3\le s,e\le6$，且 $E$ 次大盘到 $T$ 还未启动。$r\ge9$ 时若已启动，则至少启动 $r-1\ge8$ 枚，已经矛盾。由第 2 节，可在 $w$ 补 $d\ge1$ 枚。令 $M=k+d$。若 (1) 不成立，则
$$
 Z=Q+a+c\le G(k,s+e)-f(s)-f(e)+f(d)-\xi-1.
$$
给定 $(s,M)$，右端在所有允许的 $k,e,d,\xi$ 上取最大值为 $B$。这里用 $w=B$ 的参数或式 (3) 的所有参数。按时间依次取前段第 3 至第 $2^s-2$ 步，至少有
$$
m_s=2^s-4
$$
个连续观察。第一个观察之前还有两步，末次观察后还有一步，故每处两向均可用式 (4)。

##### 6.1 各观察的前段费用区间

记负向费用为 $P_-$，则 $P_-$ 为从 $H$ 后到当前观察的累计旧盘费用加 $a$。因虚拟盘都在 $T$ 以后才动，正向费用为 $Z-P_-$。在式 (5) 中枚举 $\alpha+\beta+i=M$，$\alpha\ge1$，$0\le p<\alpha,0\le q\le\beta$。每个 $b=0,\ldots,q$ 取所有 $\ell\le b$，算得 $A_1,A_2$ 的下界 $L_1,L_2$。只保留 $L_1+L_2\le B$ 的 $b$。若无则删去该参数。否则当 $U=X$，得到
$$
 \lambda:=\min_b L_1\ \le P_-\le\
 \rho:= B-\min_b L_2 .
$$
若 $U=Y$ 两项对调。各端的最小值可来自不同的 $b$，这是放宽。程序 `candidates` 先排除 $V(\alpha)+V(\beta)+2T_i>B$，因式 (4) 中取 $j=i$ 得 $T_i\le V(i)+i$，故 $C(i,t)\ge T_i$。又 $C(i,q)$ 随 $q$ 非减，所以第一、三式的普通五柱下界之和超过预算后可以中止 $q$ 循环。

状态写为 $(i,p_x,p_w,h_x,h_w,\lambda,\rho)$。$p_x,p_w$ 是 $X,Y$ 两堆各自在另一方向确实移动的盘数，$h_x,h_w$ 是静止盘数。$U=X$ 时四项分别是 $p,q,\alpha-p,\beta-q$，$U=Y$ 时对调。

##### 6.2 两个相邻观察之间

前后两个 $F$ 堆分别有 $i,j$ 枚，它们位于不同活动柱上。设交集为 $h$ 枚。前堆必须腾空，后堆倒放也必须腾空，投影到任意子集都各自构成疏散。交集正放是一次整塔转移。分别按交集和两个差集、前堆和后差集、后堆和前差集划分，三种计数各自互不重复。另计离开前柱及到达后柱各一动，只有直接一步由前柱到后柱的盘可能重计，至多一枚。故相邻观察之间的费用至少
$$
 \tau(i,j)=\max\left(i+j-1,\quad
 \min_{0\le h\le\min(i,j)}
 \max\begin{cases}
 D_0(h)+V(i-h)+V(j-h),\\
 V(i)+V(j-h),\\
 V(j)+V(i-h).
 \end{cases}\right). \tag{6}
$$

$h_x$ 不减，它数的是已经在 $x$ 上永久停好的盘。$h_w$ 不增，它数的是从 $H$ 起一直停在 $w$ 的盘。后一个观察的量加撇号。

- 若 $h'_x>h_x$，则两观察间至少花 $E_0(p_x)+E_0(p'_x+1)$ 步。取第一枚新永久盘落在 $x$ 前一瞬，旧的 $p_x$ 枚活动盘必须都已经离开，否则会被压住。此时该堆只有原来的 $h_x$ 枚静止盘。由后一观察倒放到此时，至少有顶上 $p'_x+1$ 枚要离开。前后两段不交。
- 若 $h'_w<h_w$，按逆序应用上述论证，至少花 $E_0(p_w+1)+E_0(p'_w)$ 步。

##### 6.3 递推与核查

首层每行取累计费用下界 $\lambda$。若前层下界为 $c_0$，向下一层转移时取以下所有允许值的最小值，再与下一行的 $\lambda'$ 取最大值。超过 $\rho'$ 就删去该行。

1. 两个静止盘数相同的前层，取 $c_0+\tau(i,j)$。
2. 所有前层，取 $c_0+\max(\tau(i,j),E_0(p_x)+E_0(p'_x+1))$。
3. 所有前层，取 $c_0+\max(\tau(i,j),E_0(p_w+1)+E_0(p'_w))$。

第二、三项没有检查高度是否实际改变，这只扩大了允许集合。真实相邻观察至少适用三项中的一项，故归纳可知真路径每一层均保留且递推值不超过当前 $P_-$。某行若已经不能作连续 $j$ 个观察的末行，也不能作更长序列的末行，因为取最后 $j$ 个观察并保留真实累计费用仍会给出这样的序列。故程序可以永久删除已排除的行。`update` 合并第一项的 $(h_x,h_w,i)$ 以及后两项的 $(i,p_x),(i,p_w)$，分别只保留最小前段费用。

在仓库根目录运行

~~~sh
python -B research/next64/check_zero.py
~~~

输出中每一行依次是 $s,M,B$、首层行数、首次空层序号和所需观察数。58 个 $(s,M)$ 按 $M$ 递增得到下表。

| $s$ | $M$ 范围 | 各组的首次空层 | $m_s$ |
|---:|---:|---|---:|
| 3 | 75–87 | 1,1,1,1,1,1,1,1,1,3,2,3,3 | 4 |
| 4 | 74–87 | 1,1,1,1,1,1,1,2,4,7,10,8,8,10 | 12 |
| 5 | 73–87 | 1,1,1,1,1,1,3,5,8,12,17,23,19,17,19 | 28 |
| 6 | 72–87 | 1,1,1,1,1,2,4,7,11,17,24,32,43,33,29,32 | 60 |

例如 $s=6,M=84$ 的预算为 677，首层 583048 行，在第 43 层清空。每一组都在必需层数以内清空，故没有预算内的真实路径。结合第 5 节，全部零覆盖分支满足 (1)。$\square$

### A65. 斜率 64 下两次覆盖的首批长度证书

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/two.md)。[17 行权重](research/next64/two_weights.txt)及[核验程序](research/next64/check_two.py)覆盖疏散 $n\le91$，若 $r\le11$ 则不限制 $n$。

#### 1. 目标

按[首个新点](research/next64/五柱85盘.md)的切分，$P$ 为从起柱 $A$ 出发至第一根允许柱 $x$ 底盘永久固定的时刻 $H$ 为止的总费，旧盘、新盘各有 $k,r$ 枚，在 $H$ 后各花 $Q,L$ 步。由 $n=k+1+r$ 和最小性
$$
P\ge\max(32k-1248,64k-3904).
$$
取任意 $K=\min(k,83)$ 枚旧盘，各盘实际总步数至多 63。令 $q_i$ 为旧盘 $i$ 在 $H$ 后的步数，
$$
\Omega=\sum_{i\text{ 在所取盘中}}(16-q_i)_+,\qquad
\Delta=L-64r+1344.
$$
有 $Q\ge16K-\Omega$，所以只须
$$
\Omega+16K-1249\le\Delta .
\tag{1}
$$

#### 2. 四块的长度入选条件

按新盘较早末用的允许柱 $y$ 确定时刻 $T$，另一根为 $z$。截至 $T$ 的三个非尾块长 $u,v,w$，未用柱为 $a,p,c$。尾块不用 $y$。$S,E$ 分别为终落 $y,z$ 的新盘，大小为 $s,e$。写 $f(i)=2^i-1$。由[三柱块计数](research/next64/blocks.md)取 $j=6$，前三块启动数至多 13，$s\le11$。若尾块还有 $h>0$ 枚首次启动，令 $j'=e-h$，则 $e\le7$，且
$$
1\le h\le6,\qquad j'>0\ \Longrightarrow\
\min(j',2)+f(h)2^{j'-1}\le63 .
\tag{2}
$$
因此 $r\le17$。否则 $r=18,s=11,e=7$ 且 $h\ge5$，与 (2) 矛盾。

**至少十一枚在前三块启动时，$v,w$ 至少一个达到七步。** 反设两块均至多六步，启动数各至多三。前两块共启动 $m$ 枚，必有 $m\ge8$，所以 $p\ne A$。若第二块启动三枚，单看这三枚至少有四个柱对段，另有一枚活动小盘也须在段间走至少三步，超过六步。故第一块启动者在第二块均冻结于 $p$，至多六枚。因此无论第二块启动三枚或至多两枚，均有 $m\le9$。第三块至少启动两枚，故 $c\ne A$。删除第二块冻结盘，在首块交换 $a,p$，由两块拼接，停在 $c$ 的盘已整塔转移到 $c$，至多六枚。若第三块启动三枚，仍须让此前全部启动者冻结，矛盾。若启动两枚，$m\ge9$，至少三枚活动小盘在它们的首步之间整塔换柱，至少需 $2+7=9$ 步，矛盾。

由[四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)和在四个块前各转移一次虚拟六盘塔，先取
$$
L\ge L_0=\max(V_4(r),V_4(r+6)-68).
$$
若 $r\le10$，只取此式及各块至少一步。若 $r\ge11,h=0$，取此式及刚证的七步条件。若 $r\ge11,h>0$，按 (2) 和 $r-h\le13$ 枚举，并加以下限制。

1. 尾长至少 $F=f(h)2^{j'}$。$E$ 的费用至少 $\Phi_4(j')+F$，由[尾块计数](research/audit84/new.md)第 1.1 节。
2. $S$ 的费用下界 $C$ 先取 $\Phi_4(s)$。若 $s\ge8$，由[三块转移](research/next64/blocks.md)第 3.4 节，中块冻结在 $p$ 的 $S$ 盘有 $s-6\le t\le5$ 枚。枚举 $t$，加上
$$
u,w\ge f(t),\quad v\ge f(s-t)-2f(7-t),\qquad C\gets\max(C,2f(t)+f(s-t)).
$$
中块界由[换柱后的两端替代](research/audit84/new.md)第 1.2 节，首块、倒放的第三块各至多启动七枚。
3. 截至 $T$ 也已启动 $j'$ 枚 $E$ 盘和全部 $S$ 盘，故
$$
D=\max(C+j',V_4(r-h-1)+1),\qquad
u+v+w\ge D,\qquad
L\ge\max(L_0,C+\Phi_4(j')+F,D+F).
$$
程序枚举前三块之一长度至少 $\lceil D/3\rceil$ 的三个可能位置，若 $r-h\ge11$ 则另枚举第二或第三块至少七步的位置。在同一块有多个下界时取最大值。

#### 3. 旧盘核验

保留所取盘中 $q_i\le15$ 者。沿用[两次覆盖的十五步轨迹](research/next32/two-66.md)第 3–4 节的全部计费列及[其复审](research/audit84/paths.md)。每行的四位数字给出所需逐块下界。1、5、7 按位读，特别记号 9999 表示四块各至少 13 步。首块和尾块在下界为 1 时不观察，否则从第三步开始。两个中块从第一步开始，下界为 1 时也取该步。此后每隔两步观察，直到分别取完第五步或第三步（下界为 7 或 5）。特别记号的四块均在第 5、7、9 步观察。所有行都不作最小塔高分裂。

各非负整数权重以 $10^7$ 为公分母。按观察逐步枚举可行的柱类型与累计步数，验证每条单盘路径的收费至少 $16-q_i$。若盘数列的权重分子为 $a$、其余各列权重分子与上限的内积为 $c$，则 $\Omega\le(c+aK)/10^7$。对每组新盘条件在满足长度的行中取最小上界，记 $B$ 为 $\Delta$ 的已证下界。检验
$$
10^7(1250+B) - [c+(a+16\cdot10^7)K]>0 .
$$
由整数性得 (1)。各行右侧收费随 $K$ 不减，故只需代入各自上限。使用 17 行整数证书，执行 **python -B research/next64/check_two.py**，得到下表。

| $r$ | $K$ 上限 | 条件数（含重复） | 最小严格余量分子 |
|---:|---:|---:|---:|
| 0–10 | 83 | 11 | 114991700 |
| 11 | 83 | 119 | 17044103 |
| 12 | 80 | 176 | 17044403 |
| 13 | 77 | 224 | 17044703 |
| 14 | 76 | 261 | 91436366 |
| 15 | 76 | 204 | 101436366 |
| 16 | 75 | 96 | 11697172 |
| 17 | 73 | 30 | 19809928 |

由于 $n\le91$ 时 $K\le90-r$，表中范围覆盖全部情形。$n=92$ 时尚未覆盖的是 $r=13,14,17$ 三种。其他覆盖数另需处理。$\square$

### A66. 四柱疏散的后段并盘法

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/splice.md)。切点以后一直避开 $x$ 的旧盘，可以接入新盘的四柱疏散。

#### 1. 后段并盘

沿用[五柱切分](research/next64/五柱85盘.md)。在 $H$ 之后，大于全部旧盘的 $r$ 枚新盘在 $A,B,y,z$ 四根外柱上从 $A$ 疏散到 $y,z$，步数为 $L$。把新盘较早末用的允许柱记为 $y$。取第 $i$ 次完成四柱覆盖的动作，$1\le i\le b$，记其刚结束的时刻为 $t_i$。每次完成覆盖的动作也作为下一块的首步。

设选取的 $d$ 枚旧盘从 $t_i$ 起到终点始终不在 $x$，它们在这段时间的合计步数为 $R_i$。记 $\Phi_p$ 为 Frame–Stewart 整塔算法步数，$V_p$ 为疏散最少步数。则
$$
 L+R_i\ge V_4(r+d)-(i+1)\Phi_4(d).
 \tag{1}
$$

**证明。** 在 $A$ 的新盘之上加一座所选的 $d$ 盘塔。对第 1 至第 $i$ 块，在每块起始前把这座塔转移到该块新盘没有使用的柱上，再播放这块的新盘动作。这里第 $i$ 块也在该次完成动作之前截断。已用至多 $i\Phi_4(d)$ 步额外费用。

完成动作的两端在真实路径上都没有任何旧盘，因为它们比所动的新盘小。此刻所选盘也不在 $x$，故只占两根空闲外柱。在播放这个完成动作**以前**将补入的塔分到这两根柱上，摆成真实位置。该分配至多花 $\Phi_4(d)$ 步。事实上三柱时摆成任意合法状态至多花 $2^d-1$ 步，可按最大盘是否换柱归纳。四柱时任选异于塔起柱和两根目标柱的暂存柱。把最小 $a$ 枚暂存，余下 $d-a$ 枚用三柱分配，最后在四柱上递归分配暂存盘，费用至多
$$
 2\Phi_4(a)+2^{d-a}-1 .
$$
对 $0\le a<d$ 取最小即为所需上界，零盘时无须操作。

再执行完成动作，之后照做所有新盘及这 $d$ 枚旧盘的真实动作。删去其余盘不会破坏合法性。盘数变为 $r+d$，初态仍是整塔，终点避开 $A,B$，全程只用四柱，故 (1) 成立。$\square$

若取第 $i+1$ 块中任意一个新盘动作，完全相同的构造可在该动作之前接入，费用上界改为 $(i+2)\Phi_4(d)$。若所选盘在该块首步即已避开 $x$ 且以后也不用它，则用 (1) 更省一次转移。

#### 2. 与旧盘前段配合

在 $H$ 之后任取 $K$ 枚旧盘，费用为 $Q$。在 $t_i$ 时，考虑从此刻直到终点静止在 $x$ 上的这批盘，计 $h$ 枚，若非空令 $f$ 为其中最小盘，否则令 $f$ 为 $H$ 时刚固定的底盘。全部所选盘分成以下四组。

- 已经静止的 $h$ 枚。
- 还在 $x$ 且以后会动的 $p$ 枚。它们都比 $f$ 小，否则 $f$ 一直在上方阻挡。
- 在外柱且小于 $f$ 的 $w$ 枚。
- 在外柱且大于 $f$ 的 $g$ 枚。这些盘以后不能进入 $x$。

故 $K=h+p+w+g$。记最后一组从 $H$ 到 $t_i$ 的费用为 $P_g$，前面三组在 $t_i$ 后的费用为 $F$。从 $x$ 的 $K-g$ 盘整塔出发，将最上方 $p+w$ 枚按观察位置摆到 $x$ 和两根空闲外柱上，代价至多记为 $U(p+w)$。无条件可用 $U(m)=2^m-1$，只用这三柱。若只取一根外柱参与合塔，可用 $U(m)=\Phi_5(m)$，证明是把第 1 节两目标分配递推再升一柱。然后沿真实路径倒放至 $H$。这些盘都比永久底盘小，在 $H$ 时避开 $x$ 以及该步的来源柱，因此原前段这三组的费用至少为 $V_5(K-g)-U(p+w)$。

取 $d=g$，由 (1) 得
$$
 Q+L\ge V_5(K-g)-U(p+w)+P_g+F+V_4(r+g)-(i+1)\Phi_4(g).
 \tag{2}
$$
若只选 $d<g$ 枚并盘，末项中的两个 $g$ 都改为 $d$，并把另外 $g-d$ 枚的后段费用加到右侧。这里只能选确实在整个后段都避开 $x$ 的盘。若只用一根外柱参与合塔，另一根外柱上较小的盘应从合塔盘数中删去，另按真实费用计入，不能把它们算作大盘。

#### 3. 跨斜率的充分条件

设 $s$ 为正整数，已知全局下界
$$
 V_5(m)\ge s m-C,\qquad V_4(m)\ge 2s m-D .
$$
将 (2) 代入可得
$$
 sK-Q-C\le L-2sr+D
 \quad\text{只要}\quad
 U(p+w)+(i+1)\Phi_4(g)\le s g+P_g+F .
 \tag{3}
$$
对于当前目标取 $(s,C,D)=(32,1249,1344)$。例如当 $p=w=0$ 且 $i\le 5$ 时，若 $g\le10$，则 $(i+1)\Phi_4(g)\le32g$，直接足够。该数值可用 $\Phi_4(1),\ldots,\Phi_4(10)=1,3,5,9,13,17,25,33,41,49$ 核对。若 $g=0$ 且 $p=w=0$，直接用 $x$ 上全塔倒放即可。

这并没有证明每条路径都有一个使 (3) 成立的切点。特别是末次落到 $x$ 的时间较晚时，整塔转移次数 $i+1$ 可能过大。

### A67. 从五柱角点按指定分配到三根柱

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-split.md)。若目标集含起柱，至 46 盘有整塔构造费用上界，若不保证含起柱，至 30 盘有此上界。用[整数复核](research/next64/check_height_split.py)检验。

#### 1. 四柱基础计算

从四柱整塔到任意给定配置的最大距离，对 $1\le n\le10$ 依次为
$$
1,\ 3,\ 5,\ 9,\ 13,\ 17,\ 25,\ 33,\ 41,\ 49 .
$$
这列数恰为 $\Phi_4(n)$。[整数程序](research/next64/check_height_split.py) 使用广度优先搜索逐项核验。每枚盘以两位二进制数表示所在柱位，按从小盘到大盘依次从低位存储。每一向量恰对应一种合法堆叠。由柱对称性只需从编码为零的整塔出发。

从小到大扫描盘时保留尚未见过的柱集合。遇到的盘只有在所在柱仍未见过时才是柱顶，此时从集合中删去其所在柱，剩余各柱恰为一切合法目标。因此搜索生成所有合法边。首次发现某点时赋予前驱距离加一，按层扫描得到真实距离。未访问标志 255 大于待验各项，若存在未访问点也会使最大值检查失败。最大一档共 $4^{10}=1\,048\,576$ 个顶点。

#### 2. 递推

三柱从一柱整塔到任意配置有 $2^n-1$ 步的上界。若最大盘的目标为原柱，留下它即可。否则先将上方 $n-1$ 枚整塔移到第三柱，最大盘移到目标柱，再递归分配上方的盘。由归纳总费用至多 $2(2^{n-1}-1)+1$。

以下每个函数的零项为零，每次拆分取 $0\le j<n$。设
$$
\begin{aligned}
C_4(n)&=\min_{j\le10}\{2\Phi_4(j)+2^{n-j}-1\},\\
A_5(n)&=\min_{n-j\le10}\{\Phi_5(j)+\Phi_4(n-j)+A_5(j)\},\\
C_5(n)&=\min_j\{\Phi_5(j)+C_4(n-j)+A_5(j)\}.
\end{aligned}
$$

1. 对四柱且目标含起柱，选三根目标以外的一根暂存柱。暂存最小 $j$ 枚，底下 $n-j$ 枚在余下三柱分配，最后暂存盘按目标分配。$j\le10$ 保证最后一次可用第 1 节，得 $C_4$。
2. 对五柱任意三根目标，选异于起柱和全部目标的暂存柱。仍先暂存最小 $j$ 枚。这次要求底下 $n-j\le10$，故四柱分配可用第 1 节，最后对暂存盘递归使用同一命题，得 $A_5$。
3. 对五柱且目标含起柱，中间四柱的目标仍含起柱，因此可用 $C_4$。暂存柱本身不在目标内，最后必须取允许起柱在目标外的 $A_5$，得 $C_5$。

较小盘全部暂存在未使用柱上，不妨碍中段较大盘移动。中段结尾已分配的大盘也不妨碍暂存盘在上方移动。上述递推不依赖每柱收到的盘号是否连续。

在仓库根目录运行 `python -B research/next64/check_height_split.py`，由费用递推得

| 费用上界 | 与整塔构造费用相同的初始范围 | 递推首次给出较大值 |
|---|---:|---:|
| $C_4(n)$ | $0\le n\le16$ | $C_4(17)=225,\ \Phi_4(17)=193$ |
| $A_5(n)$ | $0\le n\le30$ | $A_5(31)=303,\ \Phi_5(31)=287$ |
| $C_5(n)$ | $0\le n\le46$ | $C_5(47)=751,\ \Phi_5(47)=735$ |

表中首次较大值仅表示本递推的保证减弱。实际所需费用仍可能更低。

#### 3. 在旧盘轨迹上的应用

沿用[至 84 盘稿](research/next32/五柱至84盘-合并证明.md)的 $H:u_0\to x$ 与固定底盘 $D$。一次新盘动作刚完成时，所选旧盘只可能位于 $x$ 和两根空闲外柱，称为观察。在某个观察时取 $x$ 上全部 $g$ 枚所选旧盘。从这个观察往后取任一区间，设其中有 $a$ 枚动过。若有未动者，以其中最小者为 $d_*$，若没有则令 $d_*=D$。区间内 $d_*$ 始终在 $x$ 上。

再取观察时在外柱、小于 $d_*$ 的任意 $l$ 枚旧盘。特别地，凡在所取区间内后来访问过 $x$ 的外盘，都可以选用。把这 $g+l$ 枚置于 $x$ 整塔，只有顶上 $a+l$ 枚须重新分配到三根柱，费用至多 $C_5(a+l)$。因为静止盘形成底段，动过的原 $x$ 盘与补入盘都小于 $d_*$。把它们按观察时真实分配摆好，再倒放至 $H$。这些盘均小于 $D$，故在 $H$ 避开 $x,u_0$。若 $P'$ 是它们从 $H$ 至本次观察的费用，就有
$$
P'\ge V_5(g+l)-C_5(a+l).
$$
此式不要求两根外柱中有一根为空。其余盘的费用可在不重复计数的条件下再相加。

### A68. 五柱整塔 86 盘

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱86盘.md)。[整数权重](research/next64/weights86.txt)及[核验器](research/next64/check86.py)随附。未经同行评审或形式化验证。

#### 1. 归约

欲证 $V_5(n)\ge 64n-3905$ 对 $n\le85$ 成立。前稿已做到 $n\le84$，若有最少盘数反例，则 $n=85$，每盘至多动 63 次。仍在首个允许柱 $x$ 的终态底盘永久落位处 $H$ 切开。旧盘 $k$ 枚，新盘 $r$ 枚，故 $k+r=84$。截至 $H$ 的费用至少是 $1+V_5(k)$，以后旧盘、新盘分别花费 $Q,L$。令 $\Delta=L-64r+1344$，只须证
$$
 32k-Q-1249\le\Delta.
 \tag{1}
$$
这是因为 $V_5(k)\ge32k-1249$，代入后即得所需总下界。按[第一次覆盖的定义](research/next64/one.md)记较早末用时刻为 $T_0$，此前含当步共有 $b$ 次覆盖，完成时刻依次为 $t_1,\ldots,t_b$。若 $b=0,1,2$，分别用[零覆盖](research/next64/zero.md)、[一次覆盖](research/next64/one.md)、[两次覆盖](research/next64/two.md)直接排除。前两稿把回源费也计入前段，这两种情形无需单独证明 (1)。

#### 2. 截断和短块

选任意 $\ell=\min(k,K)$ 枚旧盘。观察 $H$ 及 $t_1,\dots,t_s$，最后一次观察为终点（$s=b$）或 $t_{s+1}$（$s<b$）。记所选盘从 $H$ 后至最后观察花费 $Q'$。要估计
$$
 D=32\ell-Q'-1249 .
$$
若 $k>K$，向 (1) 返回时只需再加 $32(k-K)$，因其余费用非负。

每个覆盖完成动作同时是下一块首步。前三种虚拟盘数 $d=1,3,6$ 以及 $d=10$ 分别用 $\Phi_4(d)=1,5,17,49$。由[虚拟盘插入](research/next64/五柱85盘.md)及[短块节省](research/next32/high-all.md)，对完整观察有
$$
 \Delta \ge 64d-(b+2)\Phi_4(d) +32(27-d-r)_+ + \theta Z .
 \tag{2}
$$
这里 $d=1,10$ 只取 $\theta=0$，$d=3,6$ 分别取 $\theta=1/2,5/2$。令第 $i$ 个非尾块长度为 $l_i$。对 $1\le i\le b$ 取 $z_i=(3-l_i)_+$，末项取 $z_{b+1}=(C_{b+1}-1)_+$，令 $Z=\sum z_i$。$C_i$ 只数第 3 节保留的盘在区段两端均在外柱且只走一步者。短块插入的节省用[长度一、二的构造和末段处理](research/next32/middle-64.md)分别对奇偶块合计取大者。节省量不依赖疏散下界的斜率。正部来自同时使用四柱下界 $32m-480$ 和 $64m-1344$。

#### 3. 单盘费用的精确核验

每组取 $T=16$ 或 $32$。仅保留至最后观察时累计步数 $q<T$ 的所选盘。其余各付足 $T$ 步，故
$$
 D\le (32-T)K-1249+\sum_{\rm 保留盘}(T-q).
$$
以是否在 $x$ 和累计步数 $p$ 为单盘状态，初态在外且为零步。沿用[轨迹列及计费上限](research/next32/high-all.md)的所有列，盘数列上限为 $K$。当 $T=32$ 时每处观察增加一列 $\mathbf{1}_{\{\text{在 } x\}}(32-p)_+$，上限 1249。只将这一列有正贡献的盘倒放到 $H$，它们小于 $H$ 刚固定的底盘，因此从 $x$ 整塔完成一次疏散，用已知斜率 32 下界即可。

文件每行依次给 $s,K,T,2\theta,B$、末段外柱直达上限、分裂路径及非零列权重的分子，分母统一为 $10^7$。核验程序验证以下两项。

1. 对[最小塔高分裂](research/next32/many-64.md)检查所有子分支齐全。无分裂记为短横。对每一叶子，跨越所选最低间隔而不动的盘，在相应观察区间内全程静止于 $x$。因此禁止在该间隔单独留步，同时允许跨整个区间的静止转移，照收其中每个观察的在柱费。其余区段只允许在 $x$ 上不动，也不允许一步从 $x$ 回到 $x$。动态规划对所有转移取最小累计收费。区间步数不少于四时局部转移费为零，故在累计步数 $q$ 处只需取前层 $p\le q-4$ 的最小值。逐个终态检查总费至少 $T-q$。
2. 对所有列将上限乘权重求和。设直达列权重为 $c_i$，联合列 $U_i+2W_i$ 权重为 $o_i$，无列时取零。由[直达联合计数](research/next32/four-64.md)，这两列的原上限可分别减去 $2-z_i$，末段仅有直达列。扣去 $\theta Z$ 后至少可节省 $2\min(c_i+o_i,\theta)$。加回 $(32-T)K-1249$ 后核验结果严格小于 $B+1$。即
$$
 D-\theta Z<B+1.
 \tag{3}
$$
式 (2) 右侧若为 $B+32(k-K)_++\theta Z$ 或更大，就有 $D+32(k-K)_+<\Delta+1$。两侧均为整数，足够推出 (1)。

#### 4. 三至二十九次覆盖

取 $s=b$，末次观察为终点，外柱直达至多三枚。下表最后一列是式 (3) 左侧各有理上界的向下取整，按 $b$ 升序。每行的每个 $b$ 只用一组权重。

| $b$ | 新盘范围 | $d$ | $K$ | $T$ | $B$ | 上界取整 |
|---|---|---:|---:|---:|---|---|
| 3 | 全部 | 10 | 67 | 16 | 395 | 387 |
| 4–8 | 全部 | 6 | 63 | 16 | $350-17b$ | 265,236,214,198,186 |
| 9–16 | 全部 | 3 | 60 | 16 | $182-5b$ | 133,125,118,113,109,106,103,100 |
| 17–26 | 全部 | 3 | 60 | 32 | $182-5b$ | 82,78,73,69,66,62,59,56,54,51 |
| 27–29 | $r\ge26$ | 3 | 58 | 32 | $182-5b$ | 39,38,36 |
| 27–29 | $r\le25$ | 1 | 59 | 32 | $94-b$ | 54,52,49 |

前四行有 $K=57+d$，故 $k-K=27-d-r$。第五行 $k\le58$。末行 $32(26-r)=32+32(k-59)$。各行均满足第 3 节末所需条件。

#### 5. 至少三十次覆盖

取 $s=29$，末次观察为 $t_{30}$，末段直达上限改为四。$K=58,T=32,\theta=0$。程序在 131 个分支上验证的最大分子为 $345439486$，故 $D\le34$。

若任一覆盖切点全部所选盘都在 $x$，全体倒放得 $Q\ge32\ell-1249$。此时直接用 $\Delta\ge\max(0,32(27-r))\ge32(k-58)_+$ 即足够。否则，从 $t_{30}$ 到终点尚有 $b-29$ 个区段，**每段开始时的每枚外盘都要动**。完整覆盖会用到它所在的柱，最后一段若不再用该柱，它只能是终点须清空的禁柱。

若在 $t_{30}$ 只有一枚所选盘在外，其余 $\ell-1$ 枚倒放给 $D\le32$，故计入余下费用后至多为 $32-(b-29)\le62-b$。若至少两枚在外，第一段至少走两步，其余各至少一步，故至多为 $34-(b-29)-1=62-b$。由 (2) 取 $d=1$，余项 $32(26-r)_+=32(k-58)_+$ 也已补齐，得到 (1)。

#### 6. 结论

所有情形均已排除。五柱上将最小 56 枚转到一根允许柱，其余 29 枚在四柱疏散，费用 $1023+512=1535$，与下界相合。于是
$$
 V_5(85)=1535,\qquad d_5(86)=2\cdot1535+1=3071.
$$
在仓库根目录运行 **python -B research/next64/check86.py**，共核验 161 行整数权重。浮点优化只用来寻找权重。

### A69. 虚拟小盘穿过短块的通式

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-saving.md)。

沿用[虚拟六盘稿](research/next/virtual-six.md)的四柱疏散分块。起柱为 $A$，每个非尾块只使用某三根柱，第四柱记为该块的停柱。首块停柱异于 $A$，相邻块停柱不同。末非尾块之后将尾块停柱取为 $y$。设在全部新盘上面添置 $d$ 枚更小的虚拟盘。一般做法是在每块或尾段开始前将它们整塔转移到该块或尾段的停柱，费用至多 $\Phi_4(d)$。这里 $\Phi_4$ 是四柱 Frame–Stewart 整塔构造费用，$\Phi_4(0)=0$。

**引理。** 若一个非尾块长 $\ell\ge1$，则可将该块前、后两次整塔转移的合计预算 $2\Phi_4(d)$ 至少降低
$$
S_d(\ell)=\max_{0\le j\le d}
\left\{2[\Phi_4(d)-\Phi_4(d-j)]-(\ell+1)(2^j-1)\right\}.
$$
若有若干两两不相邻的非尾块，可将各自的节省量相加。对相邻块只能直接选其一。

**证明。** 记本块停柱为 $w$，进入本块前虚拟盘塔在 $u$，其下一停柱为 $v$，则 $u,v\ne w$，允许 $u=v$。先把较小的 $d-j$ 盘从 $u$ 整塔转移到 $w$。以下只使用其余三柱。对本块每个新盘动作，三柱中有一根不是该动作的端点。在动作前把较大的 $j$ 枚虚拟盘整塔转移到这根空闲柱，若已在该柱就不动。这样新盘动作总能执行。末个动作后将这 $j$ 盘整塔移到 $v$。共用至多 $\ell+1$ 次三柱转移，每次至多 $2^j-1$ 步。最后把 $w$ 上的 $d-j$ 盘转到 $v$ 即可。全部虚拟盘都比原新盘小，故该构造与原新盘在各柱上的堆叠无关。

两端四柱转移合计至多 $2\Phi_4(d-j)$。逐个 $j$ 与原预算比较并取最大即得公式。$j=0$ 保证节省量非负。不相邻块用到的转移预算互不重叠且端点仍吻合，故可以逐项相加。$\square$

若有 $b+1$ 个非尾块，$L$ 为原新盘总步数，$I$ 是不含相邻块编号的集合，则
$$
L\ \ge\ V_4(r+d)-(b+2)\Phi_4(d)+\sum_{i\in I}S_d(\ell_i).
$$
这由修改后路径给出 $r+d$ 盘的四柱疏散直接得到。

**十盘实例。** 取 $d=10$，依次使用 $j=0,1,2,3$，代入 $\Phi_4(10),\Phi_4(9),\Phi_4(8),\Phi_4(7)=49,41,33,25$，可保证
$$
S_{10}(\ell)\ge\max\{0,\ 14-(\ell-1),\ 26-3(\ell-1),\ 34-7(\ell-1)\}.
$$
长 $1$ 至 $14$ 的块依次可节省 $34,27,20,17,14,11,8,7,6,5,4,3,2,1$ 步。

同理 $d=6$ 取 $j=0,1,2$ 可保证 $S_6(\ell)\ge\max\{0,6-(\ell-1),10-3(\ell-1)\}$。这复现了虚拟六盘稿中单个短块的全部节省量，无需图搜索。相邻两块、三块的联合节省表仍需另证。

### A70. 两次覆盖分支增加两条长度限制

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/two-more.md)。沿用 A65 记号。补充[四行权重](research/next64/two_more_weights.txt)。

#### 1. 前三块合计启动至少十二枚时

记截至 $T$ 已启动的新盘数为 $M=r-h$，其中前两块启动 $m$ 枚，第三块启动 $d=M-m$ 枚。三块长为 $u,v,w$，未用柱为 $a,p,c$。以下取 $M\ge12$。单块至多启动七枚，单块启动四枚至少八步，见[三柱块计数](research/next64/blocks.md)第 2 节。

**至少两块达到七步。** [原稿](research/next64/two.md)第 2 节已经排除 $v,w\le6$。还须排除两种情形。

* 若 $u,v\le6$，则 $m\le6$，从而 $d=6$ 或 $7$。第三块允许 $A$，此前启动且未冻结在 $c$ 的盘数设为 $i$。按[三柱块计数](research/next64/blocks.md)式 (1)，$d=6$ 时 $i\le1$，因为 $2+31\cdot2>63$。$d=7$ 时 $i=0$，因为 $1+63>63$。无论哪种情形，$c$ 上至少冻结了 $m-i\ge5$ 枚。这些盘已在前两块完成从 $A$ 到 $c$ 的四柱整塔转移，需要至少 $\Phi_4(5)=13$ 步，矛盾。
* 若 $u,w\le6$，则 $d\le3$，$m\ge9$，故 $p\ne A$。在第二块冻结的盘不超过三枚，因为它们在第一块就要启动。删去这些盘后前两块能拼成三柱路径，启动至多七枚，故 $m\le10$，$d\ge2$，$c\ne A$。第三块冻结在 $c$ 的盘在前两块已完成整塔转移，因 $p\ne c$，由 $T_2\le6$ 至多六枚。此前启动者至少还有 $m-6\ge3$ 枚在第三块活动柱中，在首次启动的两枚盘的不同柱对段之间至少整塔转移一次，故 $w\ge2+7=9$，矛盾。

**当 $s\ge8$ 时，中块必达到七步。** 由[三柱块计数](research/next64/blocks.md)第 3.4 节，$S$ 在前两块已经全启动。它们均在第三块活动柱内，因为末用柱 $y\ne c$。若 $d\ge2$，在第三块相邻不同柱对段之间它们须整塔转移，最小者至少走 $2^{s-1}>63$ 步。因而 $d\le1$，$m\ge11$。第一块启动至多七枚，第二块至少启动四枚，故 $v\ge8$。

#### 2. 整数核验及尚余的情形

[核验程序](research/next64/check_two_more.py)在 $M\ge12$ 时枚举达到七步的两个位置，在 $h>0,s\ge8,M\ge12$ 时再把第二块下界提到至少七步。其余条件与[原稿](research/next64/two.md)相同。执行 **python -B research/next64/check_two_more.py**，合计核验 21 行。各行余量仍以 $10^7$ 为公分母。

| $r$ | $K$ 上限 | 条件数（含重复） | 最小严格余量分子 |
|---:|---:|---:|---:|
| 0–10 | 83 | 11 | 114991700 |
| 11 | 83 | 119 | 17044103 |
| 12 | 81 | 177 | 2770181 |
| 13 | 78 | 261 | 101436166 |
| 14 | 77 | 327 | 82770581 |
| 15 | 76 | 264 | 156708582 |
| 16 | 75 | 132 | 11697172 |
| 17 | 73 | 42 | 19809928 |

故在 $n=92$ 时，$k=91-r$，只余 $r=17,k=74$。此时 $s=10$ 或 $11$，且 $h\ge4$。若 $s=10$，由原稿式 (2) 只能 $h=4,j'=3$。中块冻结的 $S$ 盘数为四或五，故 $u,w\ge15,v\ge25$，尾长至少 $120$。此时 $L\ge93+5+120=218$，$\Delta\ge474$。原稿 9999 行给出
$$
\Omega+16K-1249\le
\frac{4944074478+4056378\cdot74}{10^7}+16\cdot74-1249
=459.424645<475 .
$$
由整数性足够。

若 $s=11$，则 $e=6,h\in\{4,5,6\}$，中块恰冻结五枚 $S$ 盘。逐块下界为 $(31,57,31,60)$，总费 $L\ge125+63=188$。上式在 $L\ge203$ 时足够。剩余的 $188\le L\le202$ 情形见[长块与合塔计费](research/next64/two-tall.md)。

### A71. 疏散 92 盘排除两次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/two-tall.md)。补充[20 行权重](research/next64/two_tall_weights.txt)，使用 A67 的三柱分配引理。

#### 1. 计数目标和观察

按[两次覆盖稿](research/next64/two.md)和[补充稿](research/next64/two-more.md)，只须研究 $n=92,k=74,r=17,s=11$。此时在切分时刻 $H$ 以后的新盘长度 $L\ge188$，四块长度分别至少为 $(31,57,31,60)$。记 $J$ 为 $H$ 以后总步数 $q_i\le15$ 的旧盘，$\Omega=\sum_{i\in J}(16-q_i)$。原稿式 (1) 的左侧为 $\Omega-65$，右侧 $\Delta=L+256\ge444$，故只须证明
$$
\Omega<510 . \tag{1}
$$

在四块内各取第 $5,7,9$ 次新盘动作刚结束时观察，另加 $H$ 和终点。中间状态 $X,W,F$ 分别代表固定柱 $x$、本块未用柱、当步避开的另一根外柱。终点 $O$ 合并 $y,z$。沿用[十五步轨迹第 3 节](research/next32/two-66.md)的零步、一步及所有相关费用列，盘数上限为 74，不作最小塔高分裂。前一块观察后至少还余四步，后一块首次观察序号为五，故两个方向的联合限制均适用。

对第二块末次观察至第三块首次观察、第三块末次观察至尾块首次观察的两个区间作下面的计数。在程序中它们分别是第 7、10 段。

#### 2. 静止盘与其上方的盘

固定一个区间。对各盘记 $p$ 为从 $H$ 至区间左端的累计步数，$m$ 为区间内步数。此时 $1\le p\le15$，因为 $H$ 时旧盘避开 $x$，至左端新盘已用齐其余四柱。把 $J$ 分为三组。

* $I$ 为始终停在 $x$ 的盘。若非空，取其中最小者为 $d_*$，否则取 $H$ 时固定在 $x$ 的底盘 $D$ 为 $d_*$。
* $U$ 为比 $d_*$ 小的盘。凡区间内使用过 $x$ 而不属 $I$ 的盘，必属 $U$。确实，左端 $x$ 上动过的盘在未动者上方，外柱盘要进 $x$ 也只能放在 $d_*$ 上方。
* $G$ 为其余盘。它们两端均在外柱，且整个区间不能使用 $x$。

在两端均在外柱的盘中，允许自由选择 $U$ 或 $G$，但 $FF$ 的两步盘强制属于 $U$。它必须在左观察后第一步新盘动作之前离开原柱，且到右观察的前一步新盘动作以后才能到达终柱。在这期间新盘已用齐四根外柱，故唯一的中转柱为 $x$。

##### 2.1 留在四柱中的盘

对 $G$ 中从 $W$ 到 $W$ 的盘，区间两端的 $W$ 异柱。任取其中 $d$ 枚单独投影即是四柱整塔转移，费用至少 $\Phi_4(d)\ge8d-31$。只取正贡献者可得
$$
\sum_{i\in G,\,WW}(8-m_i)_+\le31.
$$
对 $G$ 中从 $W$ 出发的盘，区间内新盘使用这根柱时同时腾空另一柱。按此截断即为四柱疏散。对 $G$ 中终到 $W$ 的盘倒放同理。由 $V_4(d)=(\Phi_4(d+1)-1)/2\ge8d-48$，分别有
$$
\sum_{i\in G,\,W\text{ 出发}}(8-m_i)_+\le48,\qquad
\sum_{i\in G,\,W\text{ 终到}}(8-m_i)_+\le48 .
$$
三列对应程序的 fourdWW、fouroutW8、fourinW8。

##### 2.2 同时使用斜率 16 与 32

令 $z=|U|$，在本节中 $z$ 只表示盘数。取 $U$ 的任意子集 $U'$，其中 $t=|U'|\le35$。在 $x$ 上摆好 $I\cup U'$ 的整塔。静止组 $I$ 在底部不动，只把 $U'$ 的 $t$ 枚分配到区间左端的实际三柱状态，按[三柱目标分配引理](research/next64/height-split.md)费用至多 $\Phi_5(t)$。再将这批盘从左端倒放至 $H$，终态避开 $x$ 和 $D$ 的来柱，构成五柱疏散。该论证允许略去原先在 $x$ 上的部分 $U$ 盘，因为保留盘的投影仍合法。

记 $R_a(B)=\sum_{i\in B}(a-p_i)$。由此前已证的两条疏散下界，有
$$
R_{16}(I\cup U')\le369+\Phi_5(t),\qquad
R_{32}(I\cup U')\le1249+\Phi_5(t). \tag{2}
$$

在 $z\le34$ 时取 $U'=U$。$z\ge35$ 时取任意 35 枚，再对剩余每枚用 $32-p_i\le32$。用 $\Phi_5(35)=351$ 及表内各段费用，得到下列计数列。表中 $R_a$ 不带参数时表示 $R_a(I\cup U)$。

| 分支 | $z$ 范围 | $\Phi_5(t)$ 所用上界 | merge 列 | big 列 |
|---:|---:|---:|---|---|
| 0 | 0–9 | $31t/10$ | $10R_{16}-31z\le3690$ | $10R_{32}-31z\le12490$ |
| 1 | 10–19 | $8t-49$ | $R_{16}-8z\le320$ | $R_{32}-8z\le1200$ |
| 2 | 20–34 | $16t-209$ | | $R_{32}-16z\le1040$ |
| 3 | 35 以上 | $351$ | | $R_{32}-32z\le480$ |

另对分支 0、1 分别用 $z\le9,19$，对分支 2、3 分别用 $-z\le-20,-35$。

##### 2.3 选择累计步数最少的二十枚

仅当第 7、10 段的分支依次为 $(2,1)$ 时，在第 7 段另取 $U$ 中 $p$ 最小的 20 枚为 $U'$，并列任选，令 $\tau=\max_{i\in U'}p_i$。由 (2)
$$
R_{16}(I)+\sum_{i\in U'}(16-p_i)\le480 . \tag{3}
$$
按 $\tau$ 再分为 $[1,4],[5,5],[6,6],[7,7],[8,15]$ 五种。

当前四种中 $\ell\le\tau\le h$ 时，至少二十枚 $U$ 盘有 $p_i\le h$，故相应计数取负后至多 $-20$。未入选的 $U$ 盘都满足 $p_i\ge\ell$，入选者满足 $p_i\le h$。因而
$$
R_{16}(I)+\sum_{i\in U}(\ell-p_i)_+
\le R_{16}(I)+\sum_{i\in U'}(h-p_i)
\le160+20h .
$$
若 $\tau\ge8$，所有未入选者都满足 $8-p_i\le0$，由 (3) 得
$$
R_{16}(I)+\sum_{i\in U}(8-p_i)\le320 .
$$

#### 3. 整数复核

两个区间各有四种分支，$(2,1)$ 替换为五行，共二十行。各行前两个数为分支号，必要时再写 $\tau$ 区间的两个端点。余下为各列非负整数分子，分母统一为 $10^7$。每一段枚举状态和步数，允许的分类均计入。以当前柱类型及累计步数为状态，只保留到达该状态的最小加权费，逐边加上对应收费。盘数列在 $H$ 收一次。各终点累计步数为 $q$ 的路径均收费至少 $10^7(16-q)$。逐盘相加后，权重分子和各列上限的内积即给出 $10^7\Omega$ 的上界。

在仓库根目录可依次运行

~~~powershell
python -B research/next64/check_two_more.py
python -B research/next64/check_height_split.py
python -B research/next64/check_two_tall.py
~~~

最后一项二十行最大内积为 $5099606202$，出现在 $(2,1)$ 且 $1\le\tau\le4$ 时，故 $\Omega\le509.9606202<510$。这给出 (1)，补足 $n=92$ 的两次覆盖分支。$\square$

### A72. 只按盘数的递推，三至八次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height.md)。[整数程序](research/next64/check_height.py)使用 A66 的后段并盘和 A67 的构造。采用 [Grosu 的引理 12 与 16](https://arxiv.org/pdf/1508.04272)，在起终柱集相交时同时验证每盘确实移动。

#### 1. 目标和选取的区间

沿用[85 盘稿](research/next64/五柱85盘.md)的切分。$H$ 时刻底盘 $D_*$ 刚从 $u_0$ 永久落在 $x$，截至此刻另有 $k$ 枚已启动旧盘。此后 $r$ 枚更大的新盘只用 $A,B,y,z$ 四根外柱，从 $A$ 疏散至 $y,z$。记旧盘、新盘在 $H$ 后的步数为 $Q,L$，记 $\Delta=L-64r+1344$。本文证明
$$
Q+\Delta\ge 32k-1249 \tag{1}
$$
在以下条件下成立。

| 截至较早末用时刻的覆盖数 $b$ | $k+r$ 的上限 |
|---|---:|
| 3 | 86 |
| 4 至 8 | 85 |

假定 $b\ge1$。将第一步新盘动作完成时记为 $t_0$，第 $j$ 次完整覆盖动作刚完成时记为 $t_j$，$1\le j\le b$。下一次覆盖从本次完成动作重新计数。另记终点为 $t_{b+1}$。每个 $t_j$ 时旧盘至多占 $x$ 及两根外柱，因为在新盘动作处旧盘避开其两个端点，终点则避开 $A,B$。各段共享新盘动作，不共享旧盘动作。

每个区间 $[t_j,t_{j+1}]$ 有以下性质。

1. 在左端占用的任一外柱上，旧盘组可正向投影成一次五柱疏散。因为新盘会使用该柱，动作当时该组避开这根柱及另一端。末区间中若某柱没有再使用，因 $y,z$ 的末用均不早于 $t_b$，这根柱必属 $A,B$，正放到终点即可。这里若柱在 $t_b$ 当步使用，则左端本来就没有旧盘。
2. 在右端占用的任一外柱上，旧盘组可反向投影成一次五柱疏散。普通区间用覆盖性质，末区间用 $y,z$ 均在 $t_b$ 或之后用过。
3. 全区间从未在 $x$ 上的任意 $t$ 枚旧盘，合计费用至少为
   $$
   J(0)=0,\qquad J(t)=\left\lceil\frac{\Phi_4(t+2)-1}{4}\right\rceil\quad(t\ge1).
   $$
   这里 $\Phi_p$ 表示 Frame–Stewart 整塔构造费用。事实上每枚都已移动，普通区间两端支撑包含在两个不同的二元外柱集中，因为最后的动作引入未用柱。两集不交时用 [Grosu 引理 12](https://arxiv.org/pdf/1508.04272#page=4)，相交一柱时用[引理 16](https://arxiv.org/pdf/1508.04272#page=7)。末区间的右端支撑可取 $\{y,z\}$。若左端空闲外柱也恰为 $\{y,z\}$，则截到 $y,z$ 中较迟末用的那一步。在此以前两柱已均用过，故每枚都已移动，该步使用 $y,z$ 中至少一柱，新右端的空闲外柱集已不同。这样仍可应用同样的引理。

#### 2. 区间内的盘组费用

记
$$
\begin{aligned}
V(n)&=\max\{n,2n-3,4n-21,8n-97,16n-369,32n-1249\},\\
E(0)&=0,\qquad E(n)=1+V(n-1)\quad(n\ge1),\\
X(n)&=\min_{0\le j\le n}\{V(j)+V(n-j)\},\\
D(n)&=\max\{E(n),V(n+2)-3\}.
\end{aligned}
$$
$V$ 是五柱疏散的已证下界。以一座塔开始且全部盘都动过时，最大盘首动之前上方盘已完成疏散，所以费用至少为 $E$。区间一端的外柱组按两柱分别使用第 1 节的疏散下界，合计可用 $X$。

若从 $x$ 上 $n$ 枚整塔开始，终点只占两根外柱，则可用 $D(n)$。证明是先在塔底补两枚较大的盘。照放原路径，另两根外柱仍空。把补入的两枚分别移到这两柱，再将其中较小者叠到较大者上，共增加三步。结果是 $n+2$ 枚从 $x$ 疏散，故原费用至少 $V(n+2)-3$。同一估计可逆向使用。

取区间左端在 $x$ 上且区间内动过的 $a$ 枚盘，记
$$
R(a)=\max\left\{E(a),\min_{0\le j\le a}\{D(j)+2E(a-j)\}\right\}.
$$
若其中 $j$ 枚右端在外，则这 $j$ 枚可用 $D(j)$。其余 $a-j$ 枚从 $x$ 出发后都回到 $x$。投影到这组中，在最大者首离 $x$ 及末回 $x$ 处分别正放、倒放，各需 $E(a-j)$，两部分不重叠。因此合计费用至少 $R(a)$。

另取区间左端在外且区间内曾在 $x$ 上的 $i$ 枚盘，记
$$
Y(i)=\max\left\{X(i),\min_{0\le j\le i}\{D(j)+2(i-j)\}\right\}.
$$
若其中 $j$ 枚右端在 $x$，倒放得到 $D(j)$。其余每枚都曾进入又离开 $x$，至少走两步，故合计费用至少 $Y(i)$。

#### 3. 前段和完整区间的递推

从旧盘中任取 $m$ 枚。以 $F_j(m)$ 表示它们从 $H$ 到 $t_j$ 的费用下界，$S_j(m)$ 表示加上在 $t_j$ 全部位于外柱这一条件的费用下界。置 $F_0(m)=S_0(m)=0$。计算第 $j$ 段时枚举
$$
0\le g\le m,\qquad 0\le a\le g,\qquad 0\le i\le m-g,\qquad t=m-g-i .
$$
其中左端有 $g$ 枚在 $x$，其内 $a$ 枚在本区间动过。左端在外的盘中有 $i$ 枚进入过 $x$，剩余 $t$ 枚整段都不用 $x$。从 $H$ 到左端的费用下界为
$$
p=\max\left\{F_j(m),\ V(g)+S_j(m-g),\
\max_{0\le l\le i}\big[V(g+l)+S_j(m-g-l)-C_5(a+l)\big]\right\} . \tag{2}
$$
这里 $C_5$ 是[三柱分配稿](research/next64/height-split.md)第 2 节的构造费用。为证第二项，在 $x$ 的 $g$ 枚都小于 $D_*$，倒放至 $H$ 时避开 $x,u_0$。为证第三项，任取那 $i$ 枚中的 $l$ 枚。它们小于 $x$ 上整段未动的最小所选盘，若无此盘则小于 $D_*$。故可先将 $g+l$ 枚放在 $x$ 上，再用 $C_5(a+l)$ 步以内把顶端的 $a+l$ 枚分到左端真实位置，接着倒放至 $H$。其余盘在左端均在外，可单独加上 $S_j(m-g-l)$。这些投影只在盘集互不相交时相加。

置
$$
c=\max\{X(m-g),\ J(t)+Y(i)\}.
$$
左端外柱的全体可用 $X(m-g)$，也可以分成从未使用 $x$ 的组和使用过 $x$ 的组。由第 2 节可递推
$$
\begin{aligned}
F_{j+1}(m)&=\min_{g,a,i}\{p+R(a)+c\},\\
S_{j+1}(m)&=\min_{g,i,\ a=g}
\{p+\max(X(m),D(g)+c,D(g)+J(t)+2i)\}.
\end{aligned} \tag{3}
$$
第二式中右端全部在外，故 $a=g$，并可用区间右端倒放的 $X(m)$。左端在 $x$ 的盘可改用 $D(g)$，且所有 $i$ 枚访问过 $x$ 的外盘都必须离开。由此每个真实区间都在最小化范围内，逐段归纳即可。

#### 4. 最末区间和新盘合计

固定虚拟盘数 $d\ge1$，令
$$
B=64d-(b+2)\Phi_4(d),\qquad Z=32(27-d-r)_+.
$$
由[常规插入](research/next64/height-saving.md)及 $V_4(u)\ge\max(32u-480,64u-1344)$，有 $\Delta\ge B+Z$。在最后区间，另取 $1\le e\le\min(d,t)$，对上述整段不用 $x$ 的 $t$ 枚中任意 $e$ 枚作[后段并盘](research/next64/splice.md)。若它们最后区间内的费用为 $q_e$，则
$$
q_e+\Delta\ \ge\ 64e-(b+1)\Phi_4(e)+32(27-e-r)_+
\ \ge\ 64e-(b+1)\Phi_4(e)+Z .
$$
其余 $t-e$ 枚可用 $J(t-e)$。于是把 $\Delta-B-Z$ 一并计入，末区间可将 $J(t)$ 加强为
$$
J_*(t)=\max\left(\{J(t)\}\ \cup\
\{J(t-e)+64e-(b+1)\Phi_4(e)-B:1\le e\le\min(d,t)\}\right).
$$
令 $T(m)$ 为 $j=b$ 时式 (3) 第一行只在本次计算 $c$ 时将 $J$ 换成 $J_*$ 的值。设 $Q'$ 是所选 $m$ 枚从 $H$ 至终点的合计费用，则
$$
Q'+\Delta\ge T(m)+B+Z . \tag{4}
$$
先前任何一次递推都不使用 $J_*$。整条路径上的新盘费用只计了一次。

#### 5. 截断和核验

给定 $K$，取 $m=\min(k,K)$。若 $k+r\le K+27-d$，则 $Z\ge32(k-m)$。只要
$$
\max_{0\le m\le K}\{32m-1249-T(m)\}\le B, \tag{5}
$$
由 $Q\ge Q'$ 和式 (4) 即得式 (1)。各档整数结果为

| $b$ | $d$ | $K$ | 式 (5) 左端 | $B$ | $K+27-d$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 69 | 394 | 395 | 86 |
| 4 | 10 | 68 | 335 | 346 | 85 |
| 5 | 10 | 68 | 296 | 297 | 85 |
| 6 | 6 | 64 | 235 | 248 | 85 |
| 7 | 6 | 64 | 219 | 231 | 85 |
| 8 | 6 | 64 | 204 | 214 | 85 |

在仓库根目录分别运行 `python -B research/next64/check_height_split.py` 和 `python -B research/next64/check_height.py`。前者核对分配构造用到的四柱有限图，后者逐项递推并比较表中各值。[核验器](research/next64/check_height.py)中固定 $m,g,a$ 后按 $i$ 递增更新 $p$，每次纳入 $l=i$，故式 (2) 的全部候选都已覆盖。$\square$

### A73. 移动观察点，改进三至八次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-long.md)。结论为 $b=3,4,5$ 时 $k+r\le87$，$b=6,7,8$ 时 $k+r\le86$。以下令第 0 块从首个新盘动作开始，第 $j$ 块从第 $j$ 次完成覆盖的动作开始，最前 $c_0\le b-1$ 个块按长短分类。相邻新盘柱对不同，因为否则可删同盘往返。

#### 1. 至少有一个短块

记
$$
\sigma(e)=\max_{0\le j\le e}\{2(\Phi_4(e)-\Phi_4(e-j))-3(2^j-1)\}.
$$
短块长至多二，故虚拟 $e$ 盘的节省至少为 $\sigma(e)$。在常规 $d$ 盘插入时可用 $\sigma(d)$，在末区间选 $e$ 枚并盘时可用 $\sigma(e)$。这是因为最迟取到的短块编号至多 $b-2$，从而该块及下一块的停柱转移都在 $t_b$ 之前，未占用并盘时按真实位置分配的那一次费用。

高度递推稿第 4 节的 $B,Z$ 不变，仍只计算一次 $Q'+\Delta-B-Z$ 的下界。末区间内将 $c$ 替换为
$$
\max\{X(m-g)+\sigma(d),\ J_{\rm short}(t)+Y(i)\},
$$
其中
$$
J_{\rm short}(t)=\max\left(
\{J(t)+\sigma(d)\}\cup
\{J(t-e)+64e-(b+1)\Phi_4(e)-B+\sigma(e):1\le e\le\min(d,t)\}
\right).
$$
其他递推保持不变。

#### 2. 所取块均至少三步

对 $0\le j<c_0$，在第 $j$ 块的**第二步**刚完成时再做一次观察，记为 $t'_j$。因为块内相邻柱对不同且只用三柱，第一步、第二步合用三柱，第二步、第三步也合用三柱。第 $j$ 块未用的柱在 $t_{j+1}$ 动作处必被使用。因此 $[t'_j,t_{j+1}]$ 仍为完整覆盖区间，末动作引入新柱。两端及区间内的投影原样成立。

记 $G_j(m)$ 为到原时刻 $t_j$ 的加强费用下界，初值 $G_0(m)=0$。每次更新只需到 $t_{j+1}$ 的下界。$S_j$ 始终取高度递推稿式 (3) 给出的原值。对于移位的块，式 (2) 中的 $g,a,i,t$ 改在 $t'_j$ 及 $[t'_j,t_{j+1}]$ 上定义。取
$$
p=\max\left\{G_j(m),V(g)+S_j(m-g),
\max_{0\le l\le i}\{V(g+l)+S_j(m-g-l)-C_5(a+l)\}\right\}.
$$
这里 $S_j$ 对全部在 $t'_j$ 的外柱上的任意子集仍可用。$j=0$ 时只取零。$j\ge1$ 时从原区间 $[t_{j-1},t_j]$ 延至 $t'_j$，期间四根外柱仍全部使用过，右端仍只可能占两根外柱和 $x$。对整段始终不在 $x$ 上的盘，取原区间即可使用 $J$。所以前稿式 (3) 对这个加长区间的右端外柱条件仍给出同一个 $S_j$。此处只取数值下界，不将它加到 $G_j$ 上。

在 $t'_j$ 的两根空闲外柱中，一根是本块停柱，另一根记为 $v$，有 $f$ 枚所选盘。$v$ 在本块第一步用过，故这 $f$ 枚在 $t_j$ 和 $t'_j$ 之间可逆向投影成一次疏散。费用至少为 $V(f)$。这和截至 $t_j$ 的费用时间不重叠，也和当前位于 $x$ 的 $g$ 枚倒放至 $H$ 的费用盘集不重叠。于是可取
$$
\begin{aligned}
p'&=\max\{p,G_j(m)+V(f),V(g)+V(f)\},\\
c'&=\max\{J(t)+Y(i),V(f)+V(m-g-f)\},\\
G_{j+1}(m)&=\min_{g,a,i,f}\{p'+R(a)+c'\}.
\end{aligned}
$$
第二行直接按两根外柱的实际盘数向后投影疏散。最小化中取 $0\le f\le m-g$，其余范围如前稿。注意 $V(f)$ 在前后两部分计费的时间不同。

从 $j=c_0$ 开始改用原观察，按前稿式 (2)、(3) 继续递推 $G$，即在其中把 $F_j(m)$ 换成 $G_j(m)$，保留原 $S_j$。末区间仍在 $t_b$ 开始，用前稿的 $J_*$。

#### 3. 复算结果

对 $m\le K$ 中前稿已经核验的部分，沿用其式 (5)。该不等式与 $r$ 无关，在扩大 $K$ 时仍有效。新增的 $m$ 如下表，数对依次为短块、全部长块两种情况下 $32m-1249-T(m)$ 的上界，其中 $T(m)$ 表示按各自方法算得的末区间累计下界。

| $b$ | $d$ | $c_0$ | 新增 $m$ | 按 $m$ 递增的数对 | $B$ | 新 $K$ |
|---:|---:|---:|---|---|---:|---:|
| 3 | 10 | 2 | 70 | $(385,391)$ | 395 | 70 |
| 4 | 10 | 2 | 69,70 | $(323,333),(339,343)$ | 346 | 70 |
| 5 | 10 | 4 | 69,70 | $(281,289),(293,297)$ | 297 | 70 |
| 6 | 6 | 2 | 65 | $(244,246)$ | 248 | 65 |
| 7 | 6 | 2 | 65 | $(225,227)$ | 231 | 65 |
| 8 | 6 | 2 | 65 | $(209,212)$ | 214 | 65 |

所有数均不超过相应的 $B$。用 $k+r\le K+27-d$ 即得结论。依前稿核验两项之后，运行 `python -B research/next64/check_height_long.py`。[程序](research/next64/check_height_long.py)中枚举 $f$ 前先使用 $V(f)+V(m-g-f)\ge X(m-g)$，若该候选已经不可能降低当前最小值即可跳过。$\square$

### A74. 按余盘数合并高度和虚拟盘界

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-mix.md)。结合[核验器](research/next64/check_height_mix.py)得到对 $b=3,6$ 可取 $k+r\le88$，对 $b=4,5$ 可取 $k+r\le89$，对 $b=7,8$ 可取 $k+r\le87$。

#### 1. 同时适用于不同虚拟盘数的截断

设 $k+r\le C$。取
$$
m=\min(k,C-17),\qquad \rho=C-m .
$$
对 $0\le d\le10$ 都有
$$
32(27-d-r)_+\ge32(27-d-\rho)_++32(k-m). \tag{1}
$$
若 $k=m$，用 $r\le\rho$ 即可。否则 $\rho=17$，$27-d-\rho\ge0$，并有 $r\le\rho-(k-m)$。

沿用前稿的前 $c_0$ 块分类。若其中至少一块长不超过二，令 $s(d)=\sigma(d)$ 为[短块节省](research/next64/height-long.md)第 1 节给出的保证量。否则全取 $s(d)=0$，并按照前稿第 2 节移动观察点。记
$$
\begin{aligned}
A(d,j)&=64d-j\Phi_4(d)+32(27-d-\rho)_++s(d),\\
B&=\max_{0\le d\le10}A(d,b+2),\\
J_\rho(t)&=\max\left(\{J(t)+B\}\cup
\{J(t-e)+A(e,b+1):1\le e\le\min(10,t)\}\right).
\end{aligned}
$$
由于 $c_0\le b-1$，所用短块节省仍不占用末区间并盘的分配。这里 $d=0$ 表示只用原新盘的四柱疏散下界。

由式 (1)，常规插入给 $\Delta-32(k-m)\ge B$，并盘则给 $q_e+\Delta-32(k-m)\ge A(e,b+1)$。在末区间 $[t_b,t_{b+1}]$ 用
$$
c=\max\{X(m-g)+B,\ J_\rho(t)+Y(i)\}
$$
代替原式，得到 $Q'+\Delta-32(k-m)$ 的下界 $T_\rho(m)$。此前的递推不变。故只须
$$
32m-1249-T_\rho(m)\le0. \tag{2}
$$

#### 2. 核验

对 $b=3$ 时的 $m\le69$、$b=4,5$ 时的 $m\le68$、$b=6,7,8$ 时的 $m\le64$，已经由高度递推稿式 (5) 给出目标。这里 $k=m$，该式不限制 $r$。其余 $m$ 的式 (2) 左端最大值如下，短块档和长块档分别取最大。

| $b$ | $C$ | $c_0$ | $m$ | 至少有一短块 | 全部长块 |
|---:|---:|---:|---|---:|---:|
| 3 | 88 | 2 | 70–71 | $-2$ | $-4$ |
| 4 | 89 | 2 | 69–72 | $-5$ | $-3$ |
| 5 | 89 | 4 | 69–72 | $-4$ | $-9$ |
| 6 | 88 | 4 | 65–71 | $-10$ | $-2$ |
| 7 | 87 | 4 | 65–70 | $-8$ | $-5$ |
| 8 | 87 | 4 | 65–70 | $-5$ | $-5$ |

在仓库根目录运行 `python -B research/next64/check_height_mix.py`。本次[核验](research/next64/check_height_mix.py)复用前稿的递推函数，按 $c_0,m$ 缓存末区间前各段的下界。它们只取决于已处理的块中哪些移动了观察点，与最终覆盖数和 $\rho$ 无关。$\square$

### A75. 五块整塔上限与启动数取等时的障碍

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/tower-five.md)。沿用 A62 的记号，$j=6$，每盘至多走 63 步，三柱转移 $u$ 枚中的第 $a$ 小盘至少走 $2^{u-a}$ 步，由删去更小盘得出。

#### 1. 三块启动

只取启动的前 13 枚。记第三块新启动 $d$ 枚，第二块不用的柱为 $p$，该块在 $p$ 上冻结的盘集为 $U$。当 $p\ne A$ 时，$|U|\le6$，其余盘在头两块可拼接为三柱路径。

若 $d\le1$，头两块至少启动 12 枚，必有 $p\ne A$ 且 $|U|\ge5$。令 $D=\max U$。

* 若 $|U|=6$ 且最小盘在 $U$，第一块已付 32 步。若最小盘不在 $U$，则 $D$ 至少排第七，第一块在其首动前已经转移至少六枚，也付够了。
* 若 $|U|=5$，只能 $d=1$，非 $U$ 的七枚在拼接中启动。若最小盘不在 $U$，它已经至少走 32 步。否则第三块新盘首动时，除该块不用柱上的盘外，已启动盘全在同一根非源柱。这一组包含 $U$。若其中有比 $D$ 大的盘，$U$ 必在第三块整塔换柱一次。即使齐聚目的柱是 $p$，该大盘进入 $p$ 时，$U$ 也须全部让到另一柱。两次转移合得 32 步。若无这样的盘，第三块冻结盘至多六枚，因它们在前两块完成整塔转移。故齐聚数至少六枚。达到六枚时仍须排除 $D$ 排第六且齐聚盘恰为最小六枚的情况。此时第三块冻结盘恰六枚，分块稿第 3.2 节直接给出齐聚费用 32。齐聚数至少七枚时 $D$ 至少排第七，第一块已经付够。

以下设 $d\ge2$，令 $F$ 为第三块冻结盘集，$t=|F|$，$i=13-t-d$。由分块稿第 2 节，$t\le6,\ i+d\le8$。若 $t=6$，冻结组最小盘在前两块转移已付 32 步。活动组 $i>0$ 时，在第三块第一枚新启动盘首动前按分块稿第 3.2 节已付 $g(i)$，以后在相邻柱对段之间至少再付 $(g(d)-1)g(i)$，合得 $2^{i+d-2}=32$。若 $i=0$，全局最小盘属于冻结组。

若 $t=5$，则 $i+d=8,\ i\ge3$。活动组最小盘在第三块只算段间费已达 $(g(d)-1)g(i)\ge32$，故只看全局最小盘属于 $F$ 的情形。头两块启动 $5+i\ge8$ 枚，故 $p\ne A$，$U$ 是活动组的子集，$|U|\ge i-2$。

若 $|U|=i-2$，其余七枚在三柱拼接中启动，足够。若 $|U|=i$，第一块已把活动组转移一次，和段间费用合计至少 $2^{i+d-2}=64$，矛盾。剩下 $|U|=i-1$。令 $a$ 为不在 $U$ 中的唯一活动盘，$D=\max U$。若 $a>D$，再次齐聚迫使 $U$ 整塔换柱一次，仍付够 $g(i)$ 而导致矛盾。

若 $a<D$，记 $F$ 中小于 $D$ 的盘数为 $v\ge1$，则 $D$ 排第 $i+v\le7$。按分块稿第 3.2 节的计数，$D$ 首动前最小盘已走至少 $2^{i+v-2}$ 步。删去 $U$ 后拼成三柱路径，大于 $D$ 的 $5-v$ 枚 $F$ 盘随后才启动，完成整塔转移，其柱对段之间较小的 $v$ 枚 $F$ 盘和 $a$ 整塔换柱，末段后最小盘还要走一步。三项合得
$$
 2^{i+v-2}+(2^{5-v}-2)2^v+1
 =33+2^v(2^{i-2}-2)\ge33 .
$$
这就证明第一项断言。

#### 2. 五块中最大盘的位置

若有 13 枚整塔转移，第三块只要有一次最大盘移动，正反方向各取至这一步的前缀，由第 1 节，最小盘两边各走至少 32 步。两段只在最大盘动作上重叠，矛盾。同理，最大盘不能在第三块两侧都动。必要时反向，最大盘的所有动作均在头两块。第一块无法启动 13 枚，故全在第二块。

设起终柱为 $A,Y$。第二块不用的 $p$ 不等于 $A,Y$，第四根柱记为 $q$。第二块冻结在 $p$ 的 $U$ 有六枚，因去掉它们后至多启动七枚。记其余七枚中除最大盘外的六枚为 $V$。第一块完整转移 $U$，拼接的三柱路径在最大盘首动前完整转移 $V$，两组最小盘各已付至少 32 步。最大盘动作期间不能让 $V$ 换到另一柱，否则 $V$ 最小盘再付至少 32 步。因此最大盘所有动作只用同一无序柱对 $A,Y$。取最后一次，紧接着 $U,V$ 分别整塔在 $p,q$。

#### 3. 后半段的两块拼接

考察最大盘末动之后，依次剩下第二块的余部以及第三、四、五块。对任何比全部 $U$ 大的盘，第三块不能用 $p$。否则第三块起初在 $p$ 的六枚 $U$ 在这一步须整塔让到第三根活动柱，超过最小者剩下的 31 步预算。同理倒放第五块，这些大盘不能用 $Y$，故它们在第四块结束前已到 $Y$。

设 $W\subseteq V$ 是一组满足这两个限制的盘。只看 $W$，第二块余部和第三块合在一起不用 $p$，再接第四块，已从 $q$ 转移到 $Y$。若第四块不用 $Y$，则第一段单独就是三柱整塔转移。若第四块也不用 $p$，则两段合为三柱转移。其余情形用分块稿第 3.1 节的两块拼接，起柱 $q$ 和终柱 $Y$ 都异于 $p$，拼接后起柱仍异于 $Y$。各情形均给出最小者至少 $g(|W|)$ 步。

若 $V$ 全大于 $U$，取 $W=V$ 即矛盾。否则令 $D=\max U$。第一块启动 $D$ 时其序号至多七，故它排第七。$V$ 中恰有一枚 $a<D$。写 $m$ 为小于 $a$ 的 $U$ 盘数，$0\le m\le5$。

在第一块只看 $U\cup\{a\}$。若 $m\ge1$，最小盘至少走了
$$
 32+16+\cdots+2^m+2^{m-1}=64-2^{m-1}
$$
步。若 $m=0$，下界为 $32+16+\cdots+1=63$。为验证这两式，考虑三柱上从 $n$ 枚整塔向另一柱转移除 $a$ 外的所有盘，其中 $a$ 在最小的 $m$ 枚之下，$n>m+1$。若最大盘第一次就去目标柱，先付 $g(n-1)$，之后其余 $n-1$ 枚从第三柱整塔出发，仍须转移除 $a$ 外的全部，投影后递归。若最大盘第一次去了别处，为了让它最终到达目标柱，上方整塔至少两次换柱，仅此已付 $2g(n-1)=2^{n-1}$，足以覆盖该级以下全部费用。递归到 $n=m+1$，只需计最小的 $m$ 枚整塔转移。取 $n=7$ 即得上式。

若 $m=0$，$a$ 此后不能再动，与第二块内它须为 $V$ 中其余五枚让路矛盾。确实，这五枚比 $D$ 大，不能在第一块启动，第二块内最大盘首动前它们在三柱上须从 $A$ 整塔移至另一柱，连续不同的柱对之间 $a$ 必须移动。若 $m\ge1$，最小盘余量小于 $g(m)$。故 $a$ 同样不能在第三块用 $p$，也不能在第五块用 $Y$。否则仅比 $a$ 小的这 $m$ 枚整塔让开就超出预算。仍可取 $W=V$，矛盾。

于是 $T_5\le12$。代入分块稿第 2 节的式 (3)、(4)，得 $A_6\le \max(19+1,12+8)=20,\ T_{11},T_{12}\le20$。

#### 4. 四块和五块启动的等号

分别令 $(m,s)=(4,18),(5,19)$。若前 $m$ 块达到启动上限 $s$，则最小盘已走至少 32 步，且紧接的第 $m+1$ 块不能再启动盘。

先看 $m=4$。末块新启动数 $d\ge5$。记第 $m$ 块冻结盘集为 $F$，$t=|F|$，活动的已启动小盘有 $i=s-d-t$ 枚。由 $i+d\le8$ 和 $T_3\le11$，有 $t=10,11$。

* 若 $t=10$，则 $i+d=8$ 要求 $i\ge3$，故 $d=5$，前面三块已启动 13 枚，由第 1 节即可。
* 若 $t=11$，冻结组最小盘已走至少 32 步，见分块稿第 3.4 节。此时 $i+d=7$ 且 $i\le2$。若 $i=0$ 最小盘属于冻结组。否则活动组最小盘按分块稿式 (1) 至少走 $\min(i,2)+(g(d)-1)g(i)=32$ 步。

对于 $m=5$，若 $d=1$，则前四块已启动 18 枚，将由下文对 $m=4$ 的结论排除。若 $d\ge2$，则 $t=11,12$。因 $t\ge8$，分块稿式 (2) 说明冻结组在第四块以前已全部启动。第四块至多再启动一枚，否则在两段柱对之间，这 $t$ 枚冻结盘须在三根柱上整塔换柱。于是前四块共启动至多 14 枚，$d\ge5$。

* 若 $t=11$，仍有 $i+d=8$，从而 $d=5$，前四块启动 14 枚，前三块必启动 13 枚。
* 若 $t=12$，则 $i+d=7,\ i\le2$，活动组同上。还须证四块整塔转移 12 枚时最小盘至少走 32 步。必要时倒放，令最大盘在第二块移动。第二块冻结 $u$ 枚，余下 $12-u\le7$ 枚拼接启动。$u=6$ 会使冻结组最小者走至少 64 步，证明与分块稿第 4 节的四块整塔段完全相同。因此 $u=5$，冻结组前后各须至少走 16 步，剩余七枚在拼接启动时最小者也至少走 32 步。

最后说明为什么紧接着不能再启动。对 $m=4$ 先使用此论证，排除 $m=5,d=1$ 后再对 $m=5$ 使用。设第 $m+1$ 块有新启动，令这一块不用的柱为 $p$，第 $m$ 块不用的柱为 $c\ne p$。新启动盘首动时，除 $p$ 上的盘外，原来启动的盘已齐聚在另一根活动柱。它们包含整组 $F$，故齐聚柱只能为 $c$，否则 $t\ge10$ 枚盘在三柱上整塔换柱。第 $m$ 块新启动的 $d$ 枚盘比 $F$ 全部大，而且在该块结束时都不在 $c$ 上。在第 $m+1$ 块它们也不可能进入 $c$，因为这同样要求 $F$ 整塔换柱。因此这 $d$ 枚盘在第 $m$ 块已全部到达 $p$。

若 $i=0$，则 $d=7$ 已超过三柱转移上限。若 $i>0$，在这 $d$ 枚的至少 $2^d-1$ 个柱对段之间，活动的 $i$ 枚整塔换柱，最小者至少走
$$
 \min(i,2)+(2^d-2)g(i)
$$
步，首项计到第一段开始。$(d,i)=(5,3)$ 时这已超过 63。$(d,i)=(5,2),(6,1)$ 时该数为 62、63。末段结束时 $i$ 枚齐聚在异于 $p,c$ 的柱上。其后它们必须全部去 $p$ 或 $c$。若 $i=1$，这一步已导致超限。若 $i=2$，在第 $m$ 块去 $p$ 的盘或在下一块去 $c$ 的盘，未必全组同去一根柱，故还须核对 $i=2$ 分开的情形。若两枚分开，小者至少再动一次，大者也须再动一次。若小者总共只走 63 步，它只能在第 $m$ 块去 $p$，大者在第 $m+1$ 块去 $c$。反之若大者先去 $p$，小者须先让开，待下一块才能去 $c$，至少还须两步。

记大者进入 $c$ 时必须让开的较小 $F$ 盘有 $h$ 枚。它们从 $c$ 出发，在大者进入时齐聚到另一根活动柱，再回到 $c$。故 $2g(h)\le63$，有 $h\le5$。当 $t=11$ 且 $h=5$，$F$ 的最小盘在前三块已经走至少 32 步，此后又付 32 步，矛盾。因此总有 $t-h\ge7$。

在第 $m$ 块的 $d$ 枚首个动作前，两枚活动盘中小者至多走了两步。其余 $t-h$ 枚 $F$ 全比它大，已完成从 $A$ 到 $c$ 的整塔转移。它的第一次移动之前这些盘不能动，之后它所占的柱始终不得用于这批盘。按该小盘的两次移动切分，此后先禁它第一次落脚的柱，再禁第二次落脚的柱。第一柱不为 $A$，第二柱不为 $c$，因为在 $d$ 枚开始移动时该小盘处于活动组，停在 $c$ 以外。两块可以为空。故 $t-h$ 枚的转移与 $T_2\le6$ 矛盾。两枚活动盘若不分开，则要在某一块内整塔转移，最小者同样至少再走两步。两个上限均不能在紧接的下一块增加，证毕。

#### 5. 九块和十一块整塔

有 $T_9\le18,\ T_{11}\le19$。分别反设用 $2m+1$ 块转移 $s+1$ 盘，其中 $(m,s)=(4,18),(5,19)$。最大盘全在正中块移动，因为首末各 $m$ 块从相应整塔出发至多启动 $s$ 枚。设正中块冻结 $t$ 枚。它们在首末各 $m$ 块分别转移一次。四块转移 12 枚时最小盘至少走 32 步，故 $m=4$ 时 $t\le11$。$m=5$ 时 $t\le12$。两种情形下正中块的活动盘数 $e=s+1-t$ 都至少为八。

正向在正中块一定还有除最大盘以外的盘首次启动，否则首 $m$ 块已启动 $s$ 枚，违反第 4 节。倒放也如此。故最大两枚只能在正中块移动，并在三柱上完成整塔转移。至少三个柱对段之间，活动的 $e-2\ge6$ 枚小盘至少做两次三柱整塔转移，最小者至少走 64 步，矛盾。

### A76. 多块节省与新盘取等例

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/block-bounds.md)。以下仍使用 $\Delta=L-64r+1344$。

#### 1. 盘数限制

每盘至多走 63 步。记非尾块数 $m=b+1$，沿用[分块上界](research/next64/blocks.md)及[五块整塔补证](research/next64/tower-five.md)的 $A_m,T_m$。$E$ 为最终落在 $z$ 的一组，$S$ 为最终落在 $y$ 的一组。

| $b$ | $A_m$ 上限 | $T_m$ 上限 | $r$ 上限 |
|---:|---:|---:|---:|
| 2 | 13 | 11 | 17 |
| 3 | 18 | 12 | 18 |
| 4 | 19 | 12 | 19 |
| 5 | 20 | 13 | 20 |
| 6 | 21 | 17 | 24 |
| 7 | 25 | 18 | 25 |
| 8 | 26 | 18 | 26 |
| 9 | 27 | 19 | 27 |
| 10 | 28 | 19 | 28 |
| 11 | 29 | 20 | 29 |
| 12 | 30 | 21 | 30 |
| 13 | 31 | 21 | 31 |

前两列上限直接用所引两稿，缺项顺次用 $A_m\le\max(A_{m-1}+1,T_{m-1}+8)$ 以及 $T_m\le A_{\lceil m/2\rceil}$。通常用 $r\le\max(A_m,T_m+7)$。$b=2$ 用分块稿第 5 节。还须说明 $b=3$ 时 $r=19$ 不可能。若有，尾块必有盘首次启动，$|S|=12,\ |E|=7$。由分块稿式 (2)，$E$ 中至少三枚在非尾块已启动，故前四块至少启动 15 枚。而 $S$ 在第四块已完成整塔转移，仍由式 (2)，其全部盘必须在前三块启动。第四块至多再启动一枚，否则在两枚新启动盘的首动之间要让全部 $S$ 在三柱上整塔换柱。故前四块至多启动 $13+1=14$ 枚，矛盾。

#### 2. 任意虚拟盘数下的短块节省

这里把[单个短块的构造](research/next64/height-saving.md)推广到若干连续块。相邻两块共同使用一次小塔转移，须核对这处的移动顺序。

以 $\Phi_4(d)$ 表示四柱整塔构造费用。记非尾块依次漏用 $w_i$，尾块漏用 $y$。在[基本插入法](research/next/virtual-six.md)中，插入 $d$ 枚最小盘，每个非尾块及尾块之前把它们转到该块漏用的柱，总预算为 $(b+2)\Phi_4(d)$。

选连续 $a$ 个非尾块，长度合计 $\lambda$。算上紧随其后的一次虚拟转移，共有 $a+1$ 次转移可改用以下构造。任取 $1\le u\le d$，记
$$
 J_{d,u}(a,\lambda)
 =(a+1)\bigl(\Phi_4(d)-\Phi_4(d-u)\bigr)
       -(\lambda+1)(2^u-1).
$$
这组至少可以节省 $\max(0,\max_u J_{d,u})$ 步。

**构造。** 把最小的 $d-u$ 枚当作小塔，虚拟盘中最大的 $u$ 枚当作大塔。小塔仍依次停在每一块的漏用柱 $w_i$。本块中每一个新盘动作有两根空闲柱，除 $w_i$ 外的另一根记为 $f$。在每步前将大塔转到该步的 $f$，用小塔以外的三根柱，至多 $2^u-1$ 步。

第一步之前先把小塔移到 $w_i$，再转大塔。若从组内一块跨到下一块，先将大塔转到下一步所需的 $f$，然后把小塔转往下一块的漏用柱。原因是下一块首步与前一块合用四柱，必用当前的 $w_i$，故新的 $f$ 不会等于 $w_i$。最后把大塔转到组后预定的停柱，再将小塔叠上。该停柱不同于最后一个 $w_i$，因为下一块首步用 $w_i$；若下一块是尾块，末个非尾块含有 $y$ 的末次使用，故 $y\ne w_i$。小塔共用至多 $a+1$ 次四柱转移，大塔至多 $\lambda+1$ 次三柱转移。减去费用即得所述节省。此构造用于 $b\ge1$ 的非空块。

若有多组，选组之间至少留一个非尾块即可相加，记节省总和为 $J$。同一虚拟转移的费用只能扣减一次。由四柱疏散下界得到
$$
 \Delta\ \ge\ 64d-(b+2)\Phi_4(d)+32(27-r-d)_+ + J .
$$
例如只有一个长度 $\ell$ 的块时，以下各行取所列各项和零的最大值。

| $d$ | 可保证的节省 |
|---:|---|
| 3 | $3-\ell$ |
| 6 | $7-\ell,\quad13-3\ell$ |
| 10 | $15-\ell,\quad29-3\ell,\quad41-7\ell,\quad49-15\ell$ |
| 15 | $31-\ell,\quad61-3\ell,\quad89-7\ell,\quad113-15\ell,\quad129-31\ell$ |

所以当 $d=10$ 的基本界只留出至多 $q$ 步余量时，每个非尾块至少长 $15-q$。更一般地，任取 $h$ 个互不相邻的非尾块，其长度和至少为 $15h-q$。$d=6,3$ 时将 15 改为 7、3。这些约束能与旧盘的[长块计数](research/next32/four-64.md)配合，不需要假定实际路径采用递归整塔算法。

#### 3. 可复核的费用范围

表中下界是 $d=10,6,3$ 之一的基本界。上界来自合法投影实例，针对满足本稿条件的四柱路径所能达到的 $\min\Delta$，并允许 $r$ 变化。块长按覆盖完成动作归入下一块，最后一项是尾块。

| $b$ | 下界 | 实例 $\Delta$ | $r$ | $L$ | 单盘最高次数 | 实际块长 |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 444 | 444 | 17 | 188 | 32 | 32,62,31,63 |
| 4 | 346 | 402 | 18 | 210 | 40 | 64,62,7,7,7,63 |
| 6 | 248 | 248 | 21 | 248 | 32 | 15,31,15,63,15,31,15,63 |
| 8 | 214 | 230 | 22 | 294 | 52 | 31,31,31,63,31,31,3,7,3,63 |
| 10 | 180 | 196 | 23 | 324 | 48 | 32,62,31,63,8,14,7,15,8,14,7,63 |
| 12 | 146 | 170 | 24 | 362 | 56 | 64,62,7,7,8,62,8,14,7,31,8,14,7,63 |
| 14 | 112 | 112 | 24 | 304 | 32 | 8,14,7,31,8,14,8,62,8,14,7,31,8,14,7,63 |
| 16 | 102 | 106 | 25 | 362 | 60 | 16,14,15,31,16,14,16,62,16,14,15,31,16,14,4,2,3,63 |

其中 $b=16$ 的下界取 $d=3$。$b=2,6,14$ 时下界取等，$b=2$ 时对 $d=10,15$ 两种基本界均取等，故每个非尾块必长至少 31。$b=6$ 时每块至少 15，$b=14$ 时每块至少 7。更多取等情形见[大覆盖稿](research/next64/high-obstruction.md)。

在仓库根目录运行 [核验脚本](research/next64/check_block_examples.py)。它沿用大覆盖稿的转移规则，先移最小的 $r-6$ 枚，再转移最大六枚。整数叶子 $v$ 表示直接三柱转移 $v$ 枚，三元组 $(v,l,r')$ 表示暂存上部，三柱转移下部 $v$ 枚，再复原上部。其中暂存和复原使用的子树分别为 $l,r'$。程序逐步重放所有路径并重新计算实际分块。

### A77. 同时跟踪永久底段与再也不能进入的外盘

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent.md)。核验程序 [check_persistent.cjs](research/next64/check_persistent.cjs) 分别用 253 组参数排除九次以上覆盖的候选最小反例。

#### 1. 结论和记号

沿用 [85 盘稿](research/next64/五柱85盘.md)的第一永久底盘切分 $H$，此时允许柱 $x$ 上刚固定的底盘为 $D_*$。设 $H$ 后 $k$ 枚旧盘与 $r$ 枚新盘的费用分别为 $Q,L$。设 $\Delta=L-64r+1344$。本文证明
$$
 32k-1249\le Q+\Delta
 \tag{1}
$$
对下列参数均成立。

| 完整覆盖数 $b$ | $k+r$ 上限 $M$ | 对应整塔盘数上限 |
|---|---:|---:|
| 9 至 11 | 89 | 91 |
| 12 至 14 | 90 | 92 |
| 至少 15 | 92 | 94 |

覆盖次数从新盘首步数到两根允许外柱较早末用的当步。记 $t_0$ 为新盘首步刚结束时，$t_j$ 为第 $j$ 次覆盖完成动作刚结束时，每个完成动作兼作下一次扫描的首步。最后还有从 $t_b$ 到终点的区间。由[按盘数递推第 1、2 节](research/next64/height.md)，区间两端各只能有两根外柱可放旧盘。本文使用以下费用函数。
$$
\begin{aligned}
 V(n)&=\max(n,2n-3,4n-21,8n-97,16n-369,32n-1249),\\
 E(0)&=0,\qquad E(n)=V(n-1)+1\quad(n>0),\\
 X(n)&=V(\lfloor n/2\rfloor)+V(\lceil n/2\rceil),\\
 J(0)&=0,\qquad J(n)=\left\lceil(\Phi_4(n+2)-1)/4\right\rceil\quad(n>0).
\end{aligned}
$$
$E$ 用于一堆全部启动，$X$ 用于同一端的两堆外盘，按实际盘数各取疏散下界再用 $V$ 的凸性。$J$ 用于整个区间都在四柱上的盘。其依据是 [Grosu 引理 12 和 16](https://arxiv.org/pdf/1508.04272)，两端柱集相交时每枚都移动过的条件及最终区间的截断见上述第 1 节。$\Phi_4$ 为四柱整塔最少步数。$C$ 为[三目标分配](research/next64/height-split.md)中目标含起柱时的 $C_5$ 上界。

#### 2. 旧盘和覆盖次数可分别截断

先取 $m=\min(k,M-17)$ 枚旧盘，计它们在 $H$ 以后的费用为 $Q_m$。令
$$
 \rho=\min(27,M-m),\qquad K=M-\rho,\qquad
 \delta=\Delta-32(k-m).
$$
则 $17\le\rho\le27$，$m\le K$。对 $0\le e\le10$，写
$$
 A(e,j)=64e-j\Phi_4(e)+32(27-e-\rho)_+ .
$$
如[按剩余盘数截断](research/next64/height-mix.md)，
$$
 32(27-e-r)_+\ge32(27-e-\rho)_++32(k-m).
$$
当 $k=m$ 且 $\rho=27$ 时右端为零，$\rho<27$ 时用 $r\le\rho$。当 $k>m$ 时 $\rho=17$，用 $r\le17-(k-m)$。所以常规插入给 $\delta\ge A(e,b+2)$。若在 $t_i$ 后有 $e$ 枚一直不在 $x$ 上，$i\ge1$，将这些盘接入新盘投影，由[后段并盘公式](research/next64/splice.md)得它们在 $t_i$ 后的费用 $q_e$ 满足
$$
 q_e+\delta\ge A(e,i+1).
 \tag{2}
$$

对一档 $a\le b\le c$，只递推至 $t_a$。$9\le b\le29$ 时取 $a=c=b$，另两档为 $[30,36]$、$[37,\infty)$。令
$$
 B=\max_{0\le e\le10}A(e,c+2)
$$
在无上限时只取 $B=32(27-\rho)_+$。总有 $\delta\ge B$。若 $b>a$，末次观察 $t_a$ 之后至少还有一个覆盖区间，本文只用其下界，且所有「以后不动」与「以后不再使用」的条件始终考察到真实终点。

反设 (1) 不成立，则
$$
 Q_m+32(K-m)+\delta-B\le U:=32K-1249-B-1.
 \tag{3}
$$
因为 $Q_m\le Q$，且 $\delta=\Delta-32(k-m)$。以下给所有前段费用统一加 $32(K-m)$，同时给 $x$ 的永久底段高度加 $K-m$。这只是记账。前段用到永久底段的每一项都只出现一次 $V(v)$，改为 $V(v+K-m)$ 最多增加 $32(K-m)$。所有移动组、外盘组和塔顶分配的数量均不变。因此同一组 $K,\rho$ 的核验同时适用于 $m<K$，无需假定额外盘确实在 $H$ 时移动过。

#### 3. 盘组随时间只能单向变化

在 $t_i$ 时，按此后直至终点的真实行为将所选盘分四组。

- $h$ 为已永久停在 $x$ 的枚数，计入第 2 节的高度修正。若真实永久组非空，记其中最小者为 $f$，否则置 $f=D_*$。
- $p$ 枚在 $x$ 上且以后还会动。它们在永久底段以上，全比 $f$ 小。
- $d$ 枚在外柱且大于 $f$。它们以后无法进入 $x$。
- $w$ 枚在外柱且小于 $f$。

故 $h+d+p+w=K$。永久底段只会增加，增加时 $f$ 只会变小，以前的 $d$ 枚仍在外柱且大于新的 $f$。所以 $h,d$ 均不减。若 $h$ 不变，$f$ 不变，且所有大于 $f$ 的所选盘中，在 $x$ 的那些本就永久静止，故 $d$ 也不变。

设 $S_i(u)$ 是 $u$ 枚旧盘在 $t_i$ 全在外柱时，自 $H$ 到这里的费用下界。采用[按盘数递推式 (2)、(3)](research/next64/height.md)的放宽。令 $S_0=0$，对 $0\le g\le n,\ 0\le y\le n-g$，置 $t=n-g-y$，
$$
\begin{aligned}
 D(g)&=\max(E(g),V(g+2)-3),\\
 P&=\max\left\{V(g)+S_i(n-g),
     \max_{0\le l\le y}(V(g+l)-C(g+l)+S_i(n-g-l))\right\},\\
 S_{i+1}(n)&=\min_{g,y}\{P+\max(X(n),D(g)+
      \max(X(n-g),J(t)+X(y),J(t)+2y))\}.
\end{aligned}
$$
这里 $g$ 枚从 $x$ 去外柱，$y$ 枚从外柱经 $x$ 又回到外柱，其余 $t$ 枚未使用 $x$。前段省去不加外柱限制的下界，区间费用只保留外柱分别疏散、四柱费用和至少两步这三种计数。$g$ 枚的 $D(g)$ 来自五柱塔底补两枚的构造。

令 $P_i$ 为从 $H$ 到当前观察的所选费用加 $32(K-m)$。以状态 $(h,d,p)$ 存下界 $u\le P_i$，$w=K-h-d-p$。在上一层给出的下界之外，还逐项取大
$$
\begin{aligned}
 &V(h+p)+S_i(w+d),\\
 &V(h+p+l)-C(p+l)+S_i(w+d-l) \qquad(0\le l\le w),\\
 &V(h)+S_i(d)+X(w)\qquad(i>0).
\end{aligned} \tag{4}
$$
第一项倒放 $x$ 的盘。第二项从 $x$ 整塔出发，只将顶部 $p+l$ 枚按观察位置摆好，其中 $l$ 枚任选自比 $f$ 小的外盘。它们也小于 $D_*$，倒放至 $H$ 完成疏散。第三项只倒放永久底段，其余两组分别使用外盘递推及最近一个区间的倒向疏散。各项内部的盘组两两不交。

#### 4. 剩余费用及相邻转移

从 $t_i$ 起至少还有 $v=a+1-i$ 个区间。对 $d$ 枚以后都在外的盘，令
$$
 Z_i(d)=\max\left\{vJ(d),\
 \max_{1\le e\le\min(d,10)}
 \big(vJ(d-e)+A(e,i+1)-B\big)\right\}.
$$
$i=0$ 时不取第二项。这是上述 $d$ 枚的全部后段费用加 $\delta-B$ 的下界。第一项用 $\delta\ge B$，第二项用 (2) 以及剩余 $d-e$ 枚每个区间的四柱费用。$p$ 枚以后都会移动，$w$ 枚在下一段完成疏散，故
$$
 u+Z_i(d)+E(p)+X(w)>U \ \Longrightarrow\ \text{该状态不可能出现}.
 \tag{5}
$$
若 $V(h)+S_i(d)+Z_i(d)>U$，则只将永久底段和 $d$ 枚外盘的前段费用相加就能排除该状态。式 (5) 只用于删状态，不把 $\delta-B$ 存入下一层。各时刻可以分别使用它而不会重复计费。

设下一个观察状态为 $(h',d',p')$。下列转移下界均只计真实旧盘费用。

**高度不变。** 此时 $d'=d$。令 $w'=K-h-d-p'$，区间费用至少为
$$
 \max\{X(w+d),X(w'+d),
 J(d)+X(w)+E((p-p')_+),\
 J(d)+X(w')+E((p'-p)_+)\}.
$$
前两项用全部外盘。第三项中，原 $p$ 枚至多有 $p'$ 枚仍在 $x$，至少 $(p-p')_+$ 枚动过，另两组是原来的 $w,d$。第四项倒向计数。

**高度增加。** 写 $z=h'-h+p'$，$o=K-h'-p'$。在本段第一枚新的永久盘落到 $x$ 之前，原来的 $p$ 枚已经全离开。若还有一枚未离开，新的永久盘将把它压住，矛盾。这时 $x$ 上的所选盘恰是原永久底段，因为其余留下者也会被永久压住。倒放从右端至此，$z$ 枚全部要离开。两段费用不重叠，且都不涉及原来的 $d$ 枚。因而可以分别使用下列三个前段下界。
$$
\begin{aligned}
 &u+E(p)+\max(X(w+d),J(d)+X(w)),\\
 &u+E(p)+J(d)+E(z),\\
 &u+E(z)+\max(X(o),J(d)+X(o-d)).
\end{aligned}
$$
第一行用左端分组，第三行用右端分组，第二行用中间时刻。程序固定 $h,d$ 后分别对三行的 $p$ 取最小，再取三者最大。这只会降低下界。若第二行的最小值已超过 $U$，或再加 $(v-1)J(d')$ 后超过 $U$，可跳过这项转移。

对每个新状态取所有进入方式的下界最小值，再使用 (4)、(5)。初层每个状态的初始下界取零。归纳可见在反设下每个真实状态都能保留到所在层。最后一层若遍历完仍没有状态可保留，就排除了 (3) 的全部可能路径。

#### 5. 整数核验

先运行 **python -B research/next64/check_height_split.py**，再运行 **node research/next64/check_persistent.cjs**。前者核对四柱小图和三目标分配。后者检查四柱整塔费用的逐项差，使用整数动态规划，输出观察范围、$M$、各组最晚清空的层号和累计保留状态数。数组中 $10^9$ 表示不可达，所有可行预算均小于 3000。分配构造中略去需三柱转移至少 30 枚的高成本候选，其余费用逐项核查。所有涉及的整数在精确表示范围内。

23 档各有 11 个 $\rho$ 值，共 253 组。各档最晚清空层如下，均不超过各自的 $a$。

| $b$ | 最晚清空层号，从 0 开始 |
|---|---|
| 9 至 14 | 9, 10, 11, 12, 13, 14 |
| 15 至 22 | 15, 15, 16, 16, 16, 17, 17, 18 |
| 23 至 29 | 18, 19, 20, 21, 22, 23, 24 |
| 30 至 36 | 26 |
| 至少 37 | 37 |

因此 (1) 在所列范围内成立。$\square$

### A78. 五柱整塔至 89 盘合并证明

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱至89盘.md)。[整套复核](research/check/verify_89.py)直接从 84 盘起步，不把 A61、A68 的个别点当作归纳前提。

#### 1. 结论

令 $d_5(N)$ 为五柱整塔最少步数。候选结论为
$$
 d_5(N)=128N-7937\qquad (84\le N\le89).
$$

| 整塔盘数 $N$ | 84 | 85 | 86 | 87 | 88 | 89 |
|---|---:|---:|---:|---:|---:|---:|
| 疏散最少步数 $V_5(N-1)$ | 1407 | 1471 | 1535 | 1599 | 1663 | 1727 |
| 整塔最少步数 $d_5(N)$ | 2815 | 2943 | 3071 | 3199 | 3327 | 3455 |

把 $n$ 盘从起柱 $A$ 疏散到指定三根允许柱，最少步数记为 $V_5(n)$。整塔最大盘首动前和末动后分别给一次疏散，反过来可以先疏散、再移动最大盘、交换两根禁柱后倒放。因此
$$
 d_5(n+1)=2V_5(n)+1.
$$

#### 2. 新斜率的归纳目标

前稿已给全局下界 $V_5(n)\ge32n-1249$。设
$$
 V_5(n)\ge64n-3905
 \tag{1}
$$
在 $n\le88$ 中有反例，取盘数最少者及其一条最短路径。由两条直线在 $n=83$ 相交，$84\le n\le88$。每盘至多走 63 步，否则删去这一盘就得到更小反例。

终态非空允许柱的底盘中，取最早完成最后一次移动的盘，记为 $D_*$，该步为 $H:u_0\to x$。截至该步已经启动的盘必是最小的某 $k+1$ 枚，除 $D_*$ 外其余 $k$ 枚为旧盘。没有启动的 $r$ 枚为新盘，故 $k+r=n-1\le87$。在 $H$ 后，新盘都比 $D_*$ 大，不能再用 $x$，因而构成四柱疏散。$H$ 以前含该步的路径长度为 $P$，以后旧盘、新盘的费用分别为 $Q,L$。第 $k+1$ 枚盘首动前，较小 $k$ 枚已完成一次疏散，故
$$
 P\ge1+V_5(k)\ge1+\max(32k-1249,64k-3905).
$$
记 $\Delta=L-64r+1344$。若能证
$$
 Q+\Delta\ge32k-1249,
 \tag{2}
$$
则 $P+Q+L\ge 64k+64r-3841=64n-3905$。零次或一次覆盖还允许把 $H$ 时回到 $A$ 的旧盘数从前段另计，这时直接使用相应分支的总费用结论。

#### 3. 穷尽覆盖次数

将另两根允许柱记为 $y,z$，$y$ 是新盘较早末用者。未使用视为在 $H$ 末用。从首个新盘动作起扫描至 $y$ 末用当步。每次用齐四根外柱 $A,B,y,z$ 就记一次覆盖，并把完成动作同时作为下一次扫描的首步。没有动作时覆盖数取零。记总数为 $b$。

| $b$ | 数学论证 | 已足够的条件 |
|---|---|---|
| 0 | [尾段补盘和静止盘递推](research/next64/zero.md) | 最少盘数反例，不限制 $n$ |
| 1 | [一次覆盖的两块拼接与费用](research/next64/one.md) | 最少盘数反例，不限制 $n$ |
| 2 | [三柱块容量](research/next64/blocks.md)及[两次覆盖的长度和旧盘证书](research/next64/two.md) | $n\le91$ |
| 3 至 8 | [盘数递推](research/next64/height.md)、[向后移动观察](research/next64/height-long.md)、[比较不同的虚拟盘数](research/next64/height-mix.md) | $k+r\le87$ |
| 9 及以上 | [永久底段和外盘的递推](research/next64/persistent.md) | $k+r\le89$ |

前两行排除相应的最小反例。第三行把旧盘的正贡献截至十五步，逐个长度分档核验费用。最后两行直接给 (2)。其共同输入为[三目标分配上界](research/next64/height-split.md)、[后段并盘](research/next64/splice.md)与[短块节省](research/next64/height-saving.md)。四柱费用使用 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及 [Grosu 引理 12、16](https://arxiv.org/pdf/1508.04272)。各行的覆盖范围都包括本文的 $n,k+r$，故不存在反例。

#### 4. 整塔构造与未证区间

对于 $83\le n\le119$，取 $a=\max(56,n-35)$，$v=n-a$。先在五柱将最小 $a$ 枚转移到一根允许柱，再在其余四柱疏散 $v$ 枚。此处 $56\le a\le84$，$27\le v\le35$。已知构造的总费用为
$$
 (64a-2561)+(64v-1344)=64n-3905.
$$
结合 (1) 即得表中全部等式。$\square$

这个构造对整塔 120 盘给出 7423 步上界。89 盘以后，本文的分支范围还不齐全，构造本身不能给出最少步数。

#### 5. 如何复核

仓库根目录运行 **python -B research/check/verify_89.py**，需 Python 3 和 Node.js，不要开启 Python 的优化模式。该[总核验程序](research/check/verify_89.py)依次运行至 84 盘的核验、分支用到的整数计算和构造公式检查。三目标分配用四柱小图广度优先搜索，低覆盖部分用路径权重或状态递推，九次以上部分按 253 组参数计算。程序不遍历整个五柱汉诺塔图。路径切分、投影条件、分组下界和递推为何覆盖所有合法路径，均依赖上述数学证明。

### A79. 五柱一般斜率的高覆盖排除

这是我的推断，不是文献里的原话。假定已证明到斜率 $s=2^a$。对于充分大的 $a$，下一斜率的最少盘数反例必须满足 $b<s\,2^{-a^{1/4}}$。详见[独立稿](research/general/五柱高覆盖的渐近排除.md)。

#### 1. 归约

令 $\Phi_p(n)$ 为 Frame–Stewart 整塔构造步数，$\Phi_p(0)=0$。对 $p=4,5$ 设
$$
 B_4(t)=\binom{t+1}2,\qquad B_5(t)=\binom{t+2}3.
$$
在 $B_p(t)<n\le B_p(t+1)$ 时，$\Phi_p(n)-\Phi_p(n-1)=2^t$。写
$$
 W_p(n)=(\Phi_p(n+1)-1)/2 .
$$
四柱定理给 $V_4=W_4$，其中 $V_p$ 是从整塔出发清空起柱和另一指定柱的最短疏散步数。五柱暂用 $W_5$ 表示候选值。

置 $K=B_5(a+2)-1$，$R=B_4(a+2)-1$，
$$
 C=sK-W_5(K),\qquad D=2sR-W_4(R).
$$
$K$ 是 $W_5$ 的斜率 $s$ 与 $2s$ 交点，$R$ 是 $W_4$ 的同一交点。由差分表可得 $W_5(K)=D+2s-1$。具体地，$a=0$ 时两边为 3。从 $a$ 到 $a+1$，左边增加 $2s B_4(a+3)$，右边因 $D$ 增加 $2s(B_4(a+3)-1)$ 而增加相同数目。因此下一条五柱下界为
$$
 V_5(n)\ge 2sn-C',\qquad C'=sK+C=2C+D+2s-1 .
$$
归纳假设给出 $V_5(n)\ge sn-C$ 对所有 $n$ 成立，且 $V_5(n)\ge W_5(n)$ 对 $0\le n\le K$ 成立。

沿用[切分证明](research/audit84/high.md)。第一根允许柱 $x$ 的终态底盘在 $H$ 由 $u_0$ 永久落位。除该盘外已有 $k$ 枚旧盘启动，余下 $r$ 枚新盘未启动，故 $n=k+1+r$。截至 $H$ 的费用至少为 $1+V_5(k)$。新盘在 $x$ 以外的四柱上完成疏散，费用为 $L$，写
$$
 \Delta=L-2sr+D\ge0 .
$$
取任意 $N=\min(k,K)$ 枚旧盘，令 $Q$ 为所取盘在 $H$ 以后的总费用。在最少盘数反例中必有
$$
 Q+\Delta<sN-C . \tag{2}
$$
否则，$k\le K$ 时用 $1+V_5(k)\ge1+sk-C$，$k>K$ 时由最小性用 $1+V_5(k)\ge1+2sk-C'$，分别加上 $Q+L$，均达到 $2sn-C'$。

计新盘在两根允许外柱中较早末用的一根末用之前及当步的完整覆盖数。一次覆盖指从初始新盘动作或上次完成动作起，四根外柱全部出现，完成动作兼作下一块首步。记各次完成动作刚结束的时刻为 $t_1,\ldots,t_b$，另令 $t_{b+1}$ 为终点。[虚拟盘插入](research/next64/五柱85盘.md)给出，对每个非负整数 $d$，
$$
 \Delta\ge2sd-(b+2)\Phi_4(d). \tag{3}
$$
在每个非尾块前和尾块前各转移一次 $d$ 枚虚拟小盘组成的塔，得 $r+d$ 枚的四柱疏散，再用 $V_4(r+d)\ge2s(r+d)-D$ 即得。若某块为空，仍可按此预算。

#### 2. 每个切点的外盘和余费

在 $t_i$ 处，所取旧盘只能在 $x$ 和两根空闲外柱，外盘总数为 $d_i$。从 $t_i$ 至终点的所取旧盘费用为 $F_i$，$F_{b+1}=0$。对 $p=4,5$ 写
$$
 f_p(d)= W_p(\lfloor d/2\rfloor)+W_p(\lceil d/2\rceil).
$$
由 $W_p$ 差分不减，这也是分为两组时组费之和的最小值。对 $1\le i\le b$ 有
$$
 F_i+\Delta<sd_i,\qquad F_i-F_{i+1}\ge f_5(d_i)\ge d_i\ge1 . \tag{4}
$$
第一式由 $x$ 上的 $N-d_i$ 枚盘倒放至 $H$ 并用 (2) 得到。它们均小于刚固定的底盘，故在 $H$ 避开 $x,u_0$。在下一覆盖完成前及当步，当前的每根空闲外柱都会被新盘使用，届时同时腾空另一柱。末段中若未再使用某根空闲外柱，它必为终点须清空的禁柱，因两根允许外柱都在 $t_b$ 或其后使用。故两组外盘分别能做一次五柱疏散，证明第二式。第一式和 $\Delta\ge0$ 排除 $d_i=0$。

#### 3. 任意区间的最低塔高估计

取 $1\le i<j\le b$，在 $[t_i,t_j]$ 的每步之后连同左端取 $x$ 上所选盘数的最小值 $h$。最低时刻记作 $t_*$。底部 $h$ 枚在整个区间静止，否则某次移去其中一枚后塔高低于 $h$。取这 $h$ 枚中最小者为 $d_*$，若 $h=0$ 则取 $H$ 固定的底盘。

除去静止组，其余盘中比 $d_*$ 小的记作 $Z$，比 $d_*$ 大的记作 $G$。记 $z=|Z|,g=|G|$，则 $N=h+z+g$。$G$ 全程不能用 $x$，故 $g\le\min(d_i,d_j)$。令 $U$ 为把 $x$ 上的 $z$ 盘整塔分配成 $Z$ 在 $t_i$ 的真实位置的任一构造上界。写
$$
 E(0)=0,\qquad E(v)=1+W_5(v-1)=\frac{\Phi_5(v)+1}{2}\quad(v\ge1).
$$
则有
$$
\begin{aligned}
 Q\ \ge\ &s(N-g)-C-U\\
 &+E(z+g-d_i)+E(z+g-d_j)\\
 &+(j-i)f_4(g)+F_j . \tag{5}
\end{aligned}
$$

* 静止组与 $Z$ 可先合成一座 $x$ 上的整塔。只需分配顶上的 $z$ 枚，再沿真实路径倒放至 $H$，得到五柱疏散。投影中的盘均小于 $H$ 固定的底盘，故第一行是它们至 $t_i$ 的费用下界。
* 从 $t_i$ 至 $t_*$，原先位于 $x$ 的 $z+g-d_i$ 枚 $Z$ 盘必须全部离开。在其中最大者首动时其余者已经完成疏散，得到第一项 $E$。从 $t_j$ 倒放至 $t_*$ 得第二项。这两侧费用不重叠。
* $G$ 中各盘在每个 $t_v$ 只分布于两根空闲外柱。对 $i\le v<j$，两组分别在 $[t_v,t_{v+1}]$ 内疏散，且 $x$ 始终不可用，故至少付 $f_4(g)$。这批盘不在第二行。最后加上整个 $F_j$。

结合 (2)，在反例中必有
$$
 \Delta+(j-i)f_4(g)-sg+F_j
 < U-E(z+g-d_i)-E(z+g-d_j). \tag{6}
$$
这里可以把完全不用 $x$ 的 $G$ 组同虚拟盘插入直接比较。对正整数 $v$ 定义
$$
 J(v)=\max_{d\ge0,\ d\text{ 整数}}\{2sd-v\Phi_4(d)\}.
$$
由 (3)，$\Delta\ge J(b+2)$。对任何 $d\ge0$，有
$$
 2sd-2vW_4(d)=2s(d+1)-v\Phi_4(d+1)-2s+v\le J(v)-2s+v.
$$
分别取 $d=\lfloor g/2\rfloor,\lceil g/2\rceil$ 后平均，得 $sg-v f_4(g)\le J(v)-2s+v$。若 $v=j-i$，取 $d_v$ 为 $J(v)$ 的任意最大点。代入 $J(b+2)$ 时仍可取 $d_v$，从而
$$
 \Delta+(j-i)f_4(g)-sg
 \ge 2s-v-(b+2-v)\Phi_4(d_v). \tag{7}
$$
若 $v\ge s$，也可直接用 $f_4(g)\ge g$ 把本式左侧下界取为零。

#### 4. 五柱向三根目标柱的任意分配

给定 $z$ 枚盘从同一根柱出发，在五柱上分配到指定三根柱，允许起柱为任意一根。若 $B_5(t)<z\le B_5(t+1)$，则有构造上界
$$
 U\le\Phi_5(z)+O((t+1)\log(t+2)2^t) . \tag{8}
$$
常数独立于 $t$ 和目标分配。$z=0$ 时取 $U=0$。

先看四柱上相同的分配任务。把目标异于起柱的盘由大至小逐一处理。每次先把其上方整塔转到异于起柱与目的柱的临时柱，移该盘，再把暂存塔复原。已处理的盘都更大，不妨碍这些操作。因此 $m$ 盘的费用至多 $3m\Phi_4(m)$。

五柱任务中，$t<32$ 时用前段方法，有限范围可并入 (8) 的常数。$t\ge32$ 时先取标准分割 $z=l_0+m_0$，其中
$$
 B_5(t-1)\le l_0\le B_5(t),\quad B_4(t)\le m_0\le B_4(t+1),\quad
 \Phi_5(z)=2\Phi_5(l_0)+\Phi_4(m_0).
$$
区间由 $B_5(t)=B_5(t-1)+B_4(t)$ 得到。费用等式在两区间下端由各斜率的重数相加得到，余下增量无论加到哪边，每枚费用都为 $2^t$。

实际选较小的四柱子任务
$$
 h'=\lceil2\log_2(t+1)\rceil,\qquad m=B_4(t-h'),\qquad l=z-m .
$$
选一根异于起柱和三根目标的暂存柱，把最小 $l$ 枚整塔移至该柱。用余下四柱按第一段方法分配 $m$ 枚，最后递归分配暂存的 $l$ 枚。扣除分配 $l$ 枚时超出 $\Phi_5(l)$ 的递归误差，本层超出 $\Phi_5(z)$ 的费用至多
$$
\begin{aligned}
 2\Phi_5(l)+3m\Phi_4(m)-\Phi_5(z)
 &\le 2(m_0-m)2^t+3m\Phi_4(m)\\
 &=O((t+1)\log(t+2)2^t).
\end{aligned}
$$
第一项用 $m_0-m\le B_4(t+1)-B_4(t-h')=O(t\log t)$。第二项用 $m=O(t^2)$ 及
$\Phi_4(m)=\sum_{u=0}^{t-h'-1}(u+1)2^u\le t\,2^{t-h'}\le t\,2^t/(t+1)^2$。
每次递归盘数减少 $m\ge t^2/8$，因为 $t\ge32$ 时 $h'\le t/2$。斜率指数为 $t$ 的盘数区间长度仅 $\binom{t+2}2$，故每个指数至多遇到常数次。对各级误差用几何级数求和即得 (8)。

#### 5. 选取两端外盘数受控的区间

以下所有渐近估计均指 $a\to\infty$，常数独立于路径和盘数。令 $w=a^{1/4}$，或取任意满足 $w\to\infty,\ w^3\log a=o(a)$ 的正函数。置
$$
 m=\begin{cases}
 \lfloor s\,2^{-2w}\rfloor,&b<s,\\
 \lfloor s/32\rfloor,&b\ge s,
 \end{cases}\qquad
 M=2B_5(\lceil4w\rceil)+2=O(w^3).
$$
反设 $b\ge s2^{-w}$。此时 $b\ge 4m$，且 $m\to\infty$。

先证 $F_m<Ms$。在 (4) 中 $d_i\ge1+\lfloor F_i/s\rfloor$，故
$$
 \int_{F_{i+1}}^{F_i}\frac{du}{f_5(1+\lfloor u/s\rfloor)}
 \ge\frac{F_i-F_{i+1}}{f_5(d_i)}\ge1 .
$$
若 $F_m\ge Ms$，对 $i=1,\ldots,m-1$ 求和得
$$
 m-1\le s\sum_{d>M}\frac1{f_5(d)}=O(s\,2^{-4w}) .
$$
为验证尾和，按 $B_5(v)\le\lfloor d/2\rfloor<B_5(v+1)$ 分组。每组有 $O(v^2)$ 项，$\Phi_5(B_5(v))$ 单看前一斜率已有 $\binom{v+1}2 2^{v-1}$ 步，故 $f_5(d)\ge c v^2 2^v$，其中 $c>0$ 为绝对常数。对 $v\ge\lceil4w\rceil$ 相加即得所需估计。积分中超出 $K$ 的 $f_5$ 只是差分表定义的函数，没有使用该范围的五柱下界。由 $m$ 的定义得矛盾。

在 $[m,2m-1]$ 内必存在 $d_i\le M$ 的切点。否则由 (4) 有 $F_m\ge m f_5(M)>Ms$，因为 $f_5(M)\ge c 2^{4w}$。在 $[b-2m+1,b-m]$ 内也如此，选出 $d_j\le M$。这两个切点满足
$$
 j-i\ge b-4m,\qquad F_i<Ms,\qquad F_j\ge m . \tag{9}
$$
最后一式用 (4) 的逐段一步下界。

#### 6. 两次疏散抵消分配费

在所选区间应用第 3 节。$z=0$ 时 (6) 右侧为零。否则取 $B_5(t)<z\le B_5(t+1)$，有 $t\le a+1$。由 (8)、每个 $E$ 的下界以及 $\Phi_5$ 的差分上界，
$$
\begin{aligned}
 U-E(z+g-d_i)-E(z+g-d_j)
 &\le U-\Phi_5((z-M)_+)\\
 &\le O\left((M+(t+1)\log(t+2))2^t\right).
\end{aligned}
$$
当 $t\le a/2$ 时，此量为 $O((M+a\log a)2^{a/2})=o(s)$。若 $t>a/2$，则对充分大的 $a$ 有 $M<\binom{t+1}2=B_5(t)-B_5(t-1)$，故 $z-M>B_5(t-1)$。因为第一项 $E$ 的真实费用发生在 $t_i$ 以后，
$$
 c_1t^2 2^t\le E(z-M)\le F_i<Ms
$$
对某绝对常数 $c_1>0$ 成立，第一步仍只用整段斜率的重数。因此
$$
 (M+(t+1)\log(t+2))2^t
 =O\left(\left(\frac{M^2}{a^2}+\frac{M\log a}{a}\right)s\right)=o(s).
$$
这就证明 (6) 右端至多为 $o(s)$。

#### 7. 外盘疏散与虚拟盘的费用

令 $v=j-i$。

若 $b<s$，则 $v\ge b-4m\ge b/2\ge s2^{-w-1}$。取 $l=\lceil\log_2(2s/v)\rceil$，则 $d_v=B_4(l)$ 是 $J(v)$ 的一个最大点，因为在此之前每枚费用差分小于 $2s/v$，之后每枚费用差分至少为 $2s/v$。又 $l\le\lceil w+2\rceil$，故 $\Phi_4(d_v)\le l2^l=O((w+1)2^w)$。由 (7) 及 (9) 有
$$
 \Delta+v f_4(g)-sg
 \ge s-(4m+2)\Phi_4(d_v)\ge s-o(s).
$$

若 $b\ge s$，则 $v\ge 7s/8$。当 $v\ge s$ 时，(6) 左侧至少为 $F_j\ge m=\lfloor s/32\rfloor$。当 $7s/8\le v<s$ 时，$2<2s/v<4$，故可取 $d_v=B_4(2)=3$，$\Phi_4(3)=5$。由 (7)，(6) 左侧至少为 $s-5(4m+2)\ge3s/8-10$。

所有情形的左侧均与第 6 节的 $o(s)$ 上界矛盾。故 (1) 成立。$\square$

### A80. 五柱一般斜率中覆盖次数的统一常数界

这是我的推断，不是文献里的原话。假定到斜率 $s=2^a$ 的所有下界成立，$a$ 充分大。用 [Grosu 第 4 节的全动路径下界](https://arxiv.org/pdf/1508.04272#page=11)，下一斜率最少反例的覆盖数至多 1462。此结论无可直接套用至 120 盘的门槛。详见[独立稿](research/general/五柱覆盖次数的常数界.md)。

#### 1. 单取最便宜的区间

采用[前稿](research/general/五柱高覆盖的渐近排除.md)第 1 节记号。置 $K=B_5(a+2)-1$、$N=\min(k,K)$。任选 $N$ 枚旧盘，$Q$ 为它们在 $H$ 后的费用。在最少盘数反例中，
$$
 Q+\Delta<sN-C\le W_5(K)=s(a^2+3a+4)-1 . \tag{1}
$$
最后一项由差分表求和得到。反设沿着趋于无穷的 $a$ 有反例且 $b\ge1463$。由前稿的结论可取
$$
 b<s\,2^{-a^{1/4}} .
$$
记 $t_0$ 为新盘首步刚结束时，$t_1,\ldots,t_b$ 为各覆盖完成时，$t_{b+1}$ 为终点。取 $[t_i,t_{i+1}]$ 中所选盘费用最少的一个区间，费用记为 $T$。这些区间的旧盘动作互不重叠，故
$$
 T\le Q/(b+1). \tag{2}
$$
在所取区间照前稿第 3 节划分始终停在 $x$ 的底段、比该底段最小者小的活动组 $Z$、始终不能使用 $x$ 的大盘组 $G$。底段为空时仍以 $H$ 固定的底盘作分界。写 $z=|Z|,g=|G|$。

在本区间，$Z$ 与 $G$ 中的每一枚盘都至少动过一次。左端在 $x$ 者只有静止底段可以不动。左端在外柱者必须让开新盘，或在末区间离开终点必须清空的柱。此处同样适用于 $t_0$，因为第一次覆盖从新盘首步开始计数。

如前稿式 (5) 第一行，由合塔后倒放至 $H$ 得
$$
 Q\ge s(N-g)-C-U .
$$
这里 $U$ 是把 $z$ 盘整塔分配到所取区间左端实际三柱状态的构造费用上界。故由 (1) 必有
$$
 \Delta< sg+U . \tag{3}
$$

#### 2. 两种全部盘都移动的路径

记 $\Gamma(p,n)$ 为任意起终态间每盘至少移动一次的最短 $p$ 柱路径长度。由投影，$T\ge\Gamma(4,g)$ 及 $T\ge\Gamma(5,z)$。设
$$
 \lambda=\lfloor\log_2(b+2)\rfloor,\qquad u=a+1-\lambda,\qquad
 \theta=(b+2)2^{-\lambda}\in[1,2).
$$
有 $u\ge a^{1/4}-1$，故 $\log a=o(u)$。

**四柱组。** [Grosu 定理 5](https://arxiv.org/pdf/1508.04272#page=2)给 $\Gamma(4,g)\ge\Phi_4(g)/4$，小盘数 $g\le2$ 时也成立。若 $g>0$ 且 $B_4(l)<g\le B_4(l+1)$，则
$$
 2^l\le \Phi_4(g)\le4T\le O(a^2 2^u) .
$$
最后一项用 (1)、(2) 和 $\Delta\ge0$。于是 $l\le u+O(\log a)$，从而包括 $g=0$ 在内有
$$
 g\le(1/2+o(1))u^2 . \tag{4}
$$

**五柱组。** 对 $z>0$，写
$$
 z-1=B_5(m)+B_4(t)+r',\qquad 0\le t\le m,\qquad 0\le r'<t+1 .
$$
取 $m$ 为使 $B_5(m)\le z-1$ 的最大整数，再取 $t$ 为使 $B_4(t)\le z-1-B_5(m)$ 的最大整数即可。由 [Grosu 定理 3 证明中的较强断言](https://arxiv.org/pdf/1508.04272#page=11)，
$$
 \Gamma(5,z)\ge(m+t)2^{m-6} .
$$
这里用的是该证明直接对 $\Gamma$ 做归纳的断言。只引用整塔转移的下界不能代替它。另一方面
$$
\begin{aligned}
 \Phi_5(z)
 &=\Phi_5(B_5(m))+(B_4(t)+r'+1)2^m\\
 &=\left((m^2+t^2)/2+O(m+1)\right)2^m .
\end{aligned}
$$
由于 $m^2+t^2\le m(m+t)$，用[前稿第 4 节](research/general/五柱高覆盖的渐近排除.md)的任意三目标分配构造，
$$
 U\le\left(32m+O(\log(m+2))\right)\Gamma(5,z) .
$$
当 $m=0$ 时 $z=1$，可直接用一步并调大常数。$z=0$ 时取 $U=0$。因 $z\le K$ 使 $m\le a+1$，总有
$$
 U\le(32+o(1))\,a Q/(b+1). \tag{5}
$$

#### 3. 用虚拟盘的余量比较

在前稿式 (3) 中取 $d=B_4(u)$。由 $\Phi_4(B_4(u))=(u-1)2^u+1$ 得
$$
 \Delta\ge s u(u+1)-2s\theta(u-1)-(b+2)
       \ge (1-o(1))s u^2 .
$$
保留一次项，再用 (1)，可得
$$
 Q < s\big((2\lambda+2\theta)a + O(1+\lambda)\big).
 \tag{6}
$$
事实上把 $u=a+1-\lambda$ 代回，括号中除了一次项外还含 $-\lambda^2+3\lambda+2-2\theta\lambda+(b+1)/s$，故可用所示上界。

由 (3) 至 (5) 必有
$$
 (1/2-o(1))su^2\le(32+o(1))\,a Q/(b+1). \tag{7}
$$
若 $b$ 无界，取子列使其趋于无穷。当 $b\le2^{a/2}$ 时 $u\ge a/2-O(1)$，由 (6) 右侧除以 $su^2$ 后至多为 $O((1+\lambda)/(b+1))=o(1)$。当 $b>2^{a/2}$ 时，直接用 $Q=O(sa^2)$，所得比值为 $O(a^3/2^{a/2})=o(1)$。两种情形均与 (7) 矛盾。

所以可取子列使 $b$ 固定，此时 $u/a\to1$。由 (6)、(7) 取极限得
$$
 b+1\le128(\lambda+\theta). \tag{8}
$$
若 $\lambda=10$，则 $b+1\le1280+(b+2)/8$，即 $7b\le10234$，得 $b\le1462$。若 $\lambda\ge11$，则 $b+1\ge2^\lambda-1>128(\lambda+2)$，其中严格不等式在 $\lambda=11$ 成立且后续左端增量更大。$\lambda<10$ 时本来也有 $b<1024$。所以不存在所设反例列。$\square$

### A81. 三、四次覆盖到 $k+r\le90$

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-three.md)。在最小反例下使用每枚盘不超过 63 步。

#### 1. 盘组费用的加强

将高度递推稿第 2 节中的 $R$ 替换为
$$
R_1(a)=\min_{0\le j\le a}\max\{D(j)+2E(a-j),\ E(a)+a-j\}.
$$
左端在 $x$ 且本区间动过的 $a$ 枚盘中，设 $j$ 枚右端在外。第一项沿用原证明。若 $a>0$，至其中最大者首离 $x$ 为止，这 $a$ 枚已至少走了 $E(a)$ 步，并且此刻它们已全部离开 $x$。还需至少 $a-j$ 步把应当回到 $x$ 的盘移回去。$a=0$ 时两项均为零。以这一加强值重算原稿的 $F_j,S_j$。

#### 2. 向块内推进多步

从第 0 块开始编号，原观察 $t_j$ 为第 $j$ 块第一步刚结束。若只知道该块至少有 $d\ge3$ 步，则可以把观察移到第 $d-1$ 步刚结束。此处仍有至少两步在本块中（含所取动作），故直到 $t_{j+1}$ 仍形成完整覆盖。本节只移动编号 $j<b$ 的观察，末区间仍按原观察做并盘。

本块停柱以外的三根外柱称为活动柱。每步新盘动作在活动柱中留下唯一的空闲柱。相邻动作的这两根空闲柱不同，且各自在另一步被使用。记两处空闲柱上的所选旧盘数为 $i,f$。在两步之间，旧盘费用至少为
$$
\begin{aligned}
U(0)&=0,\qquad U(h)=2V(h-1)+1\quad(h\ge1),\\
\tau(i,f)&=\max\left\{i+f-1,\,
\min_{0\le h\le\min(i,f)}\max\left(
U(h)+V(i-h)+V(f-h),\
V(i)+V(f-h),\
V(f)+V(i-h)
\right)\right\}.
\end{aligned}
$$
证明与[零覆盖的相邻观察](research/next64/zero.md)相同。设两组交集有 $h$ 枚，它们从一根柱整塔转到另一根，至少用 $U(h)$ 步。两组各自的差集、整组都能沿相应方向投影成疏散。在不重复计盘的前提下相加得到内层三项。交集里至多一枚直达，因先直达的小盘会挡住后到的大盘，其余交集盘各至少走两步，得到 $i+f-1$。

固定所选盘数 $m$。设 $G_j(m)$ 是到本块第一步的费用下界，$G_0(m)=0$。以 $q_l(i)$ 表示到本块第 $l$ 步、该步空闲活动柱上有 $i$ 枚时的下界。置 $q_1(i)=G_j(m)$。算至 $l=d-1$，逐步使用
$$
\begin{aligned}
W_{j,l}(g,i)&=
\begin{cases}
V(i)+V(m-g-i),&j>0,\\
V(i),&j=0,\ l\ge2,\\
0,&j=0,\ l=1,
\end{cases}\\
P_l(i)&=\min_{0\le g\le m-i}\max\{q_l(i),V(g)+S_j(m-g),V(g)+W_{j,l}(g,i)\},\\
q_{l+1}(f)&=\min_{0\le i\le m}\{P_l(i)+\tau(i,f)\}.
\end{aligned}
$$
这里的 $g$ 是当前 $x$ 上的盘数。若 $j>0$，在 $t_j$ 及之前已用齐外柱，故两根空闲外柱的盘都可倒放疏散。第 0 块从第二步起至少能对空闲活动柱这样做。$S_j$ 对块内观察仍适用，因为原先的上一个覆盖区间延长后，外柱疏散条件仍在，四柱路径下界 $J$ 可在未延长的区间上使用，详见[长块稿第 2 节](research/next64/height-long.md)。

随后在第 $d-1$ 步切开。用[高度递推稿式 (2)](research/next64/height.md)计算 $p$，将其中的 $F_j(m)$ 换成 $G_j(m)$，其余符号不变。置
$$
\begin{aligned}
p'&=\max\{p,q_{d-1}(f),V(g)+V(f)\},\\
G_{j+1}(m)&=\min_{g,a,i,f}
\{p'+R_1(a)+\max(V(f)+V(m-g-f),J(t)+Y(i))\}.
\end{aligned}
$$
此处 $f$ 为第 $d-1$ 步的空闲活动柱盘数，$0\le f\le m-g$。$i$ 恢复为原稿中曾进入 $x$ 的外盘数。没有选取块长下界时保留原切点，用原稿的 $F$ 递推更新 $G$。

#### 3. 虚拟盘的节省和截断

若 $k\le70$，用[长块稿第 3 节](research/next64/height-long.md)给出的 $d=10,\ m=k$ 各项即可。核验时的 $32m-1249-T(m)\le B$ 与 $r$ 无关，因此这里不需要 $k+r\le87$。

以下 $k\ge71$。三次覆盖时取 $m=\min(k,75)$，$\rho=\max(15,r)$。四次覆盖时取 $m=\min(k,73)$，$\rho=90-m$。两者对任意 $0\le e\le10$ 均有
$$
32(27-e-r)_+\ge32(27-e-\rho)_++32(k-m).
$$
因为 $m=k$ 时有 $\rho\ge r$，而 $m<k$ 时有 $\rho\le17,\ r\le\rho-(k-m)$。

对常规插入的 $e$ 枚虚拟盘，长度至多 $d$ 的块可使用[短块构造](research/next64/height-saving.md)的 $S_e(d)$。将保证节省量记为 $s_0(e)$。末区间从 $t_b$ 起并盘时，只使用编号不超过 $b-2$ 的短块节省，记为 $s_1(e)$。按[多盘数稿](research/next64/height-mix.md)取
$$
A(e,j)=64e-j\Phi_4(e)+32(27-e-\rho)_+
+\begin{cases}
s_0(e),&j=b+2,\\
s_1(e),&j=b+1 .
\end{cases}
$$
令 $B=\max_{0\le e\le10} A(e,b+2)$。在末区间原观察处，使用第 1 节的 $R_1$，并将原稿的 $c$ 换成
$$
\max\left\{X(m-g)+B,\ J(t)+B+Y(i),\
\max_{1\le e\le\min(t,10)}\big[J(t-e)+A(e,b+1)+Y(i)\big]\right\}.
$$
内层无候选时忽略该项。这样算出的 $T_\rho(m)$ 为 $Q'+\Delta-32(k-m)$ 的下界，只须证明 $32m-1249-T_\rho(m)\le0$。

#### 4. 三次覆盖时的启动限制

共四个非尾块。令前三块长度为 $u,v,w$。称长度至多二的为短块，其余为长块。只看 $r\ge16$。前三块合计至少启动 $r-7$ 枚新盘。

若尾段没有新启动，则由第四块至多启动七枚即可。若尾段有新启动，按[三柱块稿式 (2)](research/next64/blocks.md)终落 $z$ 的最多七枚，故终落 $y$ 的有 $s\ge r-7\ge9$ 枚。它们在四个非尾块中已从 $A$ 整塔转至 $y$。第四块允许 $y$，所以这组盘都在该块三根活动柱中。若还有盘在此块新启动，仍由三柱块稿式 (2) 得 $s\le7$，矛盾。因此这 $s$ 枚在前三块已经全部启动。

于是三块不能都短。若 $r\ge17$，前三块至少启动十枚，还有如下限制。

1. 若 $u,v\le2$，则前两块启动至多四枚，第三块至少再启动六枚。设第三块停柱上冻结了 $a$ 枚已经启动的盘。因第三块要新启动，停柱异于 $A$。前两块总长至多四，不能完成三枚从 $A$ 到停柱的整塔转移，故 $a\le2$。第三块若新启动六枚，则已启动且在三根活动柱上的盘至多一枚，否则三柱块稿式 (1) 给 $2+31\cdot2=64$。若新启动七枚，则活动柱上不能有已启动盘，否则至少 $1+63=64$。合计均至多九枚，矛盾。
2. 若 $v,w\le2$，第二块至多再启动两枚。若启动两枚，则这两步之间没有别的动作可供本组其他新盘使用。两步都是从 $A$ 出发，且柱对不同，因此此前已启动的新盘只能停在该块未用柱。它们在第一块已完成三柱转移，至多六枚。若第二块只启动零或一枚，前两块合计也至多八枚。若第三块再启动至多一枚则总数至多九枚。若再启动两枚，同理前面启动的盘在前两块已整塔转至第三块未用柱。由三柱块稿的 $T_2\le6$，合计至多八枚，同样矛盾。
3. 若 $u,w\le2$ 且 $v\le3$，则合计步数至多七，不可能启动十枚。因此 $u,w\le2$ 时可用 $v\ge4$。

#### 5. 全部长度分类与结果

**三次覆盖。** $\rho=15$ 时不用块长或节省。$\rho=16,17,18,19$ 时逐项枚举前三块是长还是短，按第 4 节去掉不可能的组合。只要有短块，则在每个长块用下界三，若第 4 节第 3 项适用则把中块改为四。取 $s_0(e)=S_e(2)$，若前两块中有短块，取 $s_1(e)=S_e(2)$，否则取零。

若前三块都长，令 $l=\min(15,u,v)$。在前三块分别用长度下界 $(l,l,3)$。当 $l<15$ 时前两块中至少一块恰长 $l$，两种节省均用 $S_e(l)$。当 $l=15$ 时两种节省均取零。

**四次覆盖。** 前三块若全短，则选第 0 和第 2 块，两种节省都取 $2S_e(2)$，因转移预算不重叠。若长短均有，则任选其中一个长块，用其长度下界三，其余不移位，两种节省均用 $S_e(2)$。核验时三个长块位置分别计算。若全长，三块都用下界三，两种节省均取零。

在仓库根目录运行 `python -B research/next64/check_height_three.py`。[程序](research/next64/check_height_three.py)在 $b=3$ 时检查 $71\le m\le90-\rho$，在 $b=4$ 时用 $m=90-\rho$。按 $\rho$ 统计条件数和 $32m-1249-T_\rho(m)$ 的最大值如下。

| $b$ | $\rho$ | 条件数 | 最大值 |
|---:|---|---|---|
| 3 | 15, 16, 17, 18, 19 | 5, 76, 51, 34, 17 | $-6,-7,-1,0,-7$ |
| 4 | 17, 18, 19 | 5, 5, 5 | $-26,-5,0$ |

所有数值均不大于零，即得命题。$\square$

### A82. 以整个后缀从未使用固定柱的旧盘计费

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-tail.md)。五、六次覆盖至 $k+r\le90$，七、八次至 91，九至十四次至 92。

#### 1. 反例的预算

令 $m=\min(k,C-17),\ \rho=C-m$，取任意 $m$ 枚旧盘，费用记为 $Q'$，令
$$
\delta=\Delta-32(k-m),\qquad M=32m-1250.
$$
反设 $Q+\Delta<32k-1249$，由整数性有 $Q'+\delta\le M$。按[多盘数稿](research/next64/height-mix.md)式 (1)，若前 $c_0$ 块中有一块至多两步，则用单块节省 $s(e)=\sigma(e)$，不移动观察点。否则全部至少三步，用该稿的长块处理，移动这些块内的观察点，置 $s(e)=0$。记
$$
A(e,l)=64e-l\Phi_4(e)+32(27-e-\rho)_++s(e),\qquad
B=\max_{0\le e\le10}A(e,b+2).
$$
常规虚拟盘插入给 $\delta\ge B$。对于 $j\ge c_0+1$，若任意 $e\le10$ 枚旧盘自 $t_j$ 至终点从未在 $x$ 上，费用为 $q_e$，则
$$
q_e+\delta\ge A(e,j+1). \tag{1}
$$
这正是[后段并盘稿](research/next64/splice.md)对整个后缀的应用。短块若有，编号至多 $c_0-1\le j-2$，其节省没有使用并盘分配的预算。

从 $H$ 到各原观察 $t_j$ 的前段下界，短块档取 $F_j(m)$，长块档取 $G_j(m)$。沿用[长块稿第 2 节](research/next64/height-long.md)的定义。以下计算只处理 $j\ge c_0+1$ 的原区间，故每一段均未移位。

#### 2. 每段的候选和删除费用

对区间 $[t_j,t_{j+1}]$ 采用[高度递推稿第 3 节](research/next64/height.md)的 $g,a,i,t$。即左端 $g$ 枚在 $x$，其中 $a$ 枚动过，令 $h=g-a$。起初在外而后进入 $x$ 的有 $i$ 枚，整段从未用 $x$ 的有 $t=m-g-i$ 枚。$p$ 为该稿式 (2) 的前段下界，长块档用 $G_j(m)$ 替换其中的 $F_j(m)$，$S_j$ 始终取原值。

对 $0\le e\le\min(10,t)$ 置
$$
w_e=R(a)+\max\{X(m-g-e),J(t-e)+Y(i)\}. \tag{2}
$$
若从这段自始至终在外柱的盘中任意删去 $e$ 枚，其余盘在此段仍至少付 $w_e$。这是因为删除的盘只来自 $t$ 组，其余各组仍可用同一投影。特别地，$w_0$ 是本段全部所选旧盘的下界。一条候选记录 $p,g,h,t$ 和 $w_e$。

#### 3. 由前段预算强制整个后缀不用 $x$ 的盘数

假定已经选定从第 $j$ 段至末段的候选。记
$$
u=\min_{j\le l\le b}h_l,\qquad
v=\min_{j\le l\le b}t^{\rm out}_l ,
$$
其中 $t^{\rm out}_l$ 表示第 $l$ 段的 $t$，与时刻 $t_l$ 区分。第 $j$ 段左端 $x$ 上最底下的 $u$ 枚所选旧盘，在整个后缀都没有动过。事实上每段未动的盘是当段左端 $x$ 上的底段，交界时这 $u$ 枚仍为最底下的 $u$ 枚，逐段归纳即可。

设从 $t_j$ 开始直至终点从未用 $x$ 的所选盘共有 $d$ 枚。必有 $d\le v$。左端在外的 $m-g$ 枚中，余下 $m-g-d$ 枚都在后缀的某一时刻进入过 $x$。它们均比上述 $u$ 枚中的最小者小，若 $u=0$ 则均比 $H$ 时固定的底盘小。任取其中 $l$ 枚，把它们与 $x$ 上 $g$ 枚合并。由[三柱分配](research/next64/height-split.md)可保留底部的 $u$ 枚，只重排上方 $g-u+l$ 枚。即使真实的静止底段更高，也可以使用这一上界。因此若已有 $P$ 为从 $H$ 至 $t_j$ 的费用上限，必有
$$
V(g+l)+S_j(m-g-l)-C_5(g-u+l)\le P
\quad (0\le l\le m-g-d). \tag{3}
$$
逐一尝试 $l=1,\ldots,m-g$。若首次失败在 $l$，则
$$
d\ge m-g-l+1.
$$
若没有失败，保留 $d\ge0$。将这样推出的下限记为 $d_0$。当 $j=b$ 时直接用 $d_0=t$。若 $d_0>v$，该候选不可能发生。

每个 $1\le e\le\min(10,d_0)$ 都对应整段后缀共同的一批 $e$ 枚盘。用式 (1) 处理这批盘，再将各段的式 (2) 相加，得到该后缀旧盘费用加 $\delta$ 至少为
$$
A(e,j+1)+\sum_{l=j}^b w_{l,e}. \tag{4}
$$
这里不必知道这批盘的编号。每段的删除费用对任何符合条件的选择都成立。不同 $e$ 的下界只取最大，不相加。

#### 4. 向前递推及合并

从末段开始向前枚举。一个已经处理的后缀按其左端 $x$ 上的盘数 $g_2$ 和最低静止高度 $u_2$ 分组。每组保存三个量。

1. $D_2$ 为该后缀旧盘费用加 $\delta$ 的下界。
2. $v_2$ 是该后缀各段始终在外盘数最小值的上界。
3. 对 $0\le e\le\min(10,v_2)$ 保存 $W_{2,e}$。若有 $e$ 枚盘在此后缀始终避开 $x$，删除其中任意这样的 $e$ 枚后，余下旧盘在此后缀的费用至少为 $W_{2,e}$。没有这类盘时该条件自动满足。

空后缀取 $D_2=B,\ u_2=v_2=m,\ W_{2,e}=0$，不检查 $g_2$。在前面加上第 $j$ 段候选时，非空后缀须满足 $h\le g_2\le m-t$，因为 $h$ 枚一直在 $x$，$t$ 枚一直不在。先置
$$
u=\min(h,u_2),\quad v=\min(t,v_2),\quad D'=w_0+D_2 .
$$
若 $p+D'>M$，立即排除。否则以 $P=M-D'$ 代入式 (3)。若 $d_0\le v$，则令
$$
W_e=w_e+W_{2,e},\qquad
D'':=\max\big(\{D'\}\cup
\{A(e,j+1)+W_e:1\le e\le\min(10,d_0)\}\big).
$$
由式 (4) 仍有 $p+D''\le M$ 的必要条件，不满足便排除。

将余下候选按 $(g,u)$ 合并。$D''$ 取最小值，$v$ 取最大值。$W_e$ 只在 $v\ge e$ 的候选中逐项取最小值，因为真实后缀若确有 $e$ 枚始终在外的盘，其候选必在这批之内。即使这些值来自不同候选，也只会放松限制。由归纳，真实反例的后缀始终落在某个保留组内，且各项上、下界方向不变。故若某一步没有保留组，便排除了这个反例预算。

#### 5. 核验

在仓库根目录先按[三柱分配稿](research/next64/height-split.md)核验有限图，再运行 `python -B research/next64/check_height_tail.py`。[程序](research/next64/check_height_tail.py)对每一行 $b$ 独立取 $0\le m\le C-17$。若已有 $F_b(m)+B>M$，直接排除。否则从 $j=b$ 向前处理至 $c_0+1$。候选按 $p+w_0$ 升序读取，超过 $M-D_2$ 即不必继续。生成候选时也可用 $w_0\ge R(a)+X(m-g)$ 和式 (2) 前段下界随 $i$ 不减来停止该次枚举。

所有情形的组表都已清空。下表列出各 $b$ 计算期间出现过的最大非空组表行数，不含初始的空后缀。

| $b$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 至少一个短块 | 6 | 37 | 210 | 182 | 227 | 206 | 208 | 235 | 272 | 320 |
| 全部长块 | 3 | 105 | 177 | 173 | 168 | 190 | 224 | 240 | 300 | 344 |

因此 $Q'+\delta\ge32m-1249$，即得所需结论。$\square$

### A83. 用另一套永久底段计算交叉检查九至十四次覆盖

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent-extra.md)。当 $9\le b\le14, k+r\le92$ 时，$Q+\Delta\ge32k-1249$。

#### 1. 从一柱出发到至多三柱

沿用永久底段稿的 $V,E,X,J,C$。令 $T(0)=0$，对于 $n>0$ 取 $T(n)=2V(n-1)+1$。这是五柱整塔转移下界，因为最大盘首动前和末动后各有一次疏散。

从 $x$ 盘数为 $n$ 的整塔出发，终态限制在指定的两根外柱上，用下界
$$
 D(n)=\max\Bigl(\{E(n)\}\cup
 \{V(n+j)-(2^j-1):1\le j\le5,\ n+j\le85\}\Bigr).
$$
在起塔下补 $j$ 枚大盘。原路径结束后，在 $x$ 和另两根空外柱上把补入的盘整塔移到其中一根空外柱。此时 $x$ 及剩下一根外柱为空，得到 $n+j$ 枚的疏散。此构造也适用于 $n=0$。

现在要求每枚盘都曾移动，但终态允许在 $x$ 和指定两根外柱上。置 $R(0)=0$。对 $n>0$，取
$$
 R(n)=\max\left\{E(n),\ \min_{0\le j\le n}
 \bigl(D(j)+2E(n-j)\bigr),\ P(n)\right\}.
$$
中项按最后在外的 $j$ 枚和返回 $x$ 的 $n-j$ 枚分别计费。后一组最大者首离、末回给出不重叠的两次启动费用。

为定义 $P(n)$，考察最大盘第一次从 $x$ 移到外柱 $A$ 的那一步。在这一刻，余下 $n-1$ 枚仅在三根外柱上，记其中在终点两根禁柱上的盘数为 $c$，令 $h=n-1-c$。取
$$
 P(n)=\min_{0\le c<n}\min\left\{
 \begin{aligned}
 &2+\max\{V(n-1),D(h)+T(c)\}+V(c),\\
 &1+\max\{V(n-1),T(h)+D(c)\}+X(c)
 \end{aligned}
 \right\}.
$$

若 $A$ 为终点禁柱，全部 $c$ 枚都在另一根禁柱上，最大盘首动前已做一次整塔转移。余下 $h$ 枚在两根允许外柱上，用 $D(h)$。也可以合看这 $n-1$ 枚，用 $V(n-1)$。首动之后 $c$ 枚在终点避开两根禁柱，构成一次疏散。最大盘还要离开 $A$，故第一行计了两步最大盘费用。

若 $A$ 为允许外柱，则 $h$ 枚在另一根允许外柱上，首动前用 $T(h)$。禁柱组在首动前用 $D(c)$，随后两堆各作一次疏散，用 $X(c)$，得到第二行。两行对最大盘以外的盘只计首动前、首动后不交的区段。

**适用范围。** $R$ 允许初柱仍有盘，但要求除初柱外至多占两柱。当只知道全部盘都启动，不知道终点占柱数时，仍用 $E$。

#### 2. 同时递推两种前段下界

令 $F_i(m)$ 是从 $H$ 到 $t_i$ 任取 $m$ 枚旧盘的费用下界，$S_i(m)$ 另要求右端全部在外。初值均为零。按高度递推稿，枚举左端在 $x$ 上的 $g$ 枚，其中本段动过的 $a$ 枚，左端在外且本段访问过 $x$ 的 $y$ 枚，余下 $t=m-g-y$ 枚。范围为 $0\le g\le m,\ 0\le a\le g,\ 0\le y\le m-g$。置
$$
\begin{aligned}
 p&=\max\left\{F_i(m),V(g)+S_i(m-g),
 \max_{0\le l\le y}\bigl[V(g+l)+S_i(m-g-l)-C(a+l)\bigr]\right\},\\
 Y(y)&=\max\left\{X(y),\min_{0\le j\le y}
                 \bigl(D(j)+2(y-j)\bigr)\right\}.
\end{aligned}
$$
仍如高度递推稿，$l$ 枚将要访问 $x$ 的外盘必小于整段静止在 $x$ 的所有盘。故把它们补到 $x$ 的塔里，只需重新分配上方 $a+l$ 枚，即可倒放至 $H$。$Y$ 中的 $j$ 枚最后在 $x$，可逆用 $D$，其余的盘进出 $x$ 各至少一次。于是取
$$
\begin{aligned}
 F_{i+1}(m)&=\min_{g,a,y}
 [p+R(a)+\max\{X(m-g),J(t)+Y(y)\}],\\
 S_{i+1}(m)&=\min_{g,y,\ a=g}
 [p+\max\{X(m),D(g)+\max(X(m-g),J(t)+X(y),J(t)+2y)\}].
\end{aligned}
$$
第一行的 $R$ 在实际观察时刻结束。第二行中全部在外，故 $y$ 枚每枚至少走两步。由归纳这两组都是费用下界。

在永久底段稿的前段估计 (4) 中，另加入 $F_i(K)$ 取最大。若实际选取 $m<K$ 枚，程序逐层逐项核对 $F_i(j+1)\le F_i(j)+32$，故 $F_i(K)\le F_i(m)+32(K-m)$。这与原稿的高度修正相容，不额外增加真实盘数。

#### 3. 永久底段递推的改动

恢复永久底段稿的记号 $(h,d,p,w)$，其中 $p$ 现在表示当前在 $x$ 上且以后仍会动的盘数。费用上限 $U$ 和待计区间数 $v$ 同该稿。

1. 式 (5) 改用 $u+Z_i(d)+R(p)+X(w)>U$ 删状态。此处 $p$ 枚的计费一直到真实终点，因此能用 $R$。同时仅用 $\delta\ge B$，若
   $$
    u+R(p)+X(w+d)+(v-1)J(d)>U,
   $$
   也可删去。第一段外盘合用 $X(w+d)$，以后的 $v-1$ 段只计 $d$ 枚。
2. 若下一观察永久高度不变，将 $E((p-p')_+)$ 和 $E((p'-p)_+)$ 都改为 $D$。确有至少 $(p-p')_+$ 枚从 $x$ 移到外柱，右端只占两根外柱。另一项逆用同一证明。
3. 永久高度增加时，三个前段下界改为
   $$
   \begin{aligned}
    &u+R(p)+\max(X(w+d),J(d)+X(w)),\\
    &u+E(p)+J(d)+E(z),\\
    &u+R(z)+\max(X(o),J(d)+X(o-d)).
   \end{aligned}
   $$
   首、末行均在两个实际观察之间使用，分别对从左向右、从右向左走出的塔顶盘组用 $R$。中间一行是在本段中临时清空活动塔顶的时刻切断。这处没有右端柱数限制，两个方向均保留 $E$。三行仍分别对输入状态取最小，再取三者最大。

以上改动都只在原来合法的盘组或区段内单独加强。原稿第 2 节的虚拟盘数截断、后段并盘和第 4 节的状态转移证明沿用。

#### 4. 整数复算

在仓库根目录先按原稿核对四柱半径，再运行 [增量核验程序](research/next64/check_persistent_extra.cjs)。该程序从原始费用递推重算各档，未读取先前程序输出。取 $M=92,\ \rho=17,\ldots,27,\ K=M-\rho$。各覆盖数下所有 11 档均在末层或以前排空。表中深度为出现空层的最晚观察编号，计数为对此覆盖数所有档、所有层通过本层删选的状态数之和。

| $b$ | 最晚空层 | 状态累计数 |
|---:|---:|---:|
| 9 | 9 | 529384 |
| 10 | 9 | 534955 |
| 11 | 10 | 544055 |
| 12 | 11 | 552301 |
| 13 | 12 | 561930 |
| 14 | 13 | 572410 |

由永久底段稿的反证递推，得到所述结论。

### A84. 五柱整塔至 92 盘

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱至92盘.md)。

#### 1. 结论

令 $d_5(N)$ 为五柱整塔最少步数。候选结论为
$$
 d_5(N)=128N-7937\qquad (84\le N\le92).
$$

| 整塔盘数 $N$ | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 疏散最少步数 $V_5(N-1)$ | 1407 | 1471 | 1535 | 1599 | 1663 | 1727 | 1791 | 1855 | 1919 |
| 整塔最少步数 $d_5(N)$ | 2815 | 2943 | 3071 | 3199 | 3327 | 3455 | 3583 | 3711 | 3839 |

把 $n$ 盘从起柱 $A$ 疏散到指定三根允许柱，最少步数记为 $V_5(n)$。整塔最大盘首动前和末动后分别给一次疏散，反过来可以先疏散、再移动最大盘、交换两根禁柱后倒放。因此
$$
 d_5(n+1)=2V_5(n)+1.
$$

#### 2. 新斜率的归纳目标

前稿已给全局下界 $V_5(n)\ge32n-1249$。设
$$
 V_5(n)\ge64n-3905
 \tag{1}
$$
在 $n\le91$ 中有反例，取盘数最少者及其一条最短路径。由两条直线在 $n=83$ 相交，$84\le n\le91$。每盘至多走 63 步，否则删去这一盘就得到更小反例。

终态非空允许柱的底盘中，取最早完成最后一次移动的盘，记为 $D_*$，该步为 $H:u_0\to x$。截至该步已经启动的盘必是最小的某 $k+1$ 枚，除 $D_*$ 外其余 $k$ 枚为旧盘。没有启动的 $r$ 枚为新盘，故 $k+r=n-1\le90$。在 $H$ 后，新盘都比 $D_*$ 大，不能再用 $x$，因而构成四柱疏散。$H$ 以前含该步的路径长度为 $P$，以后旧盘、新盘的费用分别为 $Q,L$。第 $k+1$ 枚盘首动前，较小 $k$ 枚已完成一次疏散，故
$$
 P\ge1+V_5(k)\ge1+\max(32k-1249,64k-3905).
$$
记 $\Delta=L-64r+1344$。若能证
$$
 Q+\Delta\ge32k-1249,
 \tag{2}
$$
则 $P+Q+L\ge 64k+64r-3841=64n-3905$。零次或一次覆盖还允许把 $H$ 时回到 $A$ 的旧盘数从前段另计，这时直接使用相应分支的总费用结论。

#### 3. 穷尽覆盖次数

将另两根允许柱记为 $y,z$，$y$ 是新盘较早末用者。未使用视为在 $H$ 末用。从首个新盘动作起扫描至 $y$ 末用当步。每次用齐四根外柱 $A,B,y,z$ 就记一次覆盖，并把完成动作同时作为下一次扫描的首步。没有动作时覆盖数取零。记总数为 $b$。

| $b$ | 数学论证 | 已足够的条件 |
|---|---|---|
| 0 | [尾段补盘和静止盘递推](research/next64/zero.md) | 最少盘数反例，不限制 $n$ |
| 1 | [一次覆盖的两块拼接与费用](research/next64/one.md) | 最少盘数反例，不限制 $n$ |
| 2 | [三柱块容量](research/next64/blocks.md)及[两次覆盖的长度和旧盘证书](research/next64/two.md) | $n\le91$ |
| 3、4 | [多步移位及三柱块长度](research/next64/height-three.md) | $k+r\le90$ |
| 5 至 14 | [从后向前合并旧盘](research/next64/height-tail.md) | $k+r\le90$ |
| 15 及以上 | [永久底段和外盘的递推](research/next64/persistent.md) | $k+r\le92$ |

前两行排除相应的最小反例。第三行把旧盘的正贡献截至十五步，逐个长度分档核验费用。最后三行直接给 (2)。相关递推见[盘数递推](research/next64/height.md)、[向后移动观察](research/next64/height-long.md)、[比较不同的虚拟盘数](research/next64/height-mix.md)。其共同输入为[三目标分配上界](research/next64/height-split.md)、[后段并盘](research/next64/splice.md)与[短块节省](research/next64/height-saving.md)。四柱费用使用 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及 [Grosu 引理 12、16](https://arxiv.org/pdf/1508.04272)。各行的覆盖范围都包括本文的 $n,k+r$，故不存在反例。

#### 4. 整塔构造与未证区间

对于 $83\le n\le119$，取 $a=\max(56,n-35)$，$v=n-a$。先在五柱将最小 $a$ 枚转移到一根允许柱，再在其余四柱疏散 $v$ 枚。此处 $56\le a\le84$，$27\le v\le35$。已知构造的总费用为
$$
 (64a-2561)+(64v-1344)=64n-3905.
$$
结合 (1) 即得表中全部等式。$\square$

这个构造对整塔 120 盘给出 7423 步上界。92 盘以后，本文的分支范围还不齐全，构造本身不能给出最少步数。

#### 5. 如何复核

仓库根目录运行 **python -B research/check/verify_92.py**，需 Python 3 和 Node.js，不要开启 Python 的优化模式。该[总核验程序](research/check/verify_92.py)依次运行至 84 盘的核验、分支用到的整数计算和构造公式检查。三目标分配用四柱小图广度优先搜索，低覆盖部分用路径权重或状态递推，高覆盖部分还可用[加强版](research/next64/persistent-extra.md)交叉检查九至十四次覆盖。程序不遍历整个五柱汉诺塔图。路径切分、投影条件、分组下界和递推为何覆盖所有合法路径，均依赖上述数学证明。

### A85. 全动路径的递归二分

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱全动路径的递归二分.md)。

#### 1. 命题

令 $\Gamma(p,n)$ 为 $p$ 根柱上任意合法起终态之间、每枚盘都至少动一次的最短路径长度。这类路径以下称为全动路径。设 $x=(6n)^{1/3}$。本文欲证
$$
 \boxed{\displaystyle\lim_{n\to\infty}\frac{\Gamma(5,n)}{x\,2^x}=+\infty .}
 \tag{1}
$$
这仍与 $\Gamma(5,n)$ 的猜测量级 $x^2 2^x$ 有差距。证明要点是把一个时间区间分开，使两边各有约 $x^2/2$ 枚只在本侧活动且少用一根柱的盘。反复二分时，某批盘的费用若在后代中再次计入，除少数盘外只能集中在一条向下的分支。

三柱和四柱的已知结果分别给出
$$
 \Gamma(3,m)=1+2^{m-2}\quad(m\ge2),\qquad
 \Gamma(4,m)=3+\frac{\Phi_4(m)-5}{4}\quad(m\ge3).
$$
其中 $\Phi_4$ 为四柱整塔构造费用。存在绝对常数 $c>0$，对 $m\ge1$、$r=\sqrt{2m}$ 有
$$
 \Gamma(4,m)\ge c r2^r . \tag{2}
$$
事实上，若 $\binom{l+1}2<m\le\binom{l+2}2$，则 $l<r\le l+2$，而 $\Phi_4(m)\ge\sum_{j=0}^{l-1}(j+1)2^j=(l-1)2^l+1$，有限个小值可调小常数一并包含。

#### 2. 取归一化最低点

若 (1) 不成立，存在常数 $C>0$ 和无穷多个 $n$ 满足 $\Gamma(5,n)\le Cx2^x$。记 $G(y)=y^2 2^y$。对每个这样的 $n$，在 $1\le k\le n$ 中取使 $\Gamma(5,k)/G((6k)^{1/3})$ 最小的 $k$。这些最小比值至多 $C/x$，趋于零，故所取的 $k$ 趋于无穷。又 $C/x\le C/(6k)^{1/3}$。把所取的 $k$ 重新记作 $n$，$x=(6n)^{1/3}$，$T=\Gamma(5,n)$，则沿此序列
$$
 T\le Cx2^x,\qquad
 \Gamma(5,k)\ge T\,\frac{G((6k)^{1/3})}{G(x)}\quad(1\le k\le n). \tag{3}
$$

固定一条长度 $T$ 的五柱全动路径。时间区间均指连续的移动步集合。一个区间的活跃盘是其中至少走过一步的盘。删去不活跃的盘不改变该区间的步数，故若它有 $k$ 枚活跃盘，长度至少为 (3) 右边。

在以下证明中，二分深度 $D$ 是任意固定正整数，先取定 $D$ 再让 $x$ 趋于无穷。$O_D,o_D$ 的常数或收敛门槛可依赖 $D,C$。不带下标的绝对常数与两者均无关。我们用到两项后果。

1. **任意 $O_D(x)$ 枚盘的全路径总费用为 $o_D(T)$。** 设删去 $q=O_D(x)$ 枚。余下仍为全动路径，且 $(6(n-q))^{1/3}=x-O_D(1/x)$。由 (3)，余下费用至少为 $(1-O_D(1/x))T$。该论证对所有这样的盘集一致。
2. **少用柱时的盘数限制。** 在任何区间内，若某批盘都动过，且其投影只用四柱，则其枚数至多 $x^2/2+O_D(x)$。由 (2)、(3) 有 $c r2^r\le Cx2^x$，故 $r\le x+O_D(1)$。若只用三柱，则至多 $O_D(x)$ 枚。特别地，若某盘在此区间始终不动，则比它大的活跃盘全都不能用它所在的柱。一开始就在它下面的大盘在本区间不能移动，故不属该组。

#### 3. 单次二分的选择

设一个非空区间的活跃盘集为 $A$。从左到右试取切口，允许最初左段为空。记 $L,R$ 为切口两侧的活跃盘集，$A=L\cup R$。以下盘号由小至大，空集的最小号按 $+\infty$ 计。记
$$
 p=\min(R\setminus L),\qquad q=\min(L\setminus R).
$$
向右移动切口时，$p$ 不减，$q$ 不增。最初 $p<q$，最后 $p>q$。取第一个 $p\ge q$ 的切口。相对前一个切口，恰有一步从右边改到左边，称该步移动的盘为 $d$。本次切分仍以新切口为准。

对左、右孩子分别取以下收费组
$$
 U_L=(L\setminus R)\setminus\{d\},\qquad U_R=R\setminus L .
$$
在每个孩子中只收该组在这个孩子区间的真实动作。它们有以下性质。

* **左孩子。** 前一切口处记 $p$ 的值为 $f_L$。这是一个有限的盘号。去掉左孩子的最后一步，$f_L$ 在所余左段从未移动。在前一切口处 $p<q$，而 $U_L$ 的盘都已经只在左边动过，故均大于 $f_L$。它们都未用过 $f_L$ 当时所在的柱。即使最后一步移动了 $f_L$，因为 $U_L$ 已去掉 $d$，它们在整个左孩子区间仍避开这根柱。此外，左孩子中所有大于 $f_L$ 的活跃盘去掉 $d$ 以后，都在末步前动过，故这些盘合计也满足第 2 节的四柱盘数限制。
* **右孩子。** 若 $R\setminus L$ 非空，则 $p>q$，$f_R=q$ 在整个右孩子区间不动。右收费组各盘均大于 $f_R$，且右孩子中所有大于 $f_R$ 的活跃盘均避开它所在的柱。若 $R\setminus L$ 为空，右组费用为零，后面的第 4 节将排除这种情况。

特别地，两收费组分别至多 $x^2/2+O_D(x)$ 枚。因此两孩子各有至少 $|A|-x^2/2-O_D(x)$ 枚活跃盘。此结论也适用于切口试取时容许的空孩子。

#### 4. 固定深度的所有区间接近等分

从全路径为根，反复按第 3 节二分至深度 $D$。节点 $v$ 的深度记为 $j$，区间记为 $I_v$，活跃盘集为 $A_v$，并写
$$
 n_v=|A_v|,\quad x_v=(6n_v)^{1/3},\quad T_v=|I_v|.
$$
对所有充分大的 $x$，每个节点都非空，且
$$
 x_v=x-j+O_D(1/x),\qquad
 T_v/T=2^{-j}(1+O_D(1/x)). \tag{4}
$$
根节点取等。若深度 $j<D$ 时已有 (4)，每个孩子的盘数至少是
$$
 (x-j)^3/6-x^2/2-O_D(x)
 =(x-j-1)^3/6-O_D(x).
$$
故孩子非空，其 $x$ 参数至少为 $x-j-1-O_D(1/x)$。由 (3)，两孩子各自的长度至少为 $2^{-j-1}T(1-O_D(1/x))$。因和为 $T_v$，各自长度上界也随之得到。再用 (3) 即得孩子 $x$ 参数的上界 $x-j-1+O_D(1/x)$，因为 $G$ 在正半轴每增加 $h>0$ 至少乘以 $2^h$。归纳完成。

对每个非根节点 $w$ 记其父节点为 $v$，兄弟为 $w'$，它从上次二分得到的收费组为 $U_w$。于是
$$
 |U_w|=n_v-n_{w'}+O(1)=x^2/2+O_D(x). \tag{5}
$$
故两侧收费组都非空。第 3 节的两个阻挡盘号 $f_w$ 均已定义，且
$$
 U_w\subseteq\{d\in A_w:d>f_w\},\qquad
 |\{d\in A_w:d>f_w\}\setminus U_w|=O_D(x). \tag{6}
$$
第二式由 (5) 和第 3 节对超过该盘号的活跃盘总数的上界相减得到。这里左侧的末步例外至多增加一枚。

#### 5. 只看根节点的左孩子

固定根的左孩子 $w$，写 $U=U_w$，$P$ 为它在 $I_w$ 内的真实移动步数。切口选择与往后还分几层无关，故第 4 节只取深度一即可给出 $|U|=x^2/2+O_1(x)$。这里隐含常数可以依赖第 2 节的 $C$，与下面另取的深度 $D$ 无关。于是 $r=\sqrt{2|U|}\ge x-c_0$，其中 $c_0$ 只依赖 $C$。由整个 $U$ 避开一根柱及 (2)、(3)，存在仅依赖于 $C$ 的 $\eta>0$，对充分大的 $x$ 有
$$
 P\ge\Gamma(4,|U|)\ge c r2^r\ge \eta T. \tag{7}
$$

现在取任意固定 $D\ge2$。在 $I_w$ 的全部时间内，$U$ 避开同一根柱。考虑 $w$ 本身或它的任一非叶后代 $v$，其两孩子为 $v_1,v_2$。

**断言。** 两孩子中至少有一个满足 $|U\cap A_{v_i}|=O_D(x)$。这里限制整个活跃集，而不只限制该层的收费组。

先看 $U\cap U_{v_1}$ 和 $U\cap U_{v_2}$。若两集合均非空，选并集中最小盘。它只在一侧移动，因此在另一侧始终不动。它本身也避开 $U$ 所避开的柱。另一侧交集里的盘都更大，故还不能用这枚最小盘所在柱，在该侧至多使用三柱。第 2 节给出该交集只有 $O_D(x)$ 枚。若一个交集本来就空，也得此结论。交换子节点编号后设
$$
 |U\cap U_{v_2}|=O_D(x).
$$
由 (5)，$U_{v_2}$ 中仍有 $x^2/2+O_D(x)$ 枚不在 $U$ 中。它们都属于 $A_w$。由 (6) 对 $w$ 的限制，其中至少一枚盘号不超过 $f_w$。由于它属于 $U_{v_2}$，又必大于 $f_{v_2}$。所以 $f_{v_2}< f_w$。从而 $U\cap A_{v_2}$ 中的盘全都大于 $f_{v_2}$，再用 (6) 对 $v_2$ 的限制，除 $O_D(x)$ 枚外都属于 $U_{v_2}$。这就证明整个 $U\cap A_{v_2}$ 只有 $O_D(x)$ 枚。

#### 6. 收束

从 $w$ 逐层应用断言，每次选择一个与 $U$ 的活跃交集仅有 $O_D(x)$ 枚的孩子留在一旁，沿另一个孩子继续往下。直至深度 $D$，共留下 $D-1$ 个旁支及一个叶区间，彼此不交，覆盖整个 $I_w$。所有旁支中动过的 $U$ 盘合计仅 $O_D(x)$ 枚，由第 2 节的删盘估计，这些盘在全路径上的总费用也只有 $o_D(T)$。对于最后这个叶区间，直接用它的长度作上界，由 (4) 得
$$
 P\le 2^{-D}T+o_D(T). \tag{8}
$$
先取固定的 $D$ 使 $2^{-D}<\eta/2$，再令 $x$ 沿第 2 节的序列趋于无穷，(7)、(8) 矛盾。于是 (1) 成立。$\square$

### A86. 允许对数深度时的五柱定量下界

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱全动路径的定量下界.md)。以 $x=(6n)^{1/3}$ 记归一化盘数，证明 $\Gamma(5,n)\gg x^{3/2}2^x/\sqrt{\log(2+x)}$。

#### 1. 归一化及删盘

记 $G(y)=y^2 2^y$。先证 (1) 对归一化比值 $\Gamma(5,n)/G(x)$ 在 $1,\ldots,n$ 中达到最小值的 $n$ 成立。设 $T=\Gamma(5,n)$，固定一条取等路径。只需考虑充分大的 $x$ 且 $T\le G(x)$。任一连续区间若有 $k$ 枚活跃盘，即在区间内动过的盘有 $k$ 枚，则其长度至少为
$$
 \Gamma(5,k)\ge T\,G((6k)^{1/3})/G(x) . \tag{2}
$$
因此全路径上任意 $q=o(x^2)$ 枚盘的合计费用至多为 $O(qT/x^2)$。确实，删去这些盘仍是 $n-q$ 枚的全动路径，且 $x-(6(n-q))^{1/3}=O(q/x^2)$，再用 (2)。

令 $L=\log_2 x$。只用四柱的一批活跃盘若有 $m$ 枚，则 $r=\sqrt{2m}$ 满足 $c r 2^r\le T\le x^2 2^x$，其中 $c>0$ 为绝对常数。故 $r\le x+O(L)$，盘数至多
$$
 M=x^2/2+C_0xL \tag{3}
$$
其中 $C_0$ 为适当的绝对常数。只用三柱时，活跃盘数至多 $O(x)$。

#### 2. 各节点的长度和盘数

用[前稿第 3 节](research/general/五柱全动路径的递归二分.md)的切口规则，从根开始二分至深度
$$
 D=\left\lfloor\log_2\sqrt{x/L}\right\rfloor .
$$
记 $I_v$ 为深度 $d$ 处节点 $v$ 的区间，$T_v=|I_v|$，$A_v$ 为其活跃盘集，$n_v=|A_v|$，$x_v=(6n_v)^{1/3}$。每经过一次二分，每个孩子比父节点至多损失 $M+1$ 枚活跃盘。因 $d\le D\le L$，有
$$
 n_v\ge n-d(M+1)\ge (x-d)^3/6-O(dxL),\qquad
 x_v\ge x-d-O(dL/x). \tag{4}
$$
这里用 $d^2x\le dxL$，再取立方根。因第一式保持正值，所需深度内的节点均非空。

由 (2)、(4) 可得
$$
 T_v/T\ge 2^{-d}(1-O(dL/x)). \tag{5}
$$
要得上界，考虑从根到 $v$ 的路径，扣掉路径上每个非根节点的兄弟。它们彼此不交，深度分别为 $1,\ldots,d$。故
$$
 T_v/T\le 1-\sum_{j=1}^d 2^{-j}(1-O(jL/x))
       =2^{-d}+O(L/x). \tag{6}
$$
再用 (2)，$G(x_v)/G(x)\le2^{-d}(1+O(2^dL/x))$。由 (4)，$(x/x_v)^2\le1+O(d/x)$，得到 $2^{x_v-x+d}\le1+O(2^d L/x)$，从而
$$
 x_v=x-d+O(2^d L/x). \tag{7}
$$

#### 3. 收费组在后代中的去向

非根节点 $v$ 的收费组 $U_v$ 由只在本侧活动的盘组成，左孩子还须排除切口改动的那一步所移动的盘。记父节点为 $u$，兄弟为 $v'$。由 (7)，
$$
 |U_v|=n_u-n_{v'}+O(1)
       =x^2/2+O(x\,2^d L). \tag{8}
$$
展开立方时主项是 $((x-d+1)^3-(x-d)^3)/6=x^2/2+O(dx)$，两个盘数误差均为 $O(x\,2^d L)$。因 $2^D L/x\to0$，所有收费组均非空。按前稿第 3 节，$U_v$ 在 $I_v$ 全程避开一根柱，且有一个盘号 $f_v$，使 $U_v$ 各盘都大于它，$A_v$ 中大于它的盘数至多 $M+1$。故
$$
 |\{e\in A_v:e>f_v\}\setminus U_v|=O(x\,2^dL). \tag{9}
$$

在根的两个孩子中取时长较短者 $v'$，并将另一孩子记为 $w$。由 $T_{v'}\le T/2$ 和 (2)，有 $x_{v'}\le x-1+O(1/x)$。这可由 (4) 给出 $(x/x_{v'})^2\le1+O(1/x)$ 后代入 (2) 得到。因此
$$
 |U_w|\ge n-n_{v'}-1\ge x^2/2-O(x).
$$
令 $U=U_w$，其在 $I_w$ 的费用 $P$ 由四柱下界满足
$$
 P\ge c_1 x 2^x \tag{10}
$$
其中 $c_1>0$ 为绝对常数。这里选用较短孩子的兄弟，避免 (8) 的对数误差进入指数。

考虑 $I_w$ 内的任一二分，两孩子 $v_1,v_2$ 的深度为 $d$。则至少有一边满足
$$
 |U\cap A_{v_i}|=O(x\,2^d L). \tag{11}
$$
先看 $U\cap U_{v_1}$ 和 $U\cap U_{v_2}$。若都非空，并集中最小盘只在一侧活动。它在另一侧静止，且它所在的柱异于整组 $U$ 避开的柱。因而另一侧交集内的盘在这侧仅用三柱，至多 $O(x)$ 枚。若有一个交集为空，也有同一结论。设 $|U\cap U_{v_2}|=O(x)$。由 (8)，$U_{v_2}$ 中不在 $U$ 的盘有 $x^2/2+o(x^2)$ 枚，按 (9) 对 $w$ 的估计，至少一枚不大于 $f_w$，故 $f_{v_2}<f_w$。$U\cap A_{v_2}$ 全大于 $f_{v_2}$，再用 (9) 对 $v_2$ 的估计，除 $O(x\,2^d L)$ 枚外均属于 $U_{v_2}$。这就得出 (11)。

#### 4. 合计

从 $w$ 开始逐次把满足 (11) 的分支留在一旁，沿另一支向下，直至深度 $D$。在各旁支中动过的 $U$ 盘合计至多为
$$
 O\left(\sum_{d=2}^D x\,2^dL\right)=O(x\,2^DL)=o(x^2).
$$
它们在整个路径上的费用可用第 1 节的删盘界。最后的叶区间直接用 (6)。结合 (10) 有
$$
 c_1x2^x\le P
 \le O(2^D L/x)T+\big(2^{-D}+O(L/x)\big)T
 =O\left(\sqrt{L/x}\right)T .
$$
这给出归一化最低点的 (1)。有限多个小盘数可以调小常数包含。

对一般 $n$，取 $1\le k\le n$ 中归一化比值最小者，记 $y=(6k)^{1/3}$。则
$$
 \frac{\Gamma(5,n)}{G(x)}
 \ge \frac{\Gamma(5,k)}{G(y)}
 \ge \frac{c_*}{\sqrt{y\log(2+y)}}
 \ge \frac{c_*}{\sqrt{x\log(2+x)}}.
$$
这就证明了 (1)。$\square$

### A87. 五柱全动路径的同阶下界

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱全动路径的常数比下界.md)。

#### 1. 结论

记 $\Gamma(p,n)$ 为 $p$ 根柱上任意起终态之间、每枚盘都至少移动一次的最短路径长度。称满足此条件的路径为全动路径。令 $x=(6n)^{1/3}$。存在绝对常数 $c_*>0$ 使
$$
 \boxed{\displaystyle \Gamma(5,n)\ge c_* x^2 2^x\qquad(n\ge1).}
 \tag{1}
$$
按五柱 Frame–Stewart 构造的差分表，若 $\binom{j+2}3<n\le\binom{j+3}3$，则 $j=x+O(1)$，整塔构造费用 $\Phi_5(n)\le\sum_{i=0}^j\binom{i+2}2 2^i=O(x^2 2^x)$，故 (1) 给出同阶下界。以下没有确定最佳常数。

三柱和四柱的全动路径定理分别给出
$$
 \Gamma(3,m)=1+2^{m-2}\quad(m\ge2),\qquad
 \Gamma(4,m)=3+\frac{\Phi_4(m)-5}{4}\quad(m\ge3).
$$
其中 $\Phi_4$ 是四柱整塔构造费用。存在绝对常数 $c>0$ 使
$$
 \Gamma(4,m)\ge c r2^r,\qquad r=\sqrt{2m},\quad m\ge1 . \tag{2}
$$
因为 $\binom{j+1}2<m\le\binom{j+2}2$ 时 $j<r\le j+2$，而 $\Phi_4(m)\ge(j-1)2^j+1$。有限个小值只需调小常数。

#### 2. 归一化与区间费用

记 $G(y)=y^2 2^y$。先考虑 $\Gamma(5,k)/G((6k)^{1/3})$ 在 $1\le k\le n$ 中于 $n$ 处取到最小值的情形。固定一条长度 $T=\Gamma(5,n)$ 的五柱全动路径。只需考虑 $T\le G(x)$ 且 $x$ 充分大。本文所有渐近符号均用绝对常数，对涉及的节点、深度和盘集一致。

时间区间指连续的一段动作。区间活跃盘是其中至少动过一次的盘。任取一个区间的 $k$ 枚活跃盘，单独投影并去掉其他动作，得到这 $k$ 枚盘的全动路径。因此它们在该区间的步数至少为
$$
 \Gamma(5,k)\ge T\frac{G((6k)^{1/3})}{G(x)} . \tag{3}
$$
特别地，对区间的全部活跃盘可得到区间长度下界。

设 $R=\lfloor\log_2 x\rfloor$。对 $0\le d\le R$，记
$$
 \sigma_d(k)=d-\frac{2(n-k)}{x^2}.
$$
在 $0\le n-k\le 2(d+1)x^2$ 的范围，(3) 的比值满足
$$
 \frac{G((6k)^{1/3})}{G(x)}
 \ge 2^{-d}\left(1+(\log 2)\,\sigma_d(k)-O((d+1)^2/x)\right).
 \tag{4}
$$
这里 $\log$ 表示自然对数。事实上令 $y=(6k)^{1/3}$，由 $y=x(1-6(n-k)/x^3)^{1/3}$ 得 $y=x-2(n-k)/x^2+O((d+1)^2/x)$。于是
$\log(2^d G(y)/G(x))=(\log 2)\sigma_d(k)+O((d+1)^2/x)$，再用 $\exp(t)\ge1+t$。这一步不要求 $\sigma_d(k)$ 本身很小。

#### 3. 切口与两种盘组

对每个非空区间，从左向右试取切口，允许一侧为空。记左右两侧的活跃盘集为 $L_0,R_0$。盘号从小到大排序，空集的最小号取 $+\infty$。写
$$
 p=\min(R_0\setminus L_0),\qquad q=\min(L_0\setminus R_0).
$$
向右移动切口时 $p$ 不减，$q$ 不增。初始 $p<q$，最后 $p>q$。选第一个 $p\ge q$ 的切口，将区间分为左、右两孩子。记相对前一切口从右改至左的那步动作所动的盘为 $e$，它是左孩子的末步。

在每个孩子 $v$ 内定义盘组 $U_v\subseteq W_v$。$U_v$ 只取在该侧活动且在另一侧不动的盘，左孩子还要去掉 $e$。较大的组 $W_v$ 如下确定。

* 左孩子的分界盘号 $f_v$ 取前一切口的 $p$，它有限。在左孩子的末步以前，$f_v$ 一直未移动。前一切口处 $p<q$，而 $U_v$ 中的盘已在左边动过且在右边未动，故都大于 $f_v$。令 $W_v$ 为左孩子中所有大于 $f_v$ 的活跃盘去掉 $e$ 后的集合。它们在末步之前均已动过，故均不能在 $f_v$ 原先所在柱上，也不能进入该柱。末步只动 $e$，所以 $W_v$ 在整个左孩子内避开这根柱。
* 右孩子若 $R_0\setminus L_0\ne\varnothing$，则新切口处 $p>q$。取 $f_v=q$，它在右孩子内始终不动。令 $W_v$ 为该侧所有大于 $f_v$ 的活跃盘。它们均避开 $f_v$ 所在柱，且包含 $U_v$。若 $R_0\setminus L_0=\varnothing$，取 $W_v=U_v=\varnothing$，不需要定义 $f_v$。

由此，每个 $W_v$ 在其区间内的投影至多使用四柱。若 $W_v\ne\varnothing$，它只含大于 $f_v$ 的盘，且该侧所有大于 $f_v$ 的活跃盘中至多一枚不在 $W_v$ 内。

从整条路径出发按上述规则二分至深度 $R$，根的深度为零。每个节点 $v$ 的区间、活跃盘集、盘数和区间长度分别记作 $I_v,A_v,n_v,T_v$。由 (2) 及 $T\le x^2 2^x$，每个 $|W_v|\le x^2/2+O(x\log x)$。因为 $\sqrt{2|W_v|}$ 至多为 $x+O(\log x)$。从父到子损失的活跃盘数至多为另一孩子 $|W|+1$，故深度不超过 $R$ 的所有节点均非空，二分确实可以进行。

#### 4. 最大盘组与各节点的费用

取
$$
 M=\max_{v\ne\mathrm{root}}|W_v|,\qquad
 B=\max\{1,(M-x^2/2)/x\}.
$$
于是 $1\le B=O(\log x)$。保留 $B$ 的真实数值是最后一步的关键。对每个深度 $d$ 的节点 $v$，
$$
 n_v\ge n-d(M+1),\qquad \sigma_d(n_v)\ge -O(dB/x).
$$
将其代入 (3)、(4)，得到
$$
 T_v/T\ge 2^{-d}\left(1-O(((d+1)^2+dB)/x)\right).
$$
在根至 $v$ 的路径上，把每个非根节点的兄弟区间从全路径逐一扣掉。这些区间互不重叠，深度分别为 $1,\ldots,d$，故由刚才的下界和几何级数
$$
 T_v/T\le2^{-d}+O(B/x).
$$
再与 (3)、(4) 比较，得到
$$
 2^{-d}\sigma_d(n_v)\le O(B/x)
 \tag{5}
$$
对所有节点一致成立。这里用 $2^{-d}(d+1)^2$ 一致有界。

取一个达到 $M$ 的节点 $w$。我们先证
$$
 M\ge x^2/2-O(x). \tag{6}
$$
在根的两个孩子中取较短者 $v$，其长度至多 $T/2$。由 (3)、(4) 在 $d=1$ 给出 $\sigma_1(n_v)\le O(1/x)$，故 $n-n_v\ge x^2/2-O(x)$。另一孩子的 $U$ 组至少有 $n-n_v-1$ 枚，得到 (6)。特别地，$W=W_w$ 非空。

#### 5. 沿径选择旁支

记 $P$ 为 $W$ 在 $I_w$ 中的真实步数。沿根至 $w$ 的路径前进，再按本节规则延长至一片深度为 $R$ 的叶。每一步都把不走的那个孩子称为旁支。要在所有旁支中计算不计入 $P$ 的动作数。

设当前节点为 $v$，下一节点为 $v'$，旁支为 $v''$。令 $k''$ 为旁支中用于费用下界的活跃盘数。若本步在根至 $w$ 的路径上，旁支区间完全在 $I_w$ 外，取 $k''=n_{v''}$。两孩子各自的盘数至少为 $n_v-M-1$，因此
$$
 k''\ge 2n_v-n_{v'}-2M-O(x). \tag{7}
$$

若 $v=w$ 或 $v$ 在 $w$ 之下，只取旁支内不属 $W$ 的活跃盘，即 $k''=n_{v''}-|W\cap A_{v''}|$。下面证明仍可选择一个旁支使 (7) 成立。

先看 $W$ 与两个孩子各自 $U$ 组的交集。若二者均非空，选两交集并集中最小的盘。它只在一侧移动，所以在另一侧始终静止。它本身也避开 $W$ 在 $I_w$ 内始终不用的那一柱。另一侧交集中的盘都比它大，因而还不能用它所停的柱。在这侧它们只用三柱，故由三柱全动路径下界及 $T\le x^2 2^x$，至多有 $O(x)$ 枚。若有一个交集为空也得到相同结论。取有此性质的一侧作为 $v''$，于是
$$
 |W\cap U_{v''}|=O(x).
$$

令 $l=n_v-n_{v'}$，这是仅在旁支活动的盘数，故 $|U_{v''}|\ge l-1$。将证
$$
 |W\cap A_{v''}|\le M-l+O(x). \tag{8}
$$

* 若 $W_{v''}$ 为空，则 $l\le1$，由 $|W|=M$ 即可。若它非空且 $f_{v''}\ge f_w$，则 $U_{v''}$ 的盘都属于 $A_w$ 且大于 $f_w$。按第 3 节，除至多一枚以外都属于 $W$。所以 $l\le 1+|U_{v''}|=O(x)$，仍可用 $|W|=M$。
* 若 $f_{v''}<f_w$，则 $W\cap A_{v''}$ 的盘均大于 $f_{v''}$，除至多一枚以外都在 $W_{v''}$ 中。又 $U_{v''}\subseteq W_{v''}$，其至多 $O(x)$ 枚盘属于 $W$，故
$$
 |W\cap A_{v''}|\le1+|W_{v''}|-|U_{v''}|+|W\cap U_{v''}|
 \le M-l+O(x).
$$

由 $n_{v''}\ge n_v-M-1$ 再减去 (8)，就得到 (7)。这一步允许两孩子的时间长度相差很大。

#### 6. 旁支费用的求和

将整条选定路径的节点记为 $v_0,\ldots,v_R$，在深度 $d$ 的旁支中按第 5 节选取的盘数记为 $k_d$。注意 $n-k_d\le d(M+1)+M\le 2(d+1)x^2$，故可用 (4)。记 $\sigma_d=\sigma_d(n_{v_d})$，$\sigma_0=0$。将 (7) 改写为
$$
 \sigma_d(k_d)\ge 2\sigma_{d-1}-\sigma_d-O(B/x).
 \tag{9}
$$
事实上，代入 $\sigma_d$ 的定义，多出的常数项为 $2-4M/x^2-O(1/x)$，它至少是 $-O(B/x)$。

各旁支互不重叠，所选盘的动作均未计入 $P$。由 (3)、(4)、(9)，
$$
\begin{aligned}
 1-P/T
 &\ge\sum_{d=1}^R 2^{-d}\left(1+(\log 2)(2\sigma_{d-1}-\sigma_d)
            -O((B+(d+1)^2)/x)\right)\\
 &\ge 1-2^{-R}-(\log 2)2^{-R}\sigma_R-O(B/x).
\end{aligned}
$$
第二行用 $\sum_{d=1}^R2^{-d}(2\sigma_{d-1}-\sigma_d)=-2^{-R}\sigma_R$。再用 (5) 及 $2^{-R}\le 2/x$，得
$$
 P\le C_1 BT/x \tag{10}
$$
其中 $C_1$ 是绝对常数。

#### 7. 四柱下界与结论

$W$ 的 $M$ 枚盘在 $I_w$ 中全都动过而只用四柱。若 $B=1$，则由 (6) 有 $\sqrt{2M}\ge x-O(1)$。若 $B>1$，则 $M=x^2/2+Bx$，故
$$
 \sqrt{2M}-x=\frac{2Bx}{\sqrt{2M}+x}\ge B/2
$$
对充分大的 $x$ 成立，因为 $B=O(\log x)$。两种情形合并，用 (2) 得
$$
 P\ge c_1 x2^x 2^{B/2}
$$
其中 $c_1>0$ 是绝对常数。与 (10) 比较，即有
$$
 T\ge(c_1/C_1)\,x^2 2^x\,\frac{2^{B/2}}B .
$$
最后的因子在 $B\ge1$ 时有正的绝对下界，故 (1) 在归一化最低点成立。有限个小盘数可通过调小常数包含。

对任意 $n$，取 $1\le k\le n$ 中归一化比值最小者，令 $y=(6k)^{1/3}$，则 $\Gamma(5,n)/G(x)\ge\Gamma(5,k)/G(y)\ge c_*$，证明完毕。$\square$

### A88. 全动路径同阶下界推广到任意固定柱数

这是我的推断，不是文献里的原话。详见[独立稿](research/general/固定柱数全动路径的常数比下界.md)。

#### 1. 命题

对每个固定整数 $p\ge3$，记 $\Gamma(p,n)$ 为任意合法起终态之间使每枚盘至少移动一次的最短路径长度，$H(p,n)$ 为两根不同柱之间的最短整塔转移步数，$\Phi_p(n)$ 为 Frame–Stewart 算法的整塔构造费用。置 $q=p-2$，$x=(q!n)^{1/q}$。则存在仅依赖于 $p$ 的常数 $c_p,C_p>0$，使所有 $n\ge1$ 满足
$$
 \boxed{\displaystyle
 c_p x^{q-1}2^x
 \ \le\ \Gamma(p,n)\ \le\ H(p,n)\ \le\ \Phi_p(n)
 \ \le\ C_p x^{q-1}2^x .}
 \tag{1}
$$
此处没有给出 $\Gamma$ 的精确值，也没有证明 $H=\Phi$。

中间两项由定义得到。令 $B_p(j)=\binom{j+p-3}{p-2}$。若 $B_p(j)<n\le B_p(j+1)$，则 $x=j+O_p(1)$。构造费用差分在这段为 $2^j$，故
$$
 \Phi_p(n)\le \sum_{i=0}^j\binom{i+p-3}{p-3}2^i
           =O_p((1+j)^{q-1}2^j).
$$
这证明最右侧上界。以下只证明最左侧。$p=3,4$ 由上述全动路径结果成立。设 $p\ge5$，并对 $p-1,p-2$ 已得该结论。所有 $O_p$ 估计的常数只依赖 $p$。

#### 2. 归一化和两种投影

令 $G(y)=y^{q-1}2^y$，$A=x^{q-1}/(q-1)!$。先假设 $\Gamma(p,n)/G(x)$ 不超过盘数为 $1,\ldots,n$ 的任何对应比值。固定一条长度 $T=\Gamma(p,n)$ 的全动路径，只需考虑 $T\le G(x)$ 且 $x$ 充分大。

任一区间内动过的盘称为该区间的活跃盘。任选其中 $k$ 枚，它们在区间中的费用至少为
$$
 T \frac{G((q!k)^{1/q})}{G(x)}. \tag{2}
$$
事实上，它们的单独投影已经是一条全动路径。若 $0\le d\le R=\lfloor\log_2 x\rfloor$ 且 $n-k\le 3(d+1)A$，记 $\sigma_d(k)=d-(n-k)/A$。有
$$
 \frac{G((q!k)^{1/q})}{G(x)}
 \ge 2^{-d}\left(1+(\log 2)\sigma_d(k)-O_p((d+1)^2/x)\right). \tag{3}
$$
此处 $\log$ 为自然对数。因为 $n=xA/q$，对 $y=(q!k)^{1/q}=x(1-(n-k)/n)^{1/q}$ 展开有 $y=x-(n-k)/A+O_p((d+1)^2/x)$。对 $2^d G(y)/G(x)$ 取自然对数后用 $\exp(t)\ge1+t$ 即可。

若某一活跃盘组避开一根柱，大小为 $m$，则由归纳假设，记 $r=((q-1)!m)^{1/(q-1)}$，有
$$
 c_{p-1} r^{q-2}2^r\le T\le x^{q-1}2^x .
$$
从而 $r\le x+O_p(\log x)$，且
$$
 m\le A+O_p(A\log x/x). \tag{4}
$$
若整个盘组避开两根柱，由对 $p-2$ 的归纳假设，其盘数为 $O_p(x^{q-2})=O_p(A/x)$。

#### 3. 二分和盘组

沿用[五柱稿第 3 节](research/general/五柱全动路径的常数比下界.md)的二分。为明确在 $p$ 柱下所需的性质，重述构造。对每个非空区间从左到右移动切口。令 $\alpha,\beta$ 分别是只在右侧、只在左侧移动的盘中最小的盘号，空集取 $+\infty$。取首次 $\alpha\ge\beta$ 的切口。它相对前一切口把移动盘 $e$ 的一步从右改至左。对每个孩子 $v$ 取只在该侧移动的盘为 $U_v$，左侧还要去掉 $e$。

左孩子用前一切口的 $\alpha$ 作分界盘号 $f_v$。该盘在左侧末步之前不动，左侧 $U_v$ 的盘都比它大。令 $W_v$ 为大于 $f_v$ 的左侧全部活跃盘去掉 $e$。它们在末步前均动过，故都不能在 $f_v$ 的柱上，末步未动其中的盘，因此整个 $W_v$ 始终避开同一柱。右孩子的 $U_v$ 非空时用新切口的 $\beta$ 作 $f_v$，这枚盘在整个右侧不动，令 $W_v$ 为大于它的右侧活跃盘。右侧 $U_v$ 为空时置 $W_v=\varnothing$。这样，$U_v\subseteq W_v$。每个非空的 $W_v$ 避开一柱，它由区间内大于 $f_v$ 的活跃盘组成，至多漏一枚。

递归二分至深度 $R$。记节点 $v$ 的区间、活跃盘集、盘数和时长为 $I_v,A_v,n_v,T_v$。由 (4)，每次二分从父节点到任一孩子损失的活跃盘数至多 $1+A+O_p(A\log x/x)$，故所有节点均非空。记
$$
 M=\max_{v\ne\mathrm{root}} |W_v|,\qquad B=\max\{1,x(M/A-1)\}.
$$
有 $1\le B=O_p(\log x)$，并且每个深度 $d$ 的节点均满足 $n_v\ge n-d(M+1)$。所以 $\sigma_d(n_v)\ge-O_p(d B/x)$。用 (2)、(3) 得
$$
 T_v/T\ge 2^{-d}\left(1-O_p(((d+1)^2+dB)/x)\right).
$$
扣除根至 $v$ 路径上沿途深度为 $1,\ldots,d$ 的所有兄弟区间，其余恰是 $I_v$。利用刚才的下界逐项求和，有 $T_v/T\le 2^{-d}+O_p(B/x)$，再与 (2)、(3) 比较得到
$$
 2^{-d}\sigma_d(n_v)\le O_p(B/x). \tag{5}
$$
此外，根的较短孩子时长至多为 $T/2$，故在 $d=1$ 的 (3) 中有 $\sigma_1(n_v)\le O_p(1/x)$。其兄弟的 $U$ 组至少有 $n-n_v-1$ 枚，从而 $M\ge A-O_p(A/x)$。

#### 4. 最大盘组的费用

取达到 $M$ 的节点 $w$。记 $W=W_w$，它在 $I_w$ 内的费用为 $P$。从根沿路径至 $w$，再逐层选择一个孩子继续，成为到深度 $R$ 的一条路径。每步若当前节点为 $v$，下一节点为 $v'$，旁支为 $v''$，则在旁支内取以下盘数 $k$ 的活跃盘。

* 到达 $w$ 前，取全部 $k=n_{v''}$ 枚。此时 $I_{v''}$ 在 $I_w$ 外。
* 从 $w$ 起，每次选择一个旁支满足 $|W\cap U_{v''}|=O_p(A/x)$，并取 $k=n_{v''}-|W\cap A_{v''}|$。能这样选择，因为若 $W$ 与两个孩子的 $U$ 交集均非空，两交集中最小盘必在另一侧静止。它所在柱异于 $W$ 全程不用的柱，所以另一侧交集中的活跃盘只用 $p-2$ 柱，可用第 2 节的盘数界。

上述两种选择的费用都不属于 $P$。在第二种情形，设 $l=n_v-n_{v'}$，则 $|U_{v''}|\ge l-1$，且
$$
 |W\cap A_{v''}|\le M-l+O_p(A/x).
$$
若 $W_{v''}=\varnothing$，则 $l\le1$。若 $f_{v''}\ge f_w$，则 $U_{v''}$ 中至多一枚不属 $W$，故 $l=O_p(A/x)$。这两种情形均由 $|W|=M$ 得到。若 $f_{v''}<f_w$，则 $W\cap A_{v''}$ 中除至多一枚外都在 $W_{v''}$ 中，而 $U_{v''}\subseteq W_{v''}$，所以
$$
 |W\cap A_{v''}|\le 1+M-|U_{v''}|+|W\cap U_{v''}|\le M-l+O_p(A/x).
$$
结合 $n_{v''}\ge n_v-M-1$，得到
$$
 k\ge 2n_v-n_{v'}-2M-O_p(A/x).
$$
到达 $w$ 前的第一种情形也满足该式，因为两个孩子均至少有 $n_v-M-1$ 枚活跃盘。

记路径依次为 $v_0,\ldots,v_R$，深度 $d$ 的旁支取了 $k_d$ 枚，$\sigma_d=\sigma_d(n_{v_d})$。上式给
$$
 \sigma_d(k_d)\ge 2\sigma_{d-1}-\sigma_d-O_p(B/x).
$$
每一旁支都满足 $n-k_d\le d(M+1)+M\le3(d+1)A$。代入 (2)、(3) 并对互不相交的旁支求和，$\sigma_0=0$，故
$$
\begin{aligned}
 1-P/T
 &\ge\sum_{d=1}^R2^{-d}\left(1+(\log 2)(2\sigma_{d-1}-\sigma_d)
                              -O_p((B+(d+1)^2)/x)\right)\\
 &\ge 1-2^{-R}-(\log 2)2^{-R}\sigma_R-O_p(B/x).
\end{aligned}
$$
用 (5) 及 $2^{-R}\le2/x$ 得 $P\le O_p(BT/x)$。

最后，$W$ 有 $M$ 枚在 $I_w$ 全动且只用 $p-1$ 柱。令 $r=((q-1)!M)^{1/(q-1)}$。若 $B=1$，则 $M\ge A-O_p(A/x)$ 给出 $r\ge x-O_p(1)$。若 $B>1$，则 $r=x(1+B/x)^{1/(q-1)}\ge x+B/(2(q-1))$，因为 $B/x\to0$。故对某个 $c'_p>0$，
$$
 P\ge c_{p-1}r^{q-2}2^r
   \ge c'_p x^{q-2} 2^x 2^{B/(2(q-1))}.
$$
与 $P$ 的上界比较，因 $2^{B/(2(q-1))}/B$ 在 $B\ge1$ 时有仅依赖 $p$ 的正下界，得到 $T\ge c_p x^{q-1}2^x$。调小常数即可包含有限个小盘数。对一般 $n$，在 $1,\ldots,n$ 中取归一化比值最小者，其比值已至少为 $c_p$，故 $n$ 的比值也至少为 $c_p$。归纳完成。$\square$

### A89. 五柱整塔步数与构造费用之比趋于一

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱构造的渐近最优性.md)。

#### 1. 目标与记号

记 $d_5(N)$ 为五柱整塔转移最少步数。$\Phi_p(N)$ 为 Frame–Stewart 整塔构造费用，$W_p(n)=(\Phi_p(n+1)-1)/2$。$V_p(n)$ 为从整塔出发，终点须清空起柱及另一指定柱的最少步数。由最大盘首动前、末动后分别得到一次疏散，反向构造则为先疏散、移动最大盘、互换两根禁柱倒放，故 $d_p(n+1)=2V_p(n)+1$。以下证明
$$
 0\le 1-\frac{d_5(N)}{\Phi_5(N)}
   =O\left(\frac{\log^3(2+N)}{N^{1/3}}\right).
 \tag{1}
$$
后续还可以压缩这一误差。本文没有得出所有 $N$ 的等式。

采用[高覆盖稿第 1 节](research/general/五柱高覆盖的渐近排除.md)的差分表和记号。令 $a\ge0$ 为整数，
$$
\begin{gathered}
 s=2^a,\quad B_5(t)=\binom{t+2}3,\quad B_4(t)=\binom{t+1}2,\quad
 K=B_5(a+2)-1,\quad R=B_4(a+2)-1,\\
 C_a=sK-W_5(K),\qquad D=2sR-W_4(R).
\end{gathered}
$$
$W_5(n)$ 的斜率 $s$ 与 $2s$ 两条直线交于 $K$。有
$$
 W_5(K)=s(a^2+3a+4)-1=D+2s-1,\qquad C_{a+1}=sK+C_a.
$$
写 $\Gamma(p,m)$ 为任意起终态间每盘至少移动一次的最少步数，$\Gamma(p,0)=0$。由前引新引理，存在绝对常数 $c_0>0$ 使 $\Gamma(5,m)\ge c_0 x^2 2^x$，$x=(6m)^{1/3}$。因此在五柱中，从一根柱出发把 $m$ 枚分配到任意指定三柱、终态指定到每枚盘，均有构造费用
$$
 U(m)\le C_0\Gamma(5,m).
 \tag{2}
$$
这里 $U(m)$ 取[高覆盖稿第 4 节](research/general/五柱高覆盖的渐近排除.md)的构造上界。若 $B_5(t)<m\le B_5(t+1)$，则 $x=t+O(1)$，该构造至多 $\Phi_5(m)+O((t+1)\log(t+2)2^t)=O(x^2 2^x)$，故 (2) 成立，包括 $U(0)=0$。

#### 2. 两条允许不同平移量的直线

设整数 $c,\delta\ge0$。假定对所有盘数已知
$$
 V_5(n)\ge s(n-c)-C_a .
 \tag{3}
$$
假如
$$
 V_5(n)\ge 2s(n-c-\delta)-C_{a+1}
 \tag{4}
$$
有反例，取最小的 $n$ 及一条最短反例路径。下面所有估计都将对 $c,\delta$ 一致。

按[五柱切分](research/audit84/high.md)取第一枚完成末次移动的终态允许柱底盘，其永久落位步为 $H:u_0\to x_0$。截至 $H$ 已启动含该盘在内的最小 $k+1$ 枚，余下 $r$ 枚为新盘，$n=k+1+r$。含 $H$ 的前段至少 $1+V_5(k)$ 步，在第 $k+1$ 枚首动以前，前 $k$ 枚已经疏散。$H$ 以后新盘不能用 $x_0$，构成四柱疏散，费用 $L$，记 $\Delta=L-2sr+D\ge0$。

任选 $m=\min(k,K+c+\delta)$ 枚已启动且非上述底盘的旧盘，令 $Q$ 为它们在 $H$ 后的总步数。必有
$$
 Q+\Delta<s(m-c-\delta)-C_a\le W_5(K).
 \tag{5}
$$
若 $k\le K+c+\delta$，用前段下界 $1+s(k-c)-C_a$ 及 (4) 的严格反向不等式，得 $Q+\Delta<s(k-c-2\delta)-C_a$。若 $k>K+c+\delta$，用 $k<n$ 的最小性，前段至少 $1+2s(k-c-\delta)-C_{a+1}$，得到 $Q+\Delta<D+2s-1=W_5(K)$。这说明截断盘数也要随平移量一起改变。

**旧盘在 $H$ 后都必须活动。** $H$ 刚结束时，除固定底盘以外没有盘在 $x_0$。两根禁柱最终必须清空。若其余允许柱上有一枚盘从此不动，则其下方至底部也都不动，该柱终态底盘的末次移动早于 $H$，与选取矛盾。因此 $Q\ge\Gamma(5,m)$。

由 (5) 得 $m>K+c+\delta-W_5(K)/s\ge K-O(a^2)$，所以 $(6m)^{1/3}\ge a-O(1)$。对于充分大的 $a$，有绝对常数 $\eta>0$ 使
$$
 \eta sa^2\le Q\le W_5(K)\le 2sa^2 .
 \tag{6}
$$

#### 3. 覆盖次数不得少于 $s/a^{64}$

新盘在两根允许外柱中较早末用者的末步之前及当步，按[高覆盖稿第 1 节](research/general/五柱高覆盖的渐近排除.md)计完整覆盖次数 $b$。外柱是 $x_0$ 以外的四根柱。每次以用齐四根外柱为完成，完成动作兼作下次扫描的首步。由虚拟盘插入，对每个整数 $d\ge0$，
$$
 \Delta\ge2sd-(b+2)\Phi_4(d).
 \tag{7}
$$
设 $b<s/a^{64}$，令 $\lambda=\lfloor\log_2(b+2)\rfloor,\ u=a+1-\lambda$。则 $u\ge64\log_2 a-O(1)$。取 $d=B_4(u)$，由 $\Phi_4(d)=(u-1)2^u+1$ 得
$$
 \Delta\ge s u(u+1)-4s(u-1)-(b+2)\ge s\big(u^2-O(u)\big).
 \tag{8}
$$
若 $b\le a^3$，则 $u=a+O(\log a)$，(5)、(8) 给出 $Q=O(sa\log a)$，与 (6) 矛盾。此项包括完全没有新盘的可能性。

若 $a^3<b<s/a^{64}$，记 $t_0$ 为第一步新盘动作刚结束时，$t_1,\ldots,t_b$ 为各覆盖完成刚结束时，$t_{b+1}$ 为终点。在 $[t_i,t_{i+1}]$ 中取所选旧盘费用最小者。记该费用为 $T$，则
$$
 T\le Q/(b+1)\le 2sa^2/(b+1)=O(s/a),\qquad T=O(a^2 2^u).
$$
取这一段内始终停在 $x_0$ 的所选盘为静止组。以其中最小者为分界，若为空则以 $H$ 固定的底盘为分界。其余所选盘中较小者组成 $Z$，较大者组成 $G$，盘数分别为 $z,g$。整个 $G$ 不能用 $x_0$。这两组盘在区间中都动过。事实上左端在 $x_0$ 上者只有静止组能不动。左端在外的两组分别要为下一覆盖让开。对于末区间，两根允许外柱都在 $t_b$ 或之后使用，未被使用的空闲外柱则是终点须清空的禁柱。

因此 $T\ge\Gamma(5,z)$ 且 $T\ge\Gamma(4,g)$。四柱全动路径下界 $\Gamma(4,g)\ge c_1\sqrt{2g}\,2^{\sqrt{2g}}$ 给
$$
 \sqrt{2g}\le u+2\log_2 a+O(1),\qquad g\le (3/5)u^2
$$
对充分大的 $a$ 一致成立，因为 $(1+2/64)^2/2<3/5$。另一方面，从 $x_0$ 上静止组与 $Z$ 的整塔出发，只重排上方 $z$ 枚到区间左端实际状态，费用至多 $U(z)$，再按真实前段倒放至 $H$。这时该组均小于固定盘，在 $H$ 避开 $x_0,u_0$，构成一次疏散。结合 (3)、(5)、(2) 得
$$
 \Delta<s(g-\delta)+U(z)\le (3/5)su^2+C_0 T.
$$
与 (8) 矛盾。综上，对所有充分大的 $a$，(3) 成立而 (4) 失效必有 $b\ge s/a^{64}$。这一步允许 $\delta=0$。

#### 4. 平移量的选择与归纳

取
$$
 \delta=\delta_a=B_5(\lceil 80\log_2(a+2)\rceil).
$$
在 $t_i$ 处，$1\le i\le b$，记外柱上的所选盘数为 $d_i$。把 $x_0$ 上 $m-d_i$ 枚沿前段倒放至 $H$，由 (3)、(5) 有
$$
 s(m-d_i-c)-C_a\le Q<s(m-c-\delta)-C_a,
$$
所以 $d_i>\delta$。这些外盘在下一段都动过。各段的动作互不重叠，且全动路径下界随盘数不减，故
$$
 Q\ge b\Gamma(5,\delta)\ge \frac{s}{a^{64}}\,c_0 (6\delta)^{2/3}2^{(6\delta)^{1/3}}>2sa^2
$$
对充分大的 $a$ 成立，矛盾。于是在此平移量下，(3) 推出 (4)。

取绝对整数 $a_0$ 足够大。对初值要求 (3) 在 $a=a_0$ 时对所有 $n$ 成立。由 $V_5(n)\ge\Gamma(5,n)$，对固定 $a_0$ 有 $V_5(n)/n\to\infty$，故有整数 $c_{a_0}$ 使 (3) 对所有 $n$ 成立。之后递推 $c_{a+1}=c_a+\delta_a$。因此
$$
 V_5(n)\ge 2^a(n-c_a)-C_a,\qquad c_a=O((a+1)\log^3(a+2)).
 \tag{9}
$$
对给定大 $n$，取 $B_5(a+1)-1<n\le B_5(a+2)-1$。此时 $W_5(n)=2^an-C_a$，且 $a=(6n)^{1/3}+O(1)$，$W_5(n)\asymp a^2 2^a$。与 (9) 相减，再用 $d_5(n+1)=2V_5(n)+1$ 即得 (1)。$\square$

### A90. 五柱的误差压缩至固定盘数

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱的固定盘数误差.md)。

#### 1. 结论

存在绝对非负整数 $c_*$，对所有整塔盘数 $N\ge1$ 有
$$
 \boxed{\quad \Phi_5\big((N-c_*)_+\big)\le d_5(N)\le\Phi_5(N).\quad}
 \tag{1}
$$
其中 $u_+=\max(u,0)$。特别地，
$$
 0\le1-d_5(N)/\Phi_5(N)=O(N^{-2/3}).
 \tag{2}
$$
这是盘数的固定平移。步数的误差上界仍可随 $N$ 增长。没有证明 $c_*=0$，也没有给出可直接用于 120 盘的数值。

更强的归纳命题为，存在绝对整数 $a_1$，对所有 $a\ge a_1$ 和所有整数 $c\ge0$，若
$$
 V_5(n)\ge 2^a(n-c)-C_a\quad(n\ge0),
 \tag{3}
$$
则
$$
 V_5(n)\ge 2^{a+1}(n-c)-C_{a+1}\quad(n\ge0).
 \tag{4}
$$
$C_a$ 沿用渐近最优性稿第 1 节。这里两条直线使用同一 $c$。特别是 $c=0$ 时，证明所有斜率只剩有限多次归纳步骤，尚不知这些步骤的有效范围。

#### 2. 两个外盘数很小的切点

采用[渐近最优性稿第 2 至 3 节](research/general/五柱构造的渐近最优性.md)，令 $\delta=0$。设有 (4) 的最小反例，置 $s=2^a$。仍取 $m=\min(k,K+c)$ 枚旧盘。由该稿，
$$
 b\ge s/a^{64},\qquad Q+\Delta<s(m-c)-C_a .
 \tag{5}
$$
记 $t_i$ 刚完成第 $i$ 次覆盖，$t_{b+1}$ 为终点，$d_i$ 为 $t_i$ 时所选旧盘中在固定柱 $x_0$ 以外的枚数。$F_i$ 记所选盘从 $t_i$ 至终点的费用。对每个 $1\le i\le b$，
$$
 F_i+\Delta<sd_i,\qquad F_i-F_{i+1}\ge\Gamma(5,d_i)\ge d_i\ge1.
 \tag{6}
$$
第一式用 (3) 把 $x_0$ 上的 $m-d_i$ 枚倒放至 $H$，再用 (5)。第二式用外盘下一段全部动过的事实，最后一项由第一式与 $\Delta\ge0$ 给出。

取 $w=64\log_2 a$，
$$
 l=\begin{cases}
 \lfloor s\,2^{-2w}\rfloor,& b<s,\\
 \lfloor s/32\rfloor,& b\ge s,
 \end{cases}
 \qquad M=B_5(\lceil4w\rceil)+2=O(\log^3 a).
$$
有 $l\to\infty$，且 $b\ge4l$。由[五柱全动路径下界](research/general/五柱全动路径的常数比下界.md)，
$$
 \sum_{d>M}\frac1{\Gamma(5,d)}=O(2^{-4w}).
$$
确实，在 $B_5(t)<d\le B_5(t+1)$ 的每组中有 $O(t^2)$ 项，每项至多为 $O(1/(t^2 2^t))$。由于 $\Gamma(5,d)$ 随 $d$ 不减，且 $1+\lfloor F_i/s\rfloor\le d_i$，有
$$
 \int_{F_{i+1}}^{F_i}\frac{du}{\Gamma(5,1+\lfloor u/s\rfloor)}\ge1.
$$
若 $F_l\ge Ms$，对 $1\le i<l$ 求和给出 $l-1\le O(s\,2^{-4w})$，矛盾。故 $F_l<Ms$。在 $[l,2l-1]$ 中一定存在 $i$ 满足 $d_i\le M$，否则 $F_l\ge l\Gamma(5,M)>Ms$。在 $[b-2l+1,b-l]$ 中同理选出 $j$。因此
$$
 d_i,d_j\le M,\quad v=j-i\ge b-4l,\quad F_i<Ms,\quad F_j\ge l .
 \tag{7}
$$

#### 3. 实际疏散费用抵消重排费用

按[高覆盖稿第 3 节](research/general/五柱高覆盖的渐近排除.md)在 $[t_i,t_j]$ 上取最低塔高。静止底段外，比静止底段最小盘小的所选盘为 $Z$，其余为 $G$，盘数为 $z,g$。空底段时用 $H$ 固定的盘作分界。写
$$
 E_*(0)=0,\qquad E_*(d)=1+V_5(d-1)\quad(d\ge1).
$$
令 $U$ 为从 $x_0$ 的 $z$ 盘整塔分配到 $Z$ 在 $t_i$ 的真实三柱状态的构造上界。记 $f_4(g)=W_4(\lfloor g/2\rfloor)+W_4(\lceil g/2\rceil)$。有
$$
 \Delta+v f_4(g)-sg+F_j
 < U-E_*(z+g-d_i)-E_*(z+g-d_j).
 \tag{8}
$$
为核对平移量，静止底段和 $Z$ 先重排再倒放至 $H$，故前段费用至少 $s(m-g-c)-C_a-U$。在最低时刻前后，分别从左端和右端看 $x_0$ 上动过的所选盘，以其中最大者首次离开为止各计一次 $E_*$。不动的底段仍在原处，所以上述两组盘数分别为 $z+g-d_i,z+g-d_j$。$G$ 完全不能进 $x_0$，每个覆盖区间从两根空闲外柱分别疏散，费用至少 $f_4(g)$。这些费用与 $F_j$ 相加再用 (5)，即得 (8)，两边的 $sc$ 完全抵消。

证明 (8) 右端至多为 $o(s)$，且不依赖 $c$。写 $z_0=(z-M)_+$。两个 $E_*$ 都至少为 $E_*(z_0)$。由[渐近最优性稿式 (9)](research/general/五柱构造的渐近最优性.md)，对 $B_5(t)<z\le B_5(t+1)$，
$$
 2E_*(z_0)\ge\Phi_5(z_0)-O((t+1)\log^3(t+2)\,2^t).
$$
这是因为 $z_0\ge1$ 时 $2E_*(z_0)=d_5(z_0)+1$，相应斜率指数至多为 $t$。$z_0=0$ 时不等式也成立。利用[高覆盖稿第 4 节](research/general/五柱高覆盖的渐近排除.md)的构造，以及 $\Phi_5(z)-\Phi_5(z_0)\le M2^t$，得到
$$
 U-2E_*(z_0)\le O\big((M+(t+1)\log^3(t+2))2^t\big).
 \tag{9}
$$
$z=0$ 时右端费用差为零。$t\le a/2$ 时 (9) 为 $o(s)$。若 $t>a/2$，则 $M< B_5(t)-B_5(t-1)$，故 $z_0>B_5(t-1)$。第一项实际启动费用发生在 $t_i$ 以后。先疏散最小 $z_0-1$ 枚再移动最大盘，所得 $E_*(z_0)$ 步的路径中每枚都移动，所以
$$
 c_1t^2 2^t\le\Gamma(5,z_0)\le E_*(z_0)\le F_i<Ms
$$
对某绝对常数 $c_1>0$ 成立。于是 $t\le a+O(\log a)$，且 (9) 至多为
$$
 O\left(\left(\frac{M^2}{a^2}+\frac{M\log^3 a}{a}\right)s\right)=o(s).
$$
注意这里不能直接假设 $z\le K$，因为截断盘数含有任意平移量 $c$。

#### 4. 对照虚拟盘与实际外盘的费用

令 $J(v)=\max_{d\ge0}\{2sd-v\Phi_4(d)\}$，最大值在非负整数上取，取到最大值的一个盘数为 $d_v$。按[高覆盖稿式 (7)](research/general/五柱高覆盖的渐近排除.md)，
$$
 \Delta+v f_4(g)-sg\ge 2s-v-(b+2-v)\Phi_4(d_v).
 \tag{10}
$$
该式只用四柱疏散定理和虚拟盘插入。具体地，$2sh-2vW_4(h)\le J(v)-2s+v$，取 $h=\lfloor g/2\rfloor,\lceil g/2\rceil$ 求平均，再用 $\Delta\ge 2sd_v-(b+2)\Phi_4(d_v)$ 即可。

当 $b<s$，有 $v\ge b/2\ge s\,2^{-w-1}$，可取 $d_v=B_4(\lceil\log_2(2s/v)\rceil)$。由四柱差分表 $\Phi_4(d_v)=O((w+1)2^w)$，故 (10) 至少为 $s-O((4l+2)(w+1)2^w)=s-o(s)$。当 $b\ge s$，有 $v\ge7s/8$。若 $v<s$，可取 $d_v=3$，(10) 至少为 $s-5(4l+2)\ge3s/8-10$。若 $v\ge s$，由 $f_4(g)\ge g$，(8) 左端至少为 $F_j\ge l=\lfloor s/32\rfloor$。

三种情形都与第 3 节的 $o(s)$ 矛盾。所有门槛都独立于 $c$，故 (3) 推出 (4)。

#### 5. 起始斜率与误差

由[渐近最优性稿式 (9)](research/general/五柱构造的渐近最优性.md)，取 $c_*=\max_{0\le a\le a_1}c_a$，其中尚未给定的有限个小斜率可利用 $V_5(n)/n\to\infty$ 逐一取足够大的 $c_a$。于是 (3) 在 $0\le a\le a_1$ 成立，之后由第 4 节归纳得对全部 $a$ 成立。对所有支撑直线取最大并使用 $V_5(n)\ge0$，得 $V_5(n)\ge W_5((n-c_*)_+)$。由整塔恒等式得 (1)。若 $B_5(t)<N\le B_5(t+1)$，则损失至多 $c_*2^t$，而构造费用至少为常数倍的 $t^2 2^t$，故 (2) 成立。$\square$

### A91. 所有固定柱数的构造与最优距离之比

这是我的推断，不是文献里的原话。详见[独立稿](research/general/固定柱数的渐近最优性.md)。

#### 1. 结论和斜率

记 $d_p(N)$ 为 $p$ 根柱上 $N$ 盘整塔转移的最少步数，$\Phi_p(N)$ 为 Frame–Stewart 构造步数。对每个固定整数 $p\ge5$ 存在只依赖 $p$ 的常数 $A_p$，使所有充分大的 $N$ 满足
$$
 \Phi_p\!\left(N-\left\lceil A_p N^{(p-5)/(p-2)}\right\rceil\right)
 \ \le\ d_p(N)\ \le\ \Phi_p(N).
 \tag{1}
$$
并且
$$
 0\le1-\frac{d_p(N)}{\Phi_p(N)}
     =O_p\!\left(N^{-2/(p-2)}\right). \tag{2}
$$
对三、四柱已知整塔最优，以下只讨论 $p\ge5$。本文未得到所有盘数的精确等式。

以 $V_p(n)$ 记从整塔出发清空起柱和另一指定柱的最短疏散步数，记 $W_p(n)=(\Phi_p(n+1)-1)/2$。由最大盘首动前及末动后分别投影为疏散，反向则先疏散、移最大盘、交换两根禁柱倒放，得 $d_p(n+1)=2V_p(n)+1$。

置 $q=p-2$，写
$$
 B_p(j)=\binom{j+p-3}{p-2},\qquad s=2^a,\qquad
 K_p(a)=B_p(a+2)-1,\qquad C_{p,a}=sK_p(a)-W_p(K_p(a)).
$$
在 $B_p(j)<N\le B_p(j+1)$ 时，$\Phi_p(N)-\Phi_p(N-1)=2^j$。因此 $K_p(a)$ 是 $W_p$ 的斜率 $s$ 与 $2s$ 的交点。下文 $K=K_p(a)$，$C=C_{p,a}$，$D=C_{p-1,a+1}$。有
$$
\begin{aligned}
 C_{p,a+1}&=sK+C=2C+D+2s-1,\\
 W_p(K)&=D+2s-1
       =\frac{2s a^{q-1}}{(q-1)!}+O_p(s(a+1)^{q-2}).
\end{aligned}
\tag{3}
$$
第一行的首个等式来自交点。$W_p(K)=D+2s-1$ 在 $a=0$ 时两边为 $p-2$。从 $a$ 到 $a+1$，左边增加 $2s B_{p-1}(a+3)$，右边因 $D$ 增加 $2s(B_{p-1}(a+3)-1)$ 而增加相同数目。最后一项用
$$
 2W_p(K)+1=\sum_{j=0}^{a+1}\binom{j+p-3}{p-3}2^j .
$$
按 $i=a+1-j$ 求和，将二项式换成 $a^{q-1}/(q-1)!$ 时，误差至多 $O_p((i+1)(a+1)^{q-2})$，乘 $2^{-i}$ 后可求和。

我们按 $p$ 归纳证明存在非负非减整数 $c_p(a)=O_p((a+1)^{p-5})$，使对所有 $a,n\ge0$ 有
$$
 V_p(n)\ge 2^a(n-c_p(a))-C_{p,a}. \tag{4}
$$
当 $p=5$ 时用[五柱固定平移](research/general/五柱的固定盘数误差.md)。设 $p\ge6$ 且已对 $p-1$ 证明 (4)。以下所有含 $p$ 的常数也允许依赖该较低柱数结论的常数。

#### 2. 全动路径与多目标分配

记 $\Gamma(p,z)$ 为不指定起终态、每枚盘都至少移动一次的最短路径长度，零盘时为零。由[全动路径稿](research/general/固定柱数全动路径的常数比下界.md)，若 $z\ge1$，$x=(q!z)^{1/q}$，则
$$
 \Gamma(p,z)\ge c'_p x^{q-1}2^x . \tag{5}
$$
该函数随 $z$ 非减，由删盘投影即可验证。

我们还需要把 $z$ 盘整塔按任意逐盘指定的目标分配到 $p-2$ 根柱上，允许目标包括起柱。该费用有构造上界
$$
 U_p(z)\le C'_p\Gamma(p,z). \tag{6}
$$
为证这一点，设 $B_p(t)<z\le B_p(t+1)$。$t$ 充分大时取 $m=B_{p-1}(\lfloor t/2\rfloor)$，此时 $1\le m<z$。选一根异于起柱和全部目标的暂存柱，把最小 $z-m$ 枚整塔移到该柱。剩下 $m$ 枚可在 $p-1$ 柱上以至多 $3m\Phi_{p-1}(m)$ 步分配。具体从大到小处理目标与起柱不同的盘，每次把其上方整塔移至异于起柱和目标的柱，移该盘，再把上方整塔放回。最后递归分配最小 $z-m$ 枚。

本层暂存费用至多 $\Phi_p(z)=O_p(t^{q-1}2^t)$，而 $3m\Phi_{p-1}(m)=O_p(t^{2q-3}2^{t/2})$，也在同一上界内。固定指数 $t$ 的盘数区间长为 $O_p(t^{q-1})$，每次递归减少 $m\asymp_p t^{q-1}$，所以每个指数至多出现常数次。对各层费用求和，连同可逐盘分配的有界小盘数情形，总费 $O_p(x^{q-1}2^x)$。由 (5) 得 (6)，并取 $U_p(0)=0$。

#### 3. 从斜率 $s$ 到 $2s$ 的统一估计

置 $B=c_{p-1}(a+1)=O_p((a+1)^{q-4})$。要证明存在只依赖 $p$ 的整数 $a_0,\delta_0\ge0$，使得当 $a\ge a_0,\ \delta\ge\delta_0$ 时，对任意非负整数 $c$，有
$$
\begin{aligned}
 &V_p(n)\ge s(n-c)-C \quad\text{对所有 }n\text{ 成立}\\
 &\hspace{8mm}\Longrightarrow
 V_p(n)\ge 2s(n-c-B-\delta)-C_{p,a+1}
          \quad\text{对所有 }n\text{ 成立}.
\end{aligned} \tag{7}
$$
反设不存在，则可取 $a\to\infty,\delta\to\infty$ 的序列及相应的 $c$，使前一条下界成立而后一条有反例。对每一组取最少盘数 $n$ 及一条最短反例路径。

在各根终态非空允许柱的底盘中，取末次移动最早者，令该步为 $H:u_0\to x_0$。至此已启动最小的 $k+1$ 枚盘，除刚固定的底盘外称为旧盘。其余 $r$ 枚较大盘尚未启动，称为新盘。于是 $n=k+1+r$。含 $H$ 的前段至少 $1+V_p(k)$ 步，因为第 $k+1$ 枚首动前更小的盘已经疏散。以后新盘不能使用 $x_0$，投影成一次 $p-1$ 柱疏散。记费用为 $L$，由较低柱数的 (4) 有
$$
 \Delta=L-2s(r-B)+D\ge0 .
$$
取任意 $N_0=\min(k,K+c+2B+\delta)$ 枚旧盘，记其在 $H$ 后的总费用为 $Q$。则
$$
 Q+\Delta<s(N_0-c-\delta)-C\le W_p(K)+2sB . \tag{8}
$$
若 $k=N_0$，用前段下界 $1+s(k-c)-C$，代入严格反例及 (3)，得到更强的 $Q+\Delta<s(k-c-2\delta)-C$。若 $k>N_0$，由 $k<n$ 和最小性，用前段下界 $1+2s(k-c-B-\delta)-C_{p,a+1}$，得到 $Q+\Delta<W_p(K)+2sB$，此时右侧两项相等。

所有旧盘在 $H$ 以后都必须移动。$x_0$ 在 $H$ 刚结束时只有固定底盘。两根禁柱终点清空。若其余允许柱上有不动的旧盘，该柱底盘的末次移动就早于 $H$。这与选择矛盾。故 $Q\ge\Gamma(p,N_0)$。由 (8) 也有 $N_0>K-W_p(K)/s\ge K-O_p(a^{q-1})$，所以 $(q!N_0)^{1/q}\ge a-O_p(1)$。结合 (3)、(5)、(8)，有
$$
 Q\ge c''_p\,s a^{q-1},\qquad
 Q+\Delta\le \frac{2s a^{q-1}}{(q-1)!}+O_p(sa^{q-2}) . \tag{9}
$$

#### 4. 新盘覆盖及旧盘余费

新盘使用 $x_0$ 以外的 $p-1$ 根外柱。计到新盘在 $p-3$ 根允许外柱中最早末用的当步。若有允许外柱从未使用，就把计数终点取为 $H$。从新盘第一步起，每用齐一次全部外柱记一次完整覆盖，完成动作兼作下一次扫描首步。设次数为 $b$。

在每个完成动作之前切开，至计数终点共 $b+1$ 个块，另有计数终点以后的尾块。每个块都漏用至少一根外柱，尾块不用前述最早末用的允许柱。对每个非负整数 $d$，把 $d$ 枚虚拟小盘放在新盘之上，每块前至多一次整塔转移，把虚拟塔停在该块不用的柱上，最后停在上述允许柱。这样完成 $r+d$ 枚盘的 $p-1$ 柱疏散。由同一条较低柱数下界 (4) 得
$$
 \Delta\ge2sd-(b+2)\Phi_{p-1}(d). \tag{10}
$$
这一步与 $\Delta$ 的定义使用同一平移量 $B$。

若 $b\ge1$，记各完成动作刚结束时为 $t_1,\ldots,t_b$，另记终点为 $t_{b+1}$。设 $d_i$ 为 $t_i$ 时在外柱的所选旧盘数，$F_i$ 为所选旧盘在 $t_i$ 之后的余费，$F_{b+1}=0$。在 $x_0$ 的 $N_0-d_i$ 枚盘都比固定底盘小。倒放至 $H$ 时，它们避开 $x_0,u_0$，故已完成疏散。由前一条斜率下界及 (8)，
$$
 F_i+\Delta<s(d_i-\delta),\qquad
 F_i-F_{i+1}\ge \Gamma(p,d_i),\qquad d_i>\delta . \tag{11}
$$
第二式因为当前的每根空闲外柱都会在下一覆盖中使用。若已是末段，未再使用的空闲外柱只能是禁柱，终点也要清空。因此这 $d_i$ 枚均须移动。

#### 5. 排除 $b/s$ 趋于零的情形

若有子列满足 $b/s\to0$，置 $u=a+1-\lfloor\log_2(b+2)\rfloor$，则 $u\to\infty$。在 (10) 取 $d=B_{p-1}(u)$，由差分表得
$$
 \Delta\ge\frac{2s u^{q-1}}{(q-1)!}-O_p(su^{q-2}). \tag{12}
$$
这里 $d=u^{q-1}/(q-1)!+O_p(u^{q-2})$，$\Phi_{p-1}(d)=O_p(u^{q-2}2^u)$，且 $(b+2)2^u\le4s$。

当 $b\le a^{q+1}$ 时，$u=a+O_p(\log a)$。由 (9)、(12) 得 $Q=o(sa^{q-1})$，矛盾。以下取 $b>a^{q+1}$，令 $j=\lfloor b/2\rfloor$。由 (11)，
$$
 \int_{F_{i+1}}^{F_i}
 \frac{dt}{\Gamma(p,1+\lfloor t/s\rfloor)}
 \ \ge\ \frac{F_i-F_{i+1}}{\Gamma(p,d_i)}\ \ge1 .
$$
积分尾和有估计
$$
 \sum_{d> B_p(v)+1}\frac1{\Gamma(p,d)}=O_p(2^{-v})\qquad(v\ge1).
 \tag{13}
$$
按 $B_p(l)<d\le B_p(l+1)$ 分组，每组有 $O_p((l+1)^{q-1})$ 项，(5) 的每个下界为 $\Omega_p((l+1)^{q-1}2^l)$，求和即得。若 $F_j\ge s(B_p(2u)+1)$，对 $1\le i<j$ 累计积分，得 $j-1\le O_p(s 2^{-2u})=o(b)$，矛盾。故
$$
 F_j=O_p(su^q).
$$
从 $[t_i,t_{i+1}]$、$j\le i\le b$ 中选所取旧盘费用最少的一段，费用记为 $T$。则
$$
 T=O_p(su^q/b)=O_p(u^q2^u),\qquad T=o(s),
$$
最后一式用 $u\le a+1$ 和 $b>a^{q+1}$。

在该段中取所选旧盘始终停在 $x_0$ 的静止组，以其中最小者为分界。若无静止者，以 $H$ 固定的底盘为分界。其余盘中小于分界的 $z$ 枚和大于分界的 $g$ 枚在本段均移动过，因为左端在外者必须移动。后 $g$ 枚在整段不能用 $x_0$，所以
$$
 \Gamma(p,z)\le T,\qquad \Gamma(p-1,g)\le T .
$$
由较低柱数的全动路径下界，$((q-1)!g)^{1/(q-1)}\le u+O_p(\log u)$，从而 $g\le(1+o(1))u^{q-1}/(q-1)!$。

将静止组和 $z$ 枚较小盘合成 $x_0$ 上的整塔。只需重排上方 $z$ 枚到本段左端的实际位置。该端是新盘动作刚结束时，所选盘至多占 $p-2$ 根柱，故费用至多 $U_p(z)$。再沿真实路径倒放至 $H$，完成这 $N_0-g$ 枚的疏散。因此 $Q\ge s(N_0-g-c)-C-U_p(z)$。由 (6)、(8) 得
$$
 \Delta<s(g-\delta)+U_p(z)
 \le (1+o(1))\frac{s u^{q-1}}{(q-1)!}+O_p(T),
$$
与 (12) 矛盾。

#### 6. 排除其余情形并完成归纳

不存在 $b/s\to0$ 的子列，故有固定 $\epsilon>0$，在所取反例序列的尾部 $b\ge\epsilon s$。仍取 $j=\lfloor b/2\rfloor$。在 (13) 选固定大整数 $v$ 使尾和小于 $\epsilon/4$，沿用第 5 节的积分得 $F_j\le s(B_p(v)+1)$。另一方面由 (11)，
$$
 F_j\ge(b-j+1)\Gamma(p,\delta)\ge(\epsilon s/2)\Gamma(p,\delta).
$$
因 $\delta\to\infty$ 而矛盾。因此存在所需 $a_0,\delta_0$，证明了 (7)。

对 $0\le a\le a_0$ 可先取同一个足够大的整数平移量使 (4) 成立。事实上 $V_p(n)\ge\Gamma(p,n)$，由 (5) 有 $V_p(n)/n\to\infty$，故每个固定斜率只有有限个盘数需要平移补偿。此后取
$$
 c_p(a+1)=c_p(a)+c_{p-1}(a+1)+\delta_0 .
$$
由 (7) 得 (4)，且 $c_p(a)=O_p((a+1)^{q-3})=O_p((a+1)^{p-5})$。

对给定大 $n$ 取 $K_p(a-1)<n\le K_p(a)$，则 $a=(q!n)^{1/q}+O_p(1)$。因平移量非减，对 $n-c_p(a)$ 所有可能需要的斜率 $2^i$、$0\le i\le a$，(4) 均给
$$
 V_p(n)\ge 2^i(n-c_p(a))-C_{p,i}.
$$
取最大得 $V_p(n)\ge W_p(n-c_p(a))$，由 $d_p(n+1)=2V_p(n)+1$ 得 (1)。直接取 $i=a$ 又给 $W_p(n)-V_p(n)\le 2^a c_p(a)$，除以 $W_p(n)\asymp_p 2^a a^{q-1}$ 即得 (2)。$\square$

### A92. 五柱真实最短路在充分大盘数满足递推

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱最终满足递推.md)。

#### 1. 命题和严格反例

存在整数 $N_0$，使对每个 $N\ge N_0$，
$$
 \boxed{\displaystyle
 d_5(N)=\min_{1\le l<N}\{2d_5(l)+d_4(N-l)\}.}
 \tag{1}
$$
右端使用小盘数的**真实最短步数**。本文没有给出 $N_0$ 的有效数值，也没有排除有限范围内存在违反递推的盘数。若某个小盘数更快，递推仍可把这一优势传到无穷多个大盘数。

写 $n=N-1$，用 $d_p(j+1)=2V_p(j)+1$ 及 $V_4=W_4$，等价目标为
$$
 V_5(n)=\min_{0\le h<n}\{1+2V_5(h)+W_4(n-1-h)\}.
 \tag{2}
$$
任取 $h$，先用五柱把最小 $h+1$ 枚整塔移到一根允许柱，在剩余四柱疏散其余盘，得到上界。反设有 $n\to\infty$ 及相应最短路径，使 (2) 左端严格小于右端。下面只用严格违例，无需假定所有更小盘数满足递推。

选 $a$ 使 $K=K_5(a)<n\le K_5(a+1)$。沿用[渐近最优性稿](research/general/五柱构造的渐近最优性.md)的符号 $s=2^a,C_a,D,H,k,r,L,\Delta$，其中 $K_5(a)=B_5(a+2)-1$。$Q$ 取 $H$ 以后**全部** $k$ 枚旧盘的费用，不截断。由前段至少 $1+V_5(k)$ 及 (2) 的严格反向不等式，
$$
 V_5(k)+Q+L<2V_5(h)+W_4(n-1-h)\quad(0\le h<n).
 \tag{3}
$$
这条不等式将在两个不同的 $h$ 处使用。由于 $V_5(n)\le W_5(n)=2sn-C_{a+1}$，用[固定平移](research/general/五柱的固定盘数误差.md)在斜率 $s,2s$ 处给出的两条前段下界，分别得到
$$
 Q+\Delta\le sk-C_a+sc_*,\qquad
 Q+\Delta\le W_5(K)+2sc_* .
 \tag{4}
$$
此处 $c_*$ 是固定的非负整数。第一式给 $k\ge K-O(a^2)$。旧盘在 $H$ 后全部移动，故由全动路径下界，
$$
 Q\ge \eta s a^2\qquad (\eta>0).
 \tag{5}
$$

#### 2. 严格违例需要线性于 $s$ 的覆盖数

用前稿定义的覆盖数 $b$、切点 $t_i$、外盘数 $d_i$ 和余费 $F_i$。在 $1\le i\le b$，若 $d_i=0$，则全体旧盘从该处沿原路径逆行至 $H$，得到一次疏散。于是 $Q\ge V_5(k)$，与 (3) 在 $h=k$ 及 $L\ge W_4(r)$ 矛盾。故
$$
 d_i\ge1,\qquad F_i+\Delta\le s(d_i+2c_*),\qquad
 F_i-F_{i+1}\ge\Gamma(5,d_i)\ge1.
 \tag{6}
$$
中间一式由 (4) 第一式减去固定柱上的盘逆行至 $H$ 的费用下界 $s(k-d_i-c_*)-C_a$ 得到。

若有子列 $b/s\to0$，令 $u=a+1-\lfloor\log_2(b+2)\rfloor\to\infty$。由虚拟盘插入，
$$
 \Delta\ge s(u^2-O(u)).
 \tag{7}
$$
若 $b\le a^4$，则 $u=a+O(\log a)$，(4)、(7) 给 $Q=O(sa\log a)$，违反 (5)。以下只须看 $b>a^4$。

对整数 $v\ge1$，若 $F_l\ge s(2c_*+B_5(v)+2)$ 且 $1\le l\le b$，则
$$
 l-1\le s\sum_{d>B_5(v)}1/\Gamma(5,d)=O(s2^{-v}).
 \tag{8}
$$
事实上在每个区间 $[F_{i+1},F_i]$、$1\le i<l$ 上对 $1/\Gamma(5,\lceil t/s-2c_*\rceil)$ 积分，由 (6) 被积函数至少为 $1/\Gamma(5,d_i)$，故每段积分至少一。尾和按差分表分组，见[固定平移稿第 2 节](research/general/五柱的固定盘数误差.md)。

取 $l=\lfloor b/2\rfloor,\ v=2u$。有 $s2^{-2u}=o(b)$，故 $F_l=O(su^3)$。从 $l$ 起取费用最小的一段 $[t_i,t_{i+1}]$，费用
$$
 T=O(su^3/b)=O(u^3 2^u),\qquad T=o(s).
$$
最后一式由 $u\le a+1$ 及 $b>a^4$ 得出。

按[渐近最优性稿第 3 节](research/general/五柱构造的渐近最优性.md)，以固定柱上静止底段为界，取其余小盘组 $Z$ 和大盘组 $G$，盘数 $z,g$。两组均全动，且 $G$ 仅用四柱。故 $\Gamma(4,g)\le T=O(u^3 2^u)$ 给出 $g\le(1/2+o(1))u^2$。把静止底段和 $Z$ 合成整塔的重排费用上界为 $U(z)\le C_0\Gamma(5,z)\le C_0 T$。用 (4) 第一式减去合塔倒放的费用下界 $s(k-g-c_*)-C_a-U(z)$，得到
$$
 \Delta\le s(g+2c_*)+C_0 T\le(1/2+o(1))s u^2 .
$$
这与 (7) 矛盾。于是沿原违例序列，存在固定 $\beta>0$ 使最终 $b\ge\beta s$。

#### 3. 选取靠近两端的观测并抵消重排成本

取常数 $0<\epsilon<\min(1/8,\beta/100)$，下文还会缩小。令 $l=\lfloor\epsilon s\rfloor$。在 (8) 选足够大的固定 $v$，使右端小于 $\epsilon s/2$，得 $F_l=O_\epsilon(s)$。由 (6)，在各含 $l$ 项的两个区间 $[l,2l-1]$、$[b-2l+1,b-l]$ 中，分别能取到 $i,j$ 使
$$
 d_i,d_j\le M_\epsilon,\quad F_i=O_\epsilon(s),\quad
 F_j\ge l,\quad j-i\ge b-4l\ge\beta s/2.
 \tag{9}
$$
其中 $M_\epsilon$ 是绝对盘数上限，允许依赖 $\epsilon$ 及所取序列的 $\beta$。理由是每段费用至少为该段左端的外盘数，两区间各自的费用和不超过 $F_l$。

这次在整个 $[t_i,t_j]$ 上以最低塔高划分静止组及新的 $Z,G$，仍记 $z,g$ 为两组盘数。特别地 $g\le M_\epsilon$。令 $q_G$ 为 $G$ 在此区间的真实费用。由每次覆盖中 $G$ 每一枚盘都移动，
$$
 q_G\ge (j-i)\Gamma(4,g)\ge \tfrac14(j-i)\Phi_4(g).
 \tag{10}
$$
最后一式用 [Grosu 定理 5](https://arxiv.org/pdf/1508.04272#page=2)。按[固定平移稿第 3 节](research/general/五柱的固定盘数误差.md)，合塔倒放计入真实的 $V_5(k-g)$，并在最低塔高前后各计一次启动费用，得到
$$
 Q\ge V_5(k-g)+q_G+F_j-o_\epsilon(s).
 \tag{11}
$$
为说明误差，$E_*(d)=1+V_5(d-1)$，$E_*(0)=0$。需补的代价至多 $U(z)-2E_*((z-M_\epsilon)_+)$。若 $z$ 的斜率指数为 $t$，由前稿式 (9) 此量至多 $O((M_\epsilon+(t+1)\log^3(t+2))2^t)$。当 $t>a/2$ 时，$\Gamma(5,z-M_\epsilon)\le F_i=O_\epsilon(s)$，故 $t^2 2^t=O_\epsilon(s)$，所得代价为 $o_\epsilon(s)$。$t\le a/2$ 或 $z=0$ 时结论也成立。固定 $\epsilon$ 后才令 $a\to\infty$。

#### 4. 将整段的 $G$ 盘接入四柱路径

**拼接不等式。** 有
$$
 W_4(r+g)\le L+q_G+(4l+4)\Phi_4(g)+6g\Phi_4(g).
 \tag{12}
$$
把 $g$ 枚小盘置于新盘之上，一直使用 $x_0$ 之外的四柱。原新盘动作全部保留。从开头至 $t_i$ 刚结束按虚拟盘法，各完整块前转移一次小塔，最后第 $i$ 次完成动作单列为一块，至多 $i+1$ 次转移。然后把这座塔分配到 $G$ 在 $t_i$ 的真实配置。由大至小逐盘处理，每枚盘至多先暂存更小盘一塔、移动此盘、复原暂存塔，费用不超过 $3g\Phi_4(g)$。当 $g=0$ 时费用为零。

从 $t_i$ 到 $t_j$ 直接使用真实路径在新盘与 $G$ 上的投影。全体旧盘比所有新盘小，$G$ 始终不使用 $x_0$，故投影合法。到 $t_j$ 后，逆用上述构造把 $G$ 聚成一塔。剩余的第 $j$ 块及以后各块连同尾段，至多再转移 $b-j+2$ 次，最后放在允许外柱上。这里第 $j$ 块的首步已经完成，剩余部分仍漏用同一柱。总次数至多 $i+1+b-j+2\le4l+4$。小盘单独转移时下方的新盘不会妨碍。至此得到 $r+g$ 盘四柱疏散，证明 (12)。

当 $g=0$ 时，(12) 只需 $W_4(r)\le L$。当 $g\ge1$ 时，由 (9)、(10)，$q_G\ge(\beta s/8)\Phi_4(g)$。因 $4\epsilon<\beta/8$，且 $g\le M_\epsilon$，对充分大的 $s$，(12) 最后两项之和不超过 $q_G$。所以两种情形都有
$$
 W_4(r+g)\le L+2q_G,\qquad
 \frac{W_4(r)+W_4(r+g)}2\le L+q_G.
 \tag{13}
$$

#### 5. 对两个分割取平均

在 (3) 分别令 $h=k$ 和 $h=k-g$，两式取平均再消去 $V_5(k)$，得到
$$
 Q+L<V_5(k-g)+\frac{W_4(r)+W_4(r+g)}2
 \le V_5(k-g)+L+q_G .
$$
而 (11) 与 $F_j\ge\lfloor\epsilon s\rfloor$ 给出 $Q>V_5(k-g)+q_G$，矛盾。故严格违例不能形成无界序列，(1) 成立。$\square$

### A93. 五柱斜率段中部的最大归一化偏差最终稳定

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱的稳定误差形状.md)。

#### 1. 结论

沿用疏散记号
$$
 V(n)=V_5(n),\quad W(n)=W_5(n),\quad
 s=2^a,\quad K_a=B_5(a+2)-1,\quad
 C_a=sK_a-W(K_a).
$$
则存在非负二进有理数 $\gamma$（分母为二的幂）与固定整数 $M$，使一切充分大的 $a$ 满足
$$
 V(n)=W(n)-2^a\gamma
 \qquad(K_{a-1}+M\le n\le K_a-M).
 \tag{1}
$$
对每个固定整数 $t$，交点附近的值
$$
 P_a(t)=\frac{V(K_a+t)-W(K_a)-2^a t}{2^a}
 \tag{2}
$$
也从某一级起完全相同。其稳定值是 $t$ 的非减函数，相邻增量在 $[0,1]$ 内。五柱猜想对所有盘数成立当且仅当 $\gamma=0$。本文没有确定 $\gamma$ 的值。

#### 2. 归一化的最大偏差

令
$$
 \gamma_a=\max_{n\ge0}\frac{2^a n-C_a-V(n)}{2^a}.
$$
$V(n)/n\to\infty$，故最大值达到。由 $V(K_a)\le W(K_a)$ 和固定盘数误差，可得 $0\le\gamma_a\le c_*$。

取 $l\ge0,\ r\ge0$，令 $n=l+1+r$。整塔分割构造给 $V(n)\le1+2V(l)+W_4(r)$。设 $D=C_{4,a+1}$ 为四柱疏散斜率 $2s$ 的截距，即 $W_4(r)\ge 2sr-D$。由 $C_{a+1}=2C_a+D+2s-1$，有恒等式
$$
\begin{aligned}
 &\frac{2sn-C_{a+1}-(1+2V(l)+W_4(r))}{2s}\\
 &=\frac{sl-C_a-V(l)}s-\frac{W_4(r)-(2sr-D)}{2s}.
\end{aligned}
 \tag{3}
$$
取使 $\gamma_a$ 达到的 $l$，再取 $B_4(a+2)-1\le r\le B_4(a+3)-1$，第二项即为零。故 $\gamma_{a+1}\ge\gamma_a$。

反向，对充分大的 $a$，达到 $\gamma_{a+1}$ 的 $n$ 必然很大。因 $V(n)\ge0$ 且 $\gamma_{a+1}\ge0$，有 $n\ge C_{a+1}/(2s)\to\infty$。故由最终递推，有某个分割使 $V(n)=1+2V(l)+W_4(r)$。代入 (3)，得 $\gamma_{a+1}\le\gamma_a$。因此 $\gamma_a$ 最终等于某个 $\gamma$，它是固定一级的整数除以 $2^a$。若 $\gamma=0$，由单调性对应全部斜率的下界均成立，对其取最大即得 $V=W$。反向由 $V=W$ 也有 $\gamma=0$。

#### 3. 中部等式

选定足够大的 $A$ 和一个达到 $\gamma_A=\gamma$ 的 $l$。由 (3)，将 $l$ 加上从 $B_4(A+2)$ 到 $B_4(A+3)$ 的任意整数，所得都是下一级的达到点。重复使用，且整数区间的和仍为整数区间，得到在 $a>A$ 时达到点覆盖
$$
 [K_{a-1}+l-K_{A-1},\quad K_a+l-K_A].
$$
这里用到 $K_j-K_{j-1}=B_4(j+2)$。取 $M=1+\max(|l-K_{A-1}|,|l-K_A|)$，便得到 (1)。特别地，若存在任意一处真实反例，所有充分大的斜率段除两端固定宽度外都会出现严格差额。

#### 4. 交点附近的稳定

只对 $K_a+t\ge0$ 定义 (2)。由两侧固定平移直线，对任意可取的整数 $u$，
$$
 P_a(u)\ge\max\{-c_*,u-2c_*\}.
 \tag{4}
$$
固定整数 $t$。对充分大的 $a$，$P_a(t)\le t_+$，因构造在交点两侧的斜率分别为 $s,2s$。令 $R=B_4(a+3)-1$。在 $K_{a+1}+t$ 处使用最终递推，写 $l=K_a+u,\ r=R+t-u$。由 $W(K_{a+1})=1+2W(K_a)+W_4(R)$ 得
$$
 P_{a+1}(t)
 =\min_u\left\{
 P_a(u)+\frac{W_4(R+t-u)-W_4(R)-2s(t-u)}{2s}
 \right\}.
 \tag{5}
$$
最小值取遍 $l,r\ge0$ 的整数分割。因 $R$ 是四柱疏散斜率 $2s$ 与 $4s$ 的交点，第二项总是至少 $(t-u)_+$，对于固定 $t,u$ 和充分大的 $a$ 恰等于 $(t-u)_+$。两边相邻的四柱线段长度都趋于无穷。

由 (4)，当 $|u|>2|t|+3c_*+2$ 时，$P_a(u)+(t-u)_+>t_+$。所以对固定 $t$ 及充分大的 $a$，(5) 简化为
$$
 P_{a+1}(t)=\min_{u\ge-K_a}\{P_a(u)+(t-u)_+\}.
 \tag{6}
$$
不仅最小值只需考虑有界 $u$，每个这样的 $u$ 也都满足 (5) 的合法分割条件。

在下一级使用 (6)，取达到 $P_{a+2}(t)$ 的 $u$。它落在上述固定有限范围内，故可同时在这些 $u$ 处再用一次 (6)。于是
$$
 P_{a+2}(t)\ge\min_{v\ge-K_a}\{P_a(v)+(t-v)_+\}=P_{a+1}(t),
$$
因为 $(u-v)_++(t-u)_+\ge(t-v)_+$。反向在 (6) 取 $u=t$。所以 $P_a(t)$ 最终稳定。式 (6) 的右端是若干非减、相邻增量不超过一的函数的最小值，故稳定值也有这两条性质。结合 (1)，稳定值在 $t\le-M$ 时为 $-\gamma$，在 $t\ge M$ 时为 $t-2\gamma$。$\square$

### A94. 固定柱数最终递推与每条最短疏散路径中的整塔

这是我的推断，不是文献里的原话。详见[独立稿](research/general/固定柱数最终满足递推.md)。

#### 1. 命题与记号

记 $d_p(N)$ 为 $p$ 柱 $N$ 盘整塔转移的真实最短步数，$\Phi_p(N)$ 为 Frame–Stewart 构造步数。对每个固定的 $p\ge5$，存在只依赖 $p$ 的整数 $N_p$，使 $N\ge N_p$ 时有
$$
 \boxed{\displaystyle
 d_p(N)=\min_{1\le l<N}\{2d_p(l)+d_{p-1}(N-l)\}.}
 \tag{1}
$$
右边也是**真实最短步数**。如果小盘数中存在更快的解，递推可以把这种优势传到大盘数。本文没有排除这种可能，也没有给出 $N_p$ 的数值。

令 $V_p(n)$ 表示从整塔出发清空起柱和另一根指定柱的最短疏散步数，$W_p(n)=(\Phi_p(n+1)-1)/2$。最大盘首动前与末动后各须疏散一次。反过来，疏散后移动最大盘，交换两根禁柱倒放，即得 $d_p(n+1)=2V_p(n)+1$。令
$$
 R_p(n)=\min_{1\le l\le n}\{d_p(l)+V_{p-1}(n-l)\}.
$$
先把最小 $l$ 盘整塔移到一根允许柱，再在其余柱上疏散，给出 $V_p(n)\le R_p(n)$。(1) 等价于 $V_p(n)=R_p(n)$ 对充分大的 $n$ 成立。

置 $q=p-2$，记
$$
 B_p(t)=\binom{t+p-3}{p-2},\qquad
 x_p(n)=(q!n)^{1/q},\qquad
 a=\lfloor x_p(n)\rfloor,\quad s=2^a,\quad A=\frac{a^{q-1}}{(q-1)!}.
$$
按 [Frame–Stewart 差分公式](https://arxiv.org/pdf/1508.04272#page=2)，在 $B_p(t)<N\le B_p(t+1)$ 时，$\Phi_p(N)-\Phi_p(N-1)=2^t$。这里 $t=x_p(N)+O_p(1)$，每组重数为 $\binom{t+p-3}{p-3}$。因而在 $n-O_p(a^{q-1})\le m\le n+O_p(a^{q-1})$ 的范围内，相邻的 $\Phi_p$、$W_p$ 各自的增量均为 $\asymp_p s$，且
$$
 \begin{aligned}
 \Phi_p(m),W_p(m)&\asymp_p s a^{q-1},\\
 0\le\Phi_p(m)-d_p(m),\ W_p(m)-V_p(m)&\le O_p(s a^{q-3}).
 \end{aligned} \tag{2}
$$
第二行来自[固定柱数的渐近最优性](research/general/固定柱数的渐近最优性.md)。常数允许依赖所取范围的固定倍数。对 $p-1$ 柱用相同估计，四柱时误差直接取零。下文固定 $p$，略去常数的下标。

记 $\Gamma(p,z)$ 为不指定起终态、每枚盘均至少移动一次的最短路径长度。由删盘投影它关于 $z$ 非减。对每个固定 $p\ge4$，有
$$
 \Gamma(p,z)\ge c_p\Phi_p(z),\qquad
 \Phi_p(z)\asymp_p x_p(z)^{p-3}2^{x_p(z)}\quad(z\ge1),
 \tag{3}
$$
其中 $c_p>0$。第一式在四柱用 [Grosu 定理 5](https://arxiv.org/pdf/1508.04272#page=2)，其余用[全动路径稿](research/general/固定柱数全动路径的常数比下界.md)。约定零盘各费用为零。

同时按柱数归纳 (1) 及以下增量界
$$
 V_p(n+1)-V_p(n)\asymp_p 2^{x_p(n)}\qquad(n\to\infty).
 \tag{4}
$$
四柱由 Bousch 定理 $d_4=\Phi_4$ 及差分公式得到。以下固定 $p\ge5$，假设较低柱数已证明 (4)。对当前柱数只在证明 (1) 后才推出 (4)。

#### 2. 接近最优的分割

若 $n\to\infty$，$l+r=n$，$1\le l\le n$，且
$$
 d_p(l)+V_{p-1}(r)\le W_p(n)+o(sa^{q-2}),
 \tag{5}
$$
则
$$
 y=x_{p-1}(r)=a+O(1).
 \tag{6}
$$
特别地，$R_p(n)$ 的所有最优分割都满足 (6)。确实，构造递推给出 $R_p(n)\le W_p(n)$。

先由 $V_{p-1}(r)\ge\Gamma(p-1,r)$ 及 (2)、(3) 得 $y\le a+O(\log a)$，故 $l=n-O(a^{q-1})$。另一方面，任何分割的费用都至少为 $V_p(n)\ge W_p(n)-O(sa^{q-3})$。因此从 (5) 的分割改到任何其他分割，至多节省 $o(sa^{q-2})$。

设 $D=\lceil a^{q-2}\rceil$。若有子列 $y-a\to-\infty$，把 $r$ 增加 $D$，$l$ 减少 $D$。由 (2)，$d_p(l)-d_p(l-D)\gg sD$，而 $x_{p-1}(r+D)-a\to-\infty$，故 $V_{p-1}(r+D)=o(sD)$。这里若 $y\ge a/2$，指数至多增大常数，若 $y<a/2$，增加 $D$ 后指数仍小于 $3a/4$。与至多节省 $o(sD)$ 矛盾。

若有子列 $y-a\to+\infty$，把 $r$ 减少 $D$，$l$ 增加 $D$。此时 $y=a+O(\log a)$，$x_{p-1}(r-D)=y+O(1)$。由较低柱数的 (4)，$V_{p-1}(r)-V_{p-1}(r-D)\gg 2^yD$，而由 (2)，$d_p(l+D)-d_p(l)=O(sD)$。仍然矛盾。故 (6) 成立。

#### 3. 违例的切分与覆盖

反设有 $n\to\infty$ 使 $V_p(n)<R_p(n)$，每次取一条最短疏散路径。沿用[渐近最优性稿第 3、4 节](research/general/固定柱数的渐近最优性.md)的切分。终态非空的允许柱中，选底盘末次移动最早者，记该步 $H:u_0\to x_0$。至此已启动最小 $k+1$ 盘，除刚固定的底盘外称为旧盘。尚未启动的 $r$ 枚大盘称为新盘，$n=k+1+r$。记 $H$ 以后全部旧盘和新盘的费用分别为 $Q,L$。

* 含 $H$ 的前段至少费 $1+V_p(k)$，因为第 $k+1$ 枚盘首动前更小的盘须疏散。
* 旧盘此后均须移动。否则某根允许柱上的底盘已先于 $H$ 永久落位，或某根禁柱未清空。故 $Q\ge\Gamma(p,k)$。
* 新盘只能使用 $x_0$ 以外的 $p-1$ 根外柱，故 $L\ge V_{p-1}(r)$。于是 $x_{p-1}(r)\le a+O(\log a)$，$r=O(a^{q-1})$，$k=n-O(a^{q-1})$，进而 $Q\gg sa^{q-1}$。

取分割 $l=k+1-d$，由严格违例得
$$
 V_p(k)+Q+L<2V_p(k-d)+V_{p-1}(r+d)\qquad(0\le d\le k).
 \tag{7}
$$
在 $0,d$ 两处取平均则
$$
 Q+L<V_p(k-d)+\tfrac12\{V_{p-1}(r)+V_{p-1}(r+d)\}.
 \tag{8}
$$

按新盘动作扫描，用齐外柱一次记为一次完整覆盖，完成动作兼作下一次扫描首步。计到新盘在 $p-3$ 根允许外柱中最早末用的一根的末用当步。若某根允许外柱从未被新盘使用，计数为零。记次数为 $b$，完成动作刚结束时为 $t_1,\ldots,t_b$，又令 $t_{b+1}$ 为路径终点。每次在完成动作之前切开，到计数终点得 $b+1$ 块，此后为尾块。各块均漏用某根外柱，尾块漏用上述允许柱。给新盘加一座 $d$ 盘小塔，每块前至多转移一次，停在该块漏用的柱上，最后停在上述允许柱上。由此
$$
 V_{p-1}(r+d)\le L+(b+2)\Phi_{p-1}(d)\qquad(d\ge0).
 \tag{9}
$$
若某根允许外柱从未使用，直接把小塔停在那里即可。

置
$$
 u=\max(1,a+1-\lfloor\log_2(b+2)\rfloor),\qquad d=B_{p-1}(u).
$$
当 $u\to\infty$ 时
$$
 d\sim u^{q-1}/(q-1)!,\qquad (b+2)\Phi_{p-1}(d)=O(su^{q-2}).
 \tag{10}
$$
若 $b\le a^{q+1}$，则 $u=a+O(\log a)$，$d\sim A$。由 (9)、(10)、$L\le W_p(n)$ 及 (3) 得 $x_{p-1}(r+d)\le a+O(\log a)$，故 $r=o(A)$。此时 (2) 给出 $V_p(k)\ge W_p(n)-o(sA)$，与 $V_p(n)\ge1+V_p(k)+Q$ 及 $Q\gg sA$ 矛盾。因此以后可取
$$
 b>a^{q+1}.
 \tag{11}
$$

#### 4. 区间内的合塔

对 $1\le i\le b$，令 $d_i$ 为 $t_i$ 时在外柱的旧盘数，$F_i$ 为 $t_i$ 以后旧盘的费用，$F_{b+1}=0$。左端在外柱的旧盘在 $[t_i,t_{i+1}]$ 内均须移动。因为新盘在 $t_i$ 刚使用的两根柱无旧盘，其余柱在下次覆盖中都要使用。若是末段，未再使用的空闲外柱只能是禁柱，终点须清空。又 $x_0$ 上的旧盘从 $t_i$ 倒放至 $H$ 时避开 $x_0,u_0$，已完成疏散。因此
$$
 F_i-F_{i+1}\ge\Gamma(p,d_i),\qquad Q-F_i\ge V_p(k-d_i).
 \tag{12}
$$
由 (7) 在 $d=0$ 及 $L\ge V_{p-1}(r)$，$Q<V_p(k)$，故 $d_i\ge1$。

对 $1\le i<j\le b+1$，取 $[t_i,t_j]$ 中 $x_0$ 上旧盘数的最小值。相应的底段全程静止，否则某步之后盘数更小。取此段最小盘为分界，底段为空时取 $H$ 固定的底盘。其余旧盘中比分界小的为 $Z$，大的为 $G$，记盘数 $z,g$。两组都全动，$G$ 组不能使用 $x_0$。记 $U_p(z)$ 为把整塔重排到任意指定的至多 $p-2$ 根柱上的任意配置的统一构造上界。由[渐近最优性稿式 (6)](research/general/固定柱数的渐近最优性.md)，可以取 $U_p(z)=O(\Gamma(p,z))$，第 7 节会给出更精细的上界。

在 $t_i$ 时旧盘至多占 $p-2$ 根柱。把静止底段和 $Z$ 组在 $x_0$ 上合成一塔，只需把上方 $z$ 盘重排到 $t_i$ 的实际配置，再倒放至 $H$。这些盘均比 $H$ 固定的盘小，故得到一次疏散。于是
$$
 Q-F_i\ge V_p(k-g)-U_p(z).
 \tag{13}
$$
特别地，若 $j=i+1$ 且该段旧盘费为 $T$，则
$$
 \Gamma(p-1,g)\le T,\qquad U_p(z)=O(T).
 \tag{14}
$$

#### 5. 反例中的 $r$ 接近最优分割

先取旧盘费用最少的一段 $[t_i,t_{i+1}]$。由 (2)、(11)，
$$
 T\le Q/b=O(sa^{q-1}/b)=o(s),\qquad
 g=O((u+\log a)^{q-1}).
 \tag{15}
$$
第二式用 (3)、(14) 及 $s/b=O(2^u)$。下面证明
$$
 u^{q-1}=o(a^{q-2}).
 \tag{16}
$$
否则取子列 $u^{q-1}\ge c a^{q-2}$，则 $u/\log a\to\infty$。由 (15) 和 $\Gamma(p-1,g)\le O(a^{q-1}2^u)$ 得 $x_{p-1}(g)\le u+O(\log a)$，故 $g\le(1+o(1))d$，其中 $d=B_{p-1}(u)$。由于 $d,g=O(a^{q-1})$，均小于 $k$。在 (7) 取此 $d$，用 (9)、(10)、(13) 和 (14) 得
$$
 V_p(k)+V_p(k-g)-2V_p(k-d)
 < O(su^{q-2})+O(T)=o(sd).
 \tag{17}
$$
反之，由 (2)，把左边换成相应的 $W_p$ 总误差仅 $O(sa^{q-3})=o(sd)$。其中 $W_p(k)-W_p(k-d)\gg sd$，而 $W_p(k-g)-W_p(k-d)\ge-O(s(g-d)_+)\ge-o(sd)$，矛盾。故 (16) 成立。

由 (15)、(16)，$g=o(a^{q-2})$。因此 (2) 给出 $V_p(k-g)\ge V_p(k)-o(sa^{q-2})$。用 (13)、(14) 代入总费用，
$$
 \begin{aligned}
 W_p(n)&\ge1+V_p(k)+Q+L\\
       &\ge d_p(k+1)+V_{p-1}(r)-o(sa^{q-2}).
 \end{aligned}
$$
由第 2 节可知 $x_{p-1}(r)=a+O(1)$。于是对任意固定 $C_0>0$ 和 $0\le h\le C_0a^{q-2}$，由较低柱数的 (4) 有
$$
 V_{p-1}(r+h+1)-V_{p-1}(r+h)\asymp s .
 \tag{18}
$$

#### 6. 覆盖数至少是 $s$ 的固定倍数

先证明存在固定 $C>0$ 使
$$
 F_i\le Cs d_i\qquad(1\le i\le b).
 \tag{19}
$$
若 $d_i\le a^{q-2}$，用 (8) 在 $d=d_i$，再用 (12) 和 $L\ge V_{p-1}(r)$，得
$$
 F_i<\tfrac12(V_{p-1}(r+d_i)-V_{p-1}(r))=O(sd_i).
$$
这一步用 (18)，消去了当前柱数的近似误差。若 $d_i>a^{q-2}$，用 $Q<V_p(k)$ 和 (12)，有 $F_i<V_p(k)-V_p(k-d_i)$。当 $d_i\le a^{q-1}$ 时，(2) 给出 $O(s(d_i+a^{q-3}))=O(sd_i)$。更大的 $d_i$ 直接用 $F_i\le W_p(n)$ 即可。

由 (3) 分组求和得 $\sum_{d>B_p(v)}1/\Gamma(p,d)=O(2^{-v})$。实际上第 $t$ 组有 $O((t+1)^{q-1})$ 项，每项为 $O(2^{-t}(t+1)^{1-q})$。若 $F_l\ge Cs(B_p(v)+1)$，则对 $1\le i<l$ 由 (12)、(19) 有
$$
 \int_{F_{i+1}}^{F_i}\frac{dt}{\Gamma(p,\lceil t/(Cs)\rceil)}
 \ge\frac{F_i-F_{i+1}}{\Gamma(p,d_i)}\ge1.
$$
故
$$
 l-1\le O(s2^{-v}). \tag{20}
$$

若有子列 $b/s\to0$，则 $u\to\infty$。取 $l=\lfloor b/2\rfloor$ 和 $v=2u$，有 $s2^{-2u}=o(b)$，故 $F_l=O(su^q)$。在 $l\le i\le b$ 中取旧盘费用最少的一段，有
$$
 T=O(su^q/b)=O(u^q2^u),\qquad T=o(s)
$$
（用 (11)）。由 (3)、(14)，这一段的 $G$ 满足 $x_{p-1}(g)\le u+O(\log u)$，故 $g\le(1+o(1))d$，其中仍取 $d=B_{p-1}(u)$。由 (16)，$d,g=o(a^{q-2})$。在 (8) 的分割参数处用 $g$，虚拟盘插入 (9) 处用 $d$。再结合 (10)、(13)、(14)，得
$$
 V_{p-1}(r+d)-\tfrac12\{V_{p-1}(r)+V_{p-1}(r+g)\}
 \le O(su^{q-2})+O(T)=o(sd).
$$
然而 (18) 给 $V_{p-1}(r+d)-V_{p-1}(r)\gg sd$，以及 $V_{p-1}(r+d)-V_{p-1}(r+g)\ge-o(sd)$。矛盾。因此沿原反例序列有某个 $\beta>0$ 使最终
$$
 b\ge\beta s .
 \tag{21}
$$

#### 7. 两端的启动费用与重排费用

先给出第 4 节所用的重排构造。若 $B_p(t)<z\le B_p(t+1)$，则可以取
$$
 U_p(z)\le\Phi_p(z)+O((t+1)^{q-2}\log(t+2)2^t).
 \tag{22}
$$
这是[五柱高覆盖稿第 4 节](research/general/五柱高覆盖的渐近排除.md)的同一构造。按差分表有标准分割
$$
 z=l_0+m_0,\quad
 B_p(t-1)\le l_0\le B_p(t),\quad
 B_{p-1}(t)\le m_0\le B_{p-1}(t+1),\quad
 \Phi_p(z)=2\Phi_p(l_0)+\Phi_{p-1}(m_0)
$$
（$t\ge1$）。两区间的端点相加恰得 $B_p(t),B_p(t+1)$。费用等式在下端由每个斜率的重数相加得到，区间内无论加在哪边每枚均增 $2^t$。

当 $t$ 充分大时取 $h=\lceil(q-1)\log_2(t+1)\rceil$，$m=B_{p-1}(t-h)$，$l=z-m$。在所有目标和起柱以外另选一柱，把最小 $l$ 盘整塔移至该柱。在其余 $p-1$ 柱上用至多 $3m\Phi_{p-1}(m)$ 步分配 $m$ 枚大盘。从大到小处理目标异于起柱的盘，每次先移开上方整塔，移动该盘，再把上方塔移回。最后递归分配暂存的 $l$ 盘。因此
$$
 \begin{aligned}
 U_p(z)-\Phi_p(z)
 &\le U_p(l)-\Phi_p(l)+2(m_0-m)2^t+3m\Phi_{p-1}(m)\\
 &\le U_p(l)-\Phi_p(l)+O(t^{q-2}\log(t+2)2^t).
 \end{aligned}
$$
第二行用 $m_0-m=O(t^{q-2}\log(t+2))$ 及 $m\Phi_{p-1}(m)=O(t^{2q-3}2^{t-h})$。每次减少 $m\asymp t^{q-1}$ 枚，故同一指数至多出现常数次。求和即得 (22)，有界小盘数用逐盘分配并入常数。取 $U_p(0)=0$。

选固定 $0<\epsilon<\min(\beta/16,c_{p-1}\beta/16)$，其中 $c_{p-1}$ 如 (3)。令 $w=\lfloor\epsilon s\rfloor$。在 (20) 取充分大的固定整数 $v$，使右端小于 $\epsilon s/2$，得 $F_w=O_\epsilon(s)$。由 (12) 及 $\Gamma(p,d)\ge d$，在 $[w,2w-1]$ 和 $[b-2w+1,b-w]$ 中各取一个切点 $i,j$，使
$$
 d_i,d_j\le M_\epsilon,\quad F_i=O_\epsilon(s),\quad
 F_j\ge w,\quad j-i\ge b-4w\ge\beta s/2 .
 \tag{23}
$$
这里 $M_\epsilon$ 是固定整数。两区间各自的 $d_i$ 之和至多为 $F_w$，故可按平均选取。$F_j\ge w$ 用每个区间至少一步。

对整个 $[t_i,t_j]$ 作第 4 节的最低塔高划分。仍写 $z,g$ 为两组盘数，$g\le\min(d_i,d_j)$。令 $Q_G$ 为此区间内 $G$ 的真实费用。由于 $G$ 在每次覆盖均全动且只用外柱，
$$
 Q_G\ge(j-i)\Gamma(p-1,g)\ge c_{p-1}(\beta s/2)\Phi_{p-1}(g).
 \tag{24}
$$
记 $E(0)=0$，$E(h)=1+V_p(h-1)$（$h\ge1$）。从 $t_i$ 至最低时刻，$x_0$ 上原有的 $z+g-d_i$ 枚非静止盘须全部离开，直到其中最大者首动至少付 $E(z+g-d_i)$ 步。自 $t_j$ 倒放至最低时刻同理得 $E(z+g-d_j)$。这些费用均来自 $Z$，两段不重叠。写 $z_0=(z-M_\epsilon)_+$，用 $E$ 的单调性及 (13) 得
$$
 Q\ge V_p(k-g)+Q_G+F_j+2E(z_0)-U_p(z).
 \tag{25}
$$
我们有
$$
 U_p(z)-2E(z_0)\le o_\epsilon(s).
 \tag{26}
$$
若 $z=0$ 直接成立。否则按 (22) 取 $t$。由 $2E(z_0)\ge d_p(z_0)$、(2) 及 $\Phi_p(z)-\Phi_p(z_0)\le M_\epsilon2^t$，
$$
 U_p(z)-2E(z_0)
 \le O_\epsilon((t+1)^{q-2}\log(t+2)2^t).
$$
这里 (2) 应用于盘数 $z_0$ 自己的指数，对有界小盘数放大常数。当 $t\le a/2$ 时上式已足够。若 $t>a/2$，则 $z_0>B_p(t-1)$，故由 (3) 及第一段实际启动费用
$$
 t^{q-1}2^t\ll\Gamma(p,z_0)\le E(z_0)\le F_i=O_\epsilon(s).
$$
中间第一处不等式用先疏散最小 $z_0-1$ 枚再动最大盘即为全动路径。因此 (26) 成立。

#### 8. 拼接并完成归纳

将 $G$ 在 $[t_i,t_j]$ 内的动作直接接入新盘的 $p-1$ 柱路径，得到
$$
 V_{p-1}(r+g)\le L+Q_G+(4w+4+6g)\Phi_{p-1}(g).
 \tag{27}
$$
具体地，先把 $g$ 枚小盘置于新盘上方，保留新盘所有动作。从开头到 $t_i$ 刚结束按虚拟盘法转移小塔，完成第 $i$ 次覆盖的动作单独成块，至多 $i+1$ 次转移。用逐盘法至多 $3g\Phi_{p-1}(g)$ 步把小塔重排到 $G$ 在 $t_i$ 的真实配置。中间一段直接投影到 $G$ 与全部新盘。$G$ 比新盘小，且全程不能进入 $x_0$，投影合法。到 $t_j$ 后逆用逐盘法聚成一塔。第 $j$ 次完成动作后原块剩余部分仍漏用原来漏用的柱，此后至尾块最多再转移 $b-j+2$ 次，最后停在允许外柱。小塔转移时大盘均不妨碍。两侧转移总次数不超过 $4w+4$，得 (27)。

由于 $g\le M_\epsilon$，由 (24) 和 $\epsilon$ 的选择，对充分大的 $s$，(27) 最后一项不超过 $Q_G$。$g=0$ 时两者都为零。结合 $V_{p-1}(r)\le L$，有
$$
 \tfrac12\{V_{p-1}(r)+V_{p-1}(r+g)\}\le L+Q_G .
$$
于是在 (8) 取 $d=g$ 得 $Q<V_p(k-g)+Q_G$，与 (23)、(25)、(26) 矛盾。故 $V_p(n)=R_p(n)$ 对充分大的 $n$ 成立。

最后取 $R_p(n)$ 和 $R_p(n+1)$ 的任意最优分割，分别固定各自的 $l$ 去比较相邻两值。由第 2 节，两个分割的 $r$ 都有 $x_{p-1}(r)=a+O(1)$，故 $r\ge1$，固定 $l$ 在相邻盘数上均可行。用较低柱数的 (4) 给出增量的上、下界，得 $R_p(n+1)-R_p(n)\asymp s$。这就证明了当前柱数的 (4)，完成归纳。$\square$

#### 9. 任意最短疏散路径上的整塔切点

对固定 $p\ge5$ 及充分大的 $n$，在**每一条**最短疏散路径上，都有某个 $t_i$ 使 $d_i=0$。在这个切点，最小的 $k+1$ 枚已经叠成 $x_0$ 上的整塔，随后不再移动。仅由它们组成的投影和由较大 $r$ 枚组成的投影，分别是最短的 $p$ 柱整塔转移及 $p-1$ 柱疏散。二者可按先小后大的顺序执行，原路径中两组的动作不一定先后分开。

证明时反设存在无界序列及最短路径没有这样的切点。因为 $V_p(n)\le R_p(n)$，(7)、(8) 把严格小于改成不大于后仍成立。第 3 节排除小覆盖数只用构造上界与全动路径下界。第 4 节的 $d_i\ge1$ 现在直接由反设得到。第 5 节 (17) 改为非严格后，上界仍是 $o(sd)$，但下界至少为 $sd$ 的正倍数。第 6 节中 (19) 仍成立，最后的比较也仍是 $o(sd)$ 与正倍数的矛盾。因此可用第 7、8 节得到
$$
 Q\le V_p(k-g)+Q_G,\qquad
 Q\ge V_p(k-g)+Q_G+\lfloor\epsilon s\rfloor-o_\epsilon(s),
$$
矛盾。故存在所述切点。

在 $d_i=0$ 处，全体旧盘已在 $x_0$，所以 $H$ 固定的盘必为第 $k+1$ 枚。由 (12) 有 $Q-F_i\ge V_p(k)$。另一方面 $V_p(n)\le1+2V_p(k)+V_{p-1}(r)$，而含 $H$ 的前段至少 $1+V_p(k)$，新盘至少 $V_{p-1}(r)$。三项均须取等且 $F_i=0$。新盘始终没有用过 $x_0$，故删去所有新盘动作后先执行整塔投影，再保持小塔不动执行新盘投影，仍合法且等长。$\square$

### A95. 两次覆盖的逐步预算至 $k+r\le94$

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-two.md)。在斜率 64 的最小反例下，$r\le11$ 已由 A65 排除，其余按下文核验。

#### 1. 观察点的选取

将三个非尾块和尾块依次编号 $0,1,2,3$，其新盘长度下界记为 $\ell_0,\ell_1,\ell_2,\ell_3$，停柱（本块未用柱）依次记为 $a,p,c,y$。相邻停柱不同。非尾块的首步就是原时刻 $t_j$ 的对应动作。每个非尾块都只用三柱，除非长度仅一，停柱唯一。长度一时若有多种选择，任选一个未用柱即可。新盘相邻动作的柱对不同，否则同一盘往返可删。

给每个非尾块选出下列允许观察点，动作序号从 1 开始，观察都在动作刚结束时。

* 第 0 块若 $\ell_0\ge3$，用第 2 至第 $\ell_0-1$ 步。否则只取第 1 步。
* 第 1、2 块从第 1 步用至第 $\max(1,\ell_j-1)$ 步。

在观察处，旧盘只能在 $x$、本块停柱 $W$ 和另一根空闲外柱 $F$ 上。称 $F$ 为空闲活动柱，柱上的所选盘数记为 $f$。尾段的右观察只取一处。

* 若 $\ell_3\ge3$，取**尾段第二步**刚结束，停柱为 $y$。前两步合用除 $y$ 外的三根柱，所以第三块停柱 $c$ 已被使用，即使尾段第一步没有用 $c$ 也一样。由于第三步必用第二步的空闲活动柱，该柱上的 $f$ 枚旧盘向后另需至少 $V(f)$ 步。
* 若 $\ell_3<3$，取**整条路径终点**，将 $y,z$ 分别当作 $W,F$。这时不再加任何后续费用，无论实际尾段多长。

任取相邻两块各一处允许观察，形成一个区间。**两端外柱盘组的投影条件**如下。

1. 若右观察在非尾块中，从左观察至下一块首步已完整覆盖四根外柱。若左块至少两步，用相邻两步合用三柱，再由完成动作补入停柱。若左块仅一步，完成动作补入两根未用柱。若右观察是尾段第二步，从左观察至 $T$ 含有 $y$ 的末用，尾段前两步合用其余三柱，仍完整覆盖。
2. 若右观察是终点，左端每根占有旧盘的外柱或在此后被使用，或属于 $A,B$ 而在终点清空。后者直接正放到终点也是疏散。右端的 $y,z$ 都在左观察或之后用过，故反向同样可以疏散。这里不要求尾段首步必使用 $c$。
3. 始终在外柱的任一批旧盘均可用[高度递推稿](research/next64/height.md)第 1 节的四柱下界 $J$。两端允许的二元支撑不同时，直接用该稿所引引理。若二元支撑相同且有完整覆盖，则截至从左观察开始首次完成覆盖的动作，此时原批全部动过，右端支撑已与左端不同。若右观察为终点且左端支撑也是 $\{y,z\}$，也可直接截至最后一步新盘动作，因为 $y,z$ 都已用过，末动作使用其中至少一柱。

#### 2. 四柱中的停柱转移

以下 $V,E,X,J,C_5$ 与高度递推稿相同。$D,R,Y$ 用[双向区间稿第 2 节](research/next64/height-edge.md)的加强值。令
$$
V_4(d)=(\Phi_4(d+1)-1)/2,\qquad
X_4(t,f)=\min_{0\le i\le\min(t,f)}\{V_4(i)+V_4(t-i)\}.
$$
在本区间始终只用外柱的 $t$ 枚盘中，至多 $f$ 枚从空闲活动柱出发，余下从停柱出发。分别应用第 1 节的外柱疏散条件，得 $X_4(t,f)$。对右端空闲活动柱数量 $f'$ 也有逆向的 $X_4(t,f')$。

此外，至少 $h=(t-f-f')_+$ 枚同时从左停柱出发、到达右停柱。停柱不同，这 $h$ 枚单独投影构成一次完整四柱整塔转移。剩余 $t-h$ 枚用 $J(t-h)$。据此取
$$
G(t,f,f')=\max\{J(t),X_4(t,f),X_4(t,f'),\Phi_4(h)+J(t-h)\}.
$$
程序对 $0\le f'\le5$ 分别计算。对 $f'\ge6$ 合并为一档，只取 $\max\{J(t),X_4(t,f)\}$。尾段若在第二步观察，最后追加的 $V(f')$ 在此档也只用 $V(6)$。

#### 3. 逐步预算

设当前非尾块为第 $j$ 块，固定下一块的某个允许观察以及其 $f'$ 档。对当前块每一处允许观察，取高度递推稿第 3 节的 $g,a,i,t$。这里 $a$ 用作盘数，表示左端在 $x$ 上且后来在本区间动过的盘数，不再指首块停柱。$g$ 为左端 $x$ 上的盘数，$i$ 为左端在外而在区间内进入过 $x$ 的盘数，故 $t=m-g-i$。枚举 $0\le f\le m-g$。取
$$
\begin{aligned}
p_0&=\max\left\{V(g)+S_j(m-g),\
\max_{0\le l\le i}
 [V(g+l)+S_j(m-g-l)-C_5(a+l)]\right\},\\
B_f&=V(f)+V(m-g-f),\\
c&=R(a)+\max\{B_f,\ Y(i)+G(t,f,f')\}.
\end{aligned}
$$
这里 $S_j$ 以加强后的 $D,R,Y$ 由原观察递推。它对当前块内部的观察仍成立，理由同[移位稿第 2 节](research/next64/height-long.md)。第 0 块 $S_0=0$。两根外柱若可逆放疏散，其费用可同 $x$ 上 $g$ 枚倒放至 $H$ 的费用相加。于是另取
$$
p=\max\{p_0,V(g)+U\},\quad
U=
\begin{cases}
B_f,&j=1,2,\\
V(f),&j=0,\ \ell_0\ge3,\\
0,&j=0,\ \ell_0<3 .
\end{cases}
$$
因此 $p$ 是从 $H$ 到当前观察的费用下界，$c$ 是从当前观察到下一块固定观察的费用下界。二者是一对。程序对每个 $f,f'$ 枚举所有这种数对。若另一对的两项均不大于此对，丢弃此对只会放松要求。

固定累计费用预算 $M$，要求从 $H$ 到下一块的固定观察不超过 $M$。假设已对当前块任一允许观察及各个 $f$ 档得到累计费用下界，以此初始化 $q(f)$。第 0 块初值取零。扫描当前块时，定义
$$
d(f)=\min\{\max(q(f),p):\ (p,c)\text{ 为该档数对},\
\max(q(f),p)+c\le M\}.
$$
集合空时记为无穷。若还要处理当前块的下一处观察，更新
$$
q_{\rm next}(i)=\min_f\{d(f)+\tau(f,i)\},
$$
其中 $\tau$ 见[区间内费用稿第 2 节](research/next64/height-three.md)，利用相邻动作之间两根空闲活动柱的盘数。每一步都保留下界，因为任何真实路径在相应观察处都满足一组候选约束。$c$ 在每次观察时只检查剩余预算，不跨观察累加，故没有把重叠区间的费用重复计入。

若某一步全部 $d(f)$ 均为无穷，则预算不可能。放宽 $M$ 只会使可选数对增多、累计下界不增。用二分法求没有被排除的最小预算，得到下一块该档任一允许观察的下界。即使各处允许观察不能同时取等，逐处使用仍然有效。

处理完前三块后，用第 1 节的尾段规则，取所有终档下界的最小值。也可直接使用原观察的 $F_3(m)$，两者取大即为 $Q$ 的下界。

#### 4. 长度与复算

各 $r$ 的长度和 $L$ 下界逐项采用[两次覆盖稿第 2 节](research/next64/two.md)及[长度补充第 1 节](research/next64/two-more.md)。[核验器](research/next64/check_height_two.cjs)的 **shapes** 函数单独实现这两份稿件的条件，使用 $h=0$ 和 $h>0$ 两种启动分类，没有调用先前的旧盘权重。

在仓库根目录先运行 `python -B research/next64/check_height_split.py`，然后运行 `node research/next64/check_height_two.cjs`。程序枚举 $0\le m\le94-r$。每档预算检查到 1100，若全被排除则使用 1101 作为下界。数对生成时忽略 $p+c>1100$ 者不会影响任何受检预算。费用构造的整数范围同[双向区间稿第 4 节](research/next64/height-edge.md)，盘数表扩至 83。

下表末列是 $32m-1249+64r-1344-L_{\min}$ 减去本次使用的旧盘下界的最大值。若原 $F_3$ 已足够，程序直接采用它，故表中的零不代表最强估计可以取等。

| $r$ | 长度条件和旧盘数的组合数 | 最大差额 |
|---:|---:|---:|
| 12 | 14691 | 0 |
| 13 | 21402 | 0 |
| 14 | 26487 | 0 |
| 15 | 21120 | 0 |
| 16 | 10428 | $-4$ |
| 17 | 3276 | $-2$ |

所有组合均达到所需下界。$\square$

### A96. 三四次覆盖至 $k+r\le92$

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-advanced.md)。以每盘至多移动 63 次为前提。

#### 1. 记号和两项加强

沿用区间费用补充中的 $V,E,T,X,J,C,D,R,Y$。$T$ 在此处带盘数参数时是五柱整塔转移下界。$W(n)=(\Phi_4(n+1)-1)/2$ 是四柱疏散下界。$\Phi_4$ 取四柱整塔的最优费用。用以下两处改动重算该稿的 $F_j,S_j$。

1. $R(n)$ 的第二项改为
   $$
    \min_{0\le q\le n}\max\{D(q)+2E(n-q),E(n)+n-q\}.
   $$
   这沿用三四次覆盖稿第 1 节。最大盘首离 $x$ 时其余盘也已全部离开，终点仍在 $x$ 的 $n-q$ 枚每枚还须至少一步。
2. $Y(y)$ 改为
   $$
    \max\left\{X(y),\min_{0\le q\le y}
       \left[D(q)+2(y-q)+(y-q-4)_+\right]\right\}.
   $$
   同时在 $S$ 的公式中将 $2y$ 改为 $2y+(y-4)_+$。理由是左端在外柱、访问 $x$ 后又回到外柱的盘中，只有四种起终柱对。固定一对时，恰走两步的盘必经 $x$，至多一枚。若两端柱不同，较小盘先到 $x$，必须先到终柱让开 $x$，从而挡住较大盘。若两端同柱，在本区间内该柱必须腾空，届时这两枚盘都须在 $x$，较小者反而挡住较大者进入。两端同柱而只要求终点腾空的情形不发生，因为右端已在该柱。因此除至多四枚外，每枚至少三步。这里对 $Y$ 中的 $q$ 枚仍按从终点 $x$ 倒放取 $D(q)$。

#### 2. 整段不访问 $x$ 的盘

从第零块开始编号。第 $j$ 块第一步刚结束时为 $t_j$，$j=0,\ldots,b$，$t_{b+1}$ 取真实终点。每块漏用的柱称为停柱。在块内每个新盘动作处，停柱之外恰有一根空闲外柱，称为空闲活动柱。后一根柱在相邻两步必然不同，且各自在另一步被使用。

考虑一个从块内某步开始、到 $t_{j+1}$ 为止的观察区间，开始的这一步也算在内。在到达下一块或尾段以前，若至少还有两步，就形成高度递推所需的完整区间。末区间中，终点允许外柱的末用时刻均在本区间内。若在末区间取原始的起点 $t_b$，这一点即使末非尾块只有一步也成立。前几块只有一步时，其后覆盖完成动作与本块合用四柱，故原始区间也完整。

设一组 $n$ 枚旧盘整段不使用 $x$，余下的本块步数至少为 $l$。若只知道 $l=1$ 或 $2$，先用 $J_l(n)=J(n)$。对 $l\ge3$，从当前起点重新编号，到本块第 $a$ 步时有 $f_a$ 枚在空闲活动柱。取 $a=2,\ldots,l-1$。从上一步到这一步，倒放这 $f_a$ 枚可得四柱疏散，因为前一步使用了当前的空闲活动柱。由当前向后，两根空闲外柱的盘组也可分别做四柱疏散。活动柱下一步即用，停柱在下次覆盖时使用，末区间则在其后使用或终点腾空。若全段这组盘费用为 $v$，则同时有
$$
 v\ge \sum_{i=2}^{a-1}W(f_i)+2W(f_a)+W(n-f_a).
 \tag{1}
$$
前面的求和按不重叠的时间计费，最后的两组按不重叠的盘集计费。

定义 $J_l(n)$ 为不小于 $J(n)$ 且能通过 (1) 所有检验的最小整数预算。给定 $v$，从 $a=2$ 开始，每次在满足 (1) 的 $f_a$ 中选使 $W(f_a)$ 最小的一个。这样带往下一次检验的和最小，归纳可见只要存在可行序列，贪心就能通过。若没有可选值，预算不够。该检验随 $v$ 单调，$v=\max(J(n),W(n))$ 时可全选零。程序在整数范围内二分。比如 $n=17$ 时，$l=2$ 至 $8$ 的下界依次是 $64,64,70,74,78,82,84$。

若还知区间起点的空闲活动柱、停柱上所选旧盘总数分别为 $f,h$，则这 $n$ 枚中每柱盘数分别至多 $f,h$。从起点正放可得另一项下界
$$
 W(u)+W(n-u),\qquad u=\min\{f,h,\lfloor n/2\rfloor\}.
 \tag{2}
$$
这是因为两堆中较小一堆至多 $u$，且 $W$ 凸。

#### 3. 移位到各个内部位置

令 $m$ 为所选旧盘数。以 $G_j$ 表示从 $H$ 到 $t_j$ 的费用下界，初值 $G_0=0$。第 $j$ 块实际长 $\ell_j$，只保留
$$
 L_j=\min(15,\max(2,\ell_j)).
$$
$L_j=2$ 时只用原始观察和 $J_2=J$，即使实际只有一步也不要求第二步存在。这里大写 $L_j$ 带下标，和新盘总费用 $L$ 区分。

对 $L_j>2$，按三四次覆盖稿第 2 节的 $\tau,P,q$ 公式计算块内第 $s+1$ 步的条件下界 $q_{s+1}(f)$，$0\le s\le L_j-2$。初值 $q_1(f)=G_j$。具体地，令
$$
\begin{aligned}
 \tau(i,f)&=\max\{i+f-1,\min_{0\le v\le\min(i,f)}\max(
 T(v)+V(i-v)+V(f-v),\\
 &\hspace{46mm} V(i)+V(f-v),\ V(f)+V(i-v))\},\\
 P_a(i)&=\min_{0\le g\le m-i}\max\{q_a(i),V(g)+S_j(m-g),V(g)+B_a(g,i)\},\\
 q_{a+1}(f)&=\min_{0\le i\le m}\{P_a(i)+\tau(i,f)\},
\end{aligned}
$$
其中 $j>0$ 时 $B_a(g,i)=V(i)+V(m-g-i)$，$j=0$ 时取 $B_1=0$，$a>1$ 时取 $B_a=V(i)$。$\tau$ 按相邻两组空闲活动柱盘集的交集与差集投影，交集在两柱间整塔转移，直达至多一枚。当 $j>0$ 时四根外柱已经全部使用过，两组均可倒放疏散。$S_j$ 在延至块内观察时也成立。上一段延长仍满足两端疏散条件，整段避开 $x$ 的盘可在延长前就取 $J$，恰走两步经 $x$ 的计数仍适用。这里上一段的左端仍取原来的 $t_{j-1}$。

选定 $s$，按区间费用补充第 2 节枚举 $g,a,y$，令 $t=m-g-y$。$g$ 枚在所取观察的 $x$ 上，其中 $a$ 枚在余下区间动过。外盘中 $y$ 枚在余下区间用过 $x$，$t$ 枚未用。写
$$
 p=\max\{G_j,V(g)+S_j(m-g),
       \max_{0\le v\le y}[V(g+v)+S_j(m-g-v)-C(a+v)]\}.
$$

* 当 $s=0$，对所有 $g,a,y$ 取
  $$
    p+R(a)+\max\{X(m-g),J_{L_j}(t)+Y(y)\}
  $$
  的最小值。
* 当 $s>0$，另枚举 $0\le f\le m-g$，置 $h=m-g-f$，$u=\min(f,h,\lfloor t/2\rfloor)$。对所有 $g,a,y,f$ 取下式的最小值
  $$
  \begin{aligned}
   &\max\{p,q_{s+1}(f),V(g)+V(f)+[j>0]V(h)\}+R(a)\\
   &\quad+\max\{V(f)+V(h),\ Y(y)+\max(J_{L_j-s}(t),W(u)+W(t-u))\}.
  \end{aligned}
  $$

前段只在各下界间取最大。后段按访问过 $x$ 与未访问的盘分别计费，再与两堆外盘的疏散估计取最大。所有切法各自给出一个有效下界，因此 $G_{j+1}$ 取所列 $s$ 所得下界的最大值。**末区间也允许移位。** 此时只用以下常规虚拟盘估计，不在移位后把旧盘接入新盘路径。

#### 4. 虚拟盘与长度限制

对 $e=6,10$，用[短块构造](research/next64/height-saving.md)的单块节省 $S_e(L_j)$。取互不相邻的块，使节省和最大，记为 $U_e$。这是按块递推，前缀最优值取跳过最后一块与选取最后一块并跳过前一块二者的较大值。长度 15 档对两种 $e$ 都不给节省，长度 2 档按上端取值。因此
$$
 \Delta\ge\max_{e=6,10}
 [64e-(b+2)\Phi_4(e)+32(27-e-r)_++U_e].
 \tag{3}
$$

由分块盘数界，$b=3,4$ 时分别有 $r\le18,19$。只在 $b=3$ 时还需下列限制。记四个截断长度为 $(u,v,w,z)$。

**$r=16$ 时前三块不能都长至多二。** 否则至多启动六枚。若尾段没有盘首次启动，第四块再启动至多七枚，矛盾。若有，终落 $y$ 的组至少九枚，全部须在前三块启动，见[分块稿](research/next64/blocks.md)式 (2)。

**$r\ge17$ 时，以下三项至少一项成立。**
$$
\begin{array}{lll}
 u\ge7,&v\ge4,&w+z\ge7,\\
 z\ge7,&w\ge4,&u+v\ge7,\\
 z\ge8,&u\ge3,&v\ge3.
\end{array}
$$

若尾段有盘首次启动，则终落 $y$ 的盘至少十枚，在四块内完成整塔转移。该组最大盘只能在第二或第三块动，因为第一和末一块正反向各至多启动七枚。设在第二块动。第二块至少新启动三枚，故至少四步。第二块冻结至少三枚，因为删掉冻结盘后头两块能拼接为三柱启动，至多七枚。冻结组第一块完成三柱整塔转移，至少七步。此后两块也要付至少七步。若冻结柱异于终柱，按分块稿第 3.1 节，两块拼接后是三柱转移，或者起终同柱而中途曾腾空。若冻结柱就是终柱，第二块中移动过的最大盘在块末不在该柱，随后还须入柱，强制冻结组腾空。此时第三、四块都不禁终柱，拼接不改变终柱。凡同柱腾空再恢复的情况，各方向至少启动三枚，合计至少八步。由此得到第一项。最大盘在第三块动时倒放给出第二项。

若尾段没有盘首次启动，第四块须在前三块的至多 13 枚以外再启动至少四枚，故 $z\ge8$。第四块冻结至少 $17-8=9$ 枚，见分块稿式 (1)。这批盘在前三块整塔转移，最大两枚只能在第二块移动，故 $v\ge3$。第二块冻结至少 $9-7=2$ 枚，第一块转移它们需至少三步，故 $u\ge3$。上述限制都不因长度截断而失效。

#### 5. 覆盖全部参数

取 $b=3$ 时 $r_0=15$，$b=4$ 时 $r_0=17$。置 $\rho=\max(r_0,r)$，$m=92-\rho$。若实际旧盘数 $k>m$，任取 $m$ 枚做上述估计。此时 $\rho=r_0$，有 $r\le\rho-(k-m)$，且 $\rho+e\le27$，故 (3) 的 $r$ 改为 $\rho$ 后还剩至少 $32(k-m)$。若 $k<m$，则全部选取，并在前段费用下界加 $32(m-k)$，同时给所有 $g$ 增加 $m-k$。这是永久底段稿的高度修正。上述前段公式各项中的 $V$ 至多被增加一次，增加量至多 $32(m-k)$，其余盘数、$C$ 的参数及差集盘数保持不变。对每步实际空闲柱盘数的 $q$ 递推也由同一归纳成立。因此只要核对
$$
 32m-1249-G_{b+1}
 -\max_{e=6,10}[64e-(b+2)\Phi_4(e)+32(27-e-\rho)_++U_e]\le0.
$$

[核验程序](research/next64/check_height_advanced.cjs)把不同块长逐一加入。每个前缀保存 $G$ 和两种虚拟盘数的本次、上次最大节省。若一行这五个数逐项不大于另一行，且对未来长度限制不更严格，就只保留前者。因为所有更新对这五个数各自单调，未来可接的长度也包含被舍行的全部可能。$b=3$ 时，在最后一块加入以前，额外要求保留行已有的每个长度均不小于被舍行对应长度与 7 的较小值。第 4 节涉及前三块的限制只需比较至 7，这一条件足够。

程序把大于 1800 的中间费用下界降到 1800。为复用计算，固定 $f$、余下步数和区间编号后，将各候选写成 $c+\max(q,p)$。固定 $p$ 取最小 $c$ 后，从小到大对 $c$ 取前缀最小值并加上当前下标，最后逆向取后缀最小值。这恰给出每个输入 $q$ 所需的最小值，因为 $\max(q,p)$ 是同时不小于这两个数的最小下标。

先按[三目标分配稿](research/next64/height-split.md)复核四柱有限图。随后在仓库根目录运行 `node research/next64/check_height_advanced.cjs`。下列最大差为上式左侧，一例列出取最大值的截断长度。

| $b$ | $\rho$ | $m$ | 末层行数 | 最大差 | 一例 |
|---:|---:|---:|---:|---:|---|
| 3 | 15 | 77 | 171 | −11 | 2,2,2,2 |
| 3 | 16 | 76 | 172 | −4 | 2,2,4,2 |
| 3 | 17 | 75 | 165 | 0 | 15,2,4,7 |
| 3 | 18 | 74 | 151 | −3 | 15,5,2,5 |
| 4 | 17 | 75 | 383 | −17 | 2,2,2,2,2 |
| 4 | 18 | 74 | 422 | −9 | 15,2,2,2,2 |
| 4 | 19 | 73 | 497 | −17 | 15,2,2,2,2 |

各项均不大于零。

### A97. 五至八次覆盖至 $k+r\le94$

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-edge.md)。此处不需单盘步数上限。

#### 1. 两个相邻短块共用的十枚虚拟盘

**引理。** 若两个相邻的非尾块各长一或二，则在常规的十盘插入中，这两块及下一块之前的三次整塔转移合计可从 $3\Phi_4(10)=147$ 步降至至多 106 步，即至少节省 41 步。起点是上一块的停柱，若从首块开始则是 $A$。终点是下一块的停柱，若下一块是尾段则取 $y$。

**证明。** 只考察这十枚较小盘。每个新盘动作处，虚拟盘只须避开该动作的两端。每个短块如果只有一个动作，就在它后面临时补一个不同的柱对，仍不用本块停柱。这里补的是虚拟盘要满足的避让条件，无须真有这样的新盘动作。最后删去这个条件不影响已构造的路径。

把每个动作的两根空闲外柱写成有序对，第一根是本块停柱，第二根是本块空闲活动柱。块内两步的第二根不同，第一根相同。通过重命名，第一块的两对可取 $(2,3),(2,1)$。初始虚拟盘所在柱是第一步的一端，故不属于 $(2,3)$。若恰为柱 1，则不能同时把起柱也指定为 0，但从起柱整塔到只占 $2,3$ 的每个指定配置的费用与从 0 出发相同，交换 $0,1$ 即知。以后以起柱为 0 来计算这项费用。

第二块第一步使用前块停柱 2，故第三对可取 $(a,b)$，其中 $a,b$ 在 $\{0,1,3\}$ 内互异。第四对为 $(a,c)$，其中 $c\ne a,b$。终点停柱异于 $a$，所以倒放时，起柱要么在第四对外，要么为 $c$。

记 $P_{a,b}(z)$ 为一个指定配置，十位二进制数 $z$ 的第 $i$ 位为 0 时第 $i$ 枚盘在 $a$，为 1 时在 $b$。以下费用均为四柱合法移动图的距离。对起柱 $p=0,3$ 分别计算
$$
f_p(z)=\min_u\{\operatorname{dist}(p^{10},P_{2,3}(u))+
\operatorname{dist}(P_{2,3}(u),P_{2,1}(z))\}.
$$
按上面的重命名理由，$p=0$ 对应倒放起柱在第四对外，$p=3$ 对应倒放起柱为 $c$。两次动作之间以及其前后可任意移动虚拟盘，不受下方更大盘的阻碍。故以下值是合法的总费用上界。
$$
\max_{a,b,\ p\in\{0,3\}}\min_{v,z}
\{f_0(v)+\operatorname{dist}(P_{2,1}(v),P_{a,b}(z))+f_p(z)\}
=106.
$$
这里 $a,b$ 取上述六个有序对。对倒放的两步采用单独重命名，使 $(2,3),(2,1)$ 分别对应 $(a,c),(a,b)$，故第三对处两段的盘号逐一吻合。

[联合节省核验器](research/next64/check_height_joint.cjs)用两位表示一枚盘所在的柱，共 $4^{10}$ 个配置。枚举柱顶及目标的方法与[三柱分配稿](research/next64/height-split.md)相同。给各起点赋初值后，按整数费用从小到大处理队列，每条边增加一，跳过已过期的队列项。这就是多源最短路。每轮用费用 148 表示未达到或超过 147，丢弃更长路径不可能影响所需的 106 步上界。分别求出 $f_0,f_3$，再以 $f_0$ 为初值从第二对的配置出发，便可核验上式。$\square$

#### 2. 已知区间两端塔高时的费用

用[加强区间费用稿第 1 节](research/next64/persistent-extra.md)的 $D(n)$ 和 $P(n)$。$D$ 还可加入 $j=0$ 的项 $V(n)$，因为从 $x$ 到两根外柱本身就是一次疏散。置 $R(0)=0$，对 $n>0$ 取
$$
R(n)=\max\left\{P(n),\min_{0\le j\le n}
\max\{D(j)+2E(n-j),E(n)+n-j\}\right\}.
$$
第二项见[三、四次稿第 1 节](research/next64/height-three.md)。将这个 $D$ 同时用于 $Y$，以新的 $R,Y,D$ 计算 $F_j,S_j,G_j$。

对一个区间取[末段稿](research/next64/height-tail.md)中的 $g,a,i,t$，左端静止底段有 $h=g-a$ 枚。若右端在 $x$ 的盘数 $g'$ 已知，置 $z=g'-h$，则 $0\le z\le a+i$。正反向的静止盘完全相同，反向的活动塔高为 $z$，整段始终在外的盘仍是同一批 $t$ 枚。

左端在 $x$ 的活动盘中，设有 $u$ 枚最终回到 $x$，则
$$
\max(0,z-i)\le u\le\min(a,z),\quad
v=a-u,\quad y=z-u,\quad f=i-y .
$$
这里 $v$ 枚从 $x$ 去外柱，$y$ 枚从外柱去 $x$，$f$ 枚从外柱出发、访问过 $x$ 又回到外柱。按第 1 节之前的各项盘组下界，有
$$
\begin{aligned}
A_u&=\max\{R(a),E(a)+u,D(v)+2E(u)\},\\
B_u&=\max\{R(z),E(z)+u,D(y)+2E(u)\},\\
I_u&=\max\big\{A_u+\max(Y(i),D(y)+2f),\\
&\hspace{42mm} B_u+\max(Y(i+a-z),D(v)+2f)\big\}.
\end{aligned}
$$
$A_u$ 用于左端 $x$ 上的活动盘，$B_u$ 用于右端 $x$ 上的活动盘倒放。$I_u$ 的两项各按一个方向计费。以正向为例，$A_u$ 以外另有 $i$ 枚访问 $x$ 的盘。其终落 $x$ 的 $y$ 枚可倒放用 $D(y)$，余下 $f$ 枚各走至少两步。反向同理。

因此本段全部所选旧盘的费用可用
$$
w_0=\min_u\max\{A_u+X(m-g),B_u+X(m-g'),J(t)+I_u\}.
$$
删除任意 $1\le e\le\min(t,10)$ 枚整段始终在外的盘后，使用
$$
w_e=\max\{R(a)+X(m-g-e),R(z)+X(m-g'-e),J(t-e)+\min_u I_u\}.
$$
这时只有始终在外的盘数及两端外柱盘数减少了 $e$。不需要确定 $u$ 的实际值。最后一个区间的右端塔高未记录，沿用末段稿式 (2) 的单向 $w_e$，也包括 $e=0$。

#### 3. 前四块的长度分档

从 0 开始编号。先不使用任何块长信息，尝试第 4 节的核验。若未排除，则按前四块每块长至多二或至少三分成 16 档。

* 若至少一块长至多二，在每个长块把观察向后移到第二步，短块不移动。采用[三、四次稿第 2 节](research/next64/height-three.md)的区间内递推计算 $G_j$，长块用下界三。
* 若四块都长，令 $L$ 为前三块中最短长度与 15 的较小者。逐一枚举 $3\le L\le15$，前三块的下界取 $L$，第四块取三。若 $L<15$，前三块中有一块恰长 $L$。

所有观察移位只用于获得从 $H$ 到**原观察时刻**的前段下界 $G_j(m)$，不改变后缀的实际各个区间。区间内的其余盘数组始终可用原 $S_j$。

对常规虚拟盘插入，前四块的短块均可选。对从 $t_j$ 起的并盘，只能使用编号至多 $j-2$ 的短块。记所用转移次数为 $l$，相应地为 $b+2$ 或 $j+1$，故程序统一限制可选块编号至多 $l-3$。设 $s(e,l)$ 为以下节省量。

1. 有可选短块时用[单块构造](research/next64/height-saving.md)的 $S_e(2)$。若其中有两个不相邻，改用 $2S_e(2)$。若恰有两个且相邻，$e=10$ 时还可与第 1 节的 41 取大。
2. 前四块全长且 $L<15$ 时，若 $l\ge5$，前三块都可选，可用 $S_e(L)$。
3. 其余情形取零。

#### 4. 反向递推和结果

令 $m=\min(k,77),\ \rho=94-m$。按[多盘数稿式 (1)](research/next64/height-mix.md)，对 $0\le e\le10$，原式在 $\rho$ 处的修正量仍可另加 $32(k-m)$。使用
$$
A(e,l)=64e-l\Phi_4(e)+32(27-e-\rho)_++s(e,l).
$$
以 $B=\max_{0\le e\le10}A(e,b+2)$ 初始化。假定反例满足所选旧盘费用加 $\Delta-32(k-m)$ 至多 $32m-1250$。由 $F_b(m)+B$ 或以下向前递推排除。

依[末段稿第 3、4 节](research/next64/height-tail.md)，自末区间向前递推至第 3 段。每个候选的前段费用用该稿式 (2) 所引用的 $p$，其中 $F_j(m)$ 换成第 3 节计算的 $G_j(m)$。每组已有的左端塔高正是再向前一段的右端塔高 $g'$，故可用第 2 节的 $w_e$。其余的前段预算、共同静止高度、强制整段在外的盘数下限、后缀并盘和逐坐标合并均与末段稿相同。程序在行排序时先用单向 $w_0$，因为双向 $w_0$ 已将正向各项包含在内。

从仓库根目录先运行 `python -B research/next64/check_height_split.py`，再运行 `node research/next64/check_height_edge.cjs`。后者同时调用第 1 节图核验。[整数核验器](research/next64/check_height_edge.cjs)枚举 $0\le m\le77$。各项初次计算不考虑块长。余下每项展开 $15+13=28$ 档，结果如下。

| $b$ | 需展开的 $m$ | 展开档数 | 未排除 |
|---:|---|---:|---:|
| 5 | 71–76 | 168 | 0 |
| 6 | 71–75 | 140 | 0 |
| 7 | 71–74 | 112 | 0 |
| 8 | 71–73 | 84 | 0 |

实现中位置编码用 20 位以内的位运算。上界递推对过大的三柱转移直接跳过，用 $10^9$ 标记未取用的构造。程序核对了 $\Phi_4$ 的三角数分段增量，以及 $C_5$ 在每个所需下标均取得小于标记的费用。各项数值比较只涉及绝对值小于 $2^{53}$ 的整数。所有反例预算均被排除，命题成立。$\square$

### A98. 至少九次覆盖至 $k+r\le94$

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent-94.md)。对 A83 的状态按未来访问情形加强。

#### 1. 从当前观察到真实终点

记状态为 $(h,d,p,w)$，观察编号为 $i$，各符号与永久底段稿相同。$p$ 枚在 $x$ 上且以后仍会动。$w$ 枚在外柱，小于最小的永久静止盘，暂未限制它们以后是否进入 $x$。最小永久盘的取法、没有此类旧盘时的约定以及高度修正依原稿。

将 $w$ 枚按从现在到真实终点是否访问 $x$ 分组。若访问过的有 $j$ 枚，则这组在下一个完整区间内至少有 $X(j)$ 的费用。最后若有 $l$ 枚留在 $x$，从终点倒放到当前观察，它们从一柱出发，最终只占两根外柱，可用 $D(l)$。其余 $j-l$ 枚进入和离开各至少一步。因此该组总费至少为[区间费用补充](research/next64/persistent-extra.md)第 2 节的 $Y(j)$。

其余 $w-j$ 枚以后一直避开 $x$，可与 $d$ 枚一起计入永久底段稿的 $Z_i$。该下界只要求在所用后段避开 $x$，并不要求这些盘都比永久静止盘大。程序仍保留原来的状态转移，不把 $w-j$ 枚记成永久外盘。设原稿的前段下界为 $u$，反例预算为 $U$。增加以下删选条件
$$
 u+R(p)+\min_{0\le j\le w}\{Z_i(d+w-j)+Y(j)\}>U.
 \tag{1}
$$
左边的三个后段盘组互不相交，只有 $Z_i$ 计入了 $\delta-B$。$R(p)$ 的末端始终是真实终点，即使只保留前 30 或 37 次覆盖也如此。式 (1) 仅用于排除状态，存入下一层的费用不含此项。

#### 2. 两档参数下的首块

设 $M=94$。沿用永久底段稿的截断，取 $17\le\rho\le27,\ K=M-\rho$。对 $b=9,10$ 且 $\rho=22$，另分两种情形。这里所选旧盘数恰为 $K=72$，不涉及高度修正。首块长度从第一步新盘动作起算，**不包括**第一次完成覆盖的动作。

**首块至多两步。** 对每个虚拟盘数 $e$，由[短块构造](research/next64/height-saving.md)，在前两次转移合计可节省至少
$$
 \sigma(e)=\max_{0\le j\le e}
 \{2(\Phi_4(e)-\Phi_4(e-j))-3(2^j-1)\}.
$$
因此在 $B$ 的定义中把 $A(e,b+2)$ 加上 $\sigma(e)$ 再取最大。在 $Z_i$ 的后段并盘项中，$i\ge2$ 时也把 $A(e,i+1)$ 加上同一 $\sigma(e)$，因为前两次转移都在接入实际位置的分配动作以前，所用预算不重叠。$i=1$ 不加。所有减去 $B$ 的地方统一使用新 $B$。

**首块至少三步。** 在新盘第二步刚结束时观察。相邻新盘动作的无序柱对不同，否则同一新盘往返可删去。因此首两步和第二、第三步各用齐本块的三柱。对从第二步到第一次覆盖完成的区间，仍具备完整覆盖，右端引入第四柱。

按区间费用补充第 2 节计算首个区间的 $F_1(K)$，仅在本次递推内将起点改为第二步后。设此时 $K-g$ 枚外盘中，有 $f$ 枚在首步使用而第二步空出的柱上，余下在首块未用柱上。这 $f$ 枚可逆放到首步，给出一次疏散，与 $x$ 上 $g$ 枚倒放至 $H$ 的盘组不交。因此在该节首段公式中，前段下界取 $\max(p,V(g)+V(f))$，区间费用中以 $V(f)+V(K-g-f)$ 代替 $X(K-g)$，另对 $0\le f\le K-g$ 取最小。此时原公式中的 $p$ 为前段费用数值，初始 $F_0,S_0$ 均为零。

将所得下界记作 $G_1$，继续按原来的 $F$ 公式递推，用 $G_i$ 代替 $F_i(K)$，保留全部 $S_i$。后续观察均未移位。永久底段状态仍从原 $t_0$ 开始，只在每个前段费用增加一个与 $G_i$ 取最大值的操作。因此没有把首两步之间的旧盘费用重复相加。

#### 3. 核验

先按[分配稿](research/next64/height-split.md)复核四柱有限图。在仓库根目录运行 [整数程序](research/next64/check_persistent_94.cjs)。程序包含区间费用补充中的完整递推，独立重算 $F_i,S_i$。$b=9,\ldots,29$ 各单独计算，另算 $30\le b\le36$ 及 $b\ge37$ 两档。合计 $23\cdot11+2=255$ 组，均排除完毕。分档输出如下，累计状态数只计通过本层删选的状态，最晚空层从 0 开始编号。

| 覆盖档 | 参数组数 | 最晚空层 | 累计状态数 |
|---|---:|---:|---:|
| 9 | 12 | 9 | 705601 |
| 10 | 12 | 10 | 708665 |
| 11 | 11 | 11 | 653968 |
| 12 | 11 | 12 | 661093 |
| 13 | 11 | 13 | 669878 |
| 14 | 11 | 14 | 677658 |
| 15 | 11 | 14 | 668580 |
| 16 | 11 | 14 | 660021 |
| 17 | 11 | 15 | 651464 |
| 18 | 11 | 15 | 643090 |
| 19 | 11 | 15 | 636508 |
| 20 | 11 | 16 | 629916 |
| 21 | 11 | 16 | 624620 |
| 22 | 11 | 17 | 619691 |
| 23 | 11 | 17 | 613962 |
| 24 | 11 | 18 | 607860 |
| 25 | 11 | 18 | 602777 |
| 26 | 11 | 19 | 597933 |
| 27 | 11 | 20 | 593592 |
| 28 | 11 | 21 | 588892 |
| 29 | 11 | 22 | 585162 |
| 30–36 | 11 | 24 | 582882 |
| 至少 37 | 11 | 33 | 529027 |

若有反例，按永久底段稿的归纳，每个观察处的真实状态必通过上述删选。各档均有空层，故反例不存在。

### A99. 五柱整塔至 94 盘的合并论证

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱至94盘.md)。

#### 1. 结论

令 $d_5(N)$ 为五柱整塔最少步数。候选结论为
$$
 d_5(N)=128N-7937\qquad (84\le N\le94).
$$

| 整塔盘数 $N$ | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 疏散最少步数 $V_5(N-1)$ | 1407 | 1471 | 1535 | 1599 | 1663 | 1727 | 1791 | 1855 | 1919 | 1983 | 2047 |
| 整塔最少步数 $d_5(N)$ | 2815 | 2943 | 3071 | 3199 | 3327 | 3455 | 3583 | 3711 | 3839 | 3967 | 4095 |

把 $n$ 盘从起柱 $A$ 疏散到指定三根允许柱，最少步数记为 $V_5(n)$。整塔最大盘首动前和末动后分别给一次疏散，反过来可以先疏散、再移动最大盘、交换两根禁柱后倒放。因此
$$
 d_5(n+1)=2V_5(n)+1.
$$

#### 2. 新斜率的归纳目标

前稿已给全局下界 $V_5(n)\ge32n-1249$。设
$$
 V_5(n)\ge64n-3905
 \tag{1}
$$
在 $n\le93$ 中有反例，取盘数最少者及其一条最短路径。由两条直线在 $n=83$ 相交，$84\le n\le93$。每盘至多走 63 步，否则删去这一盘就得到更小反例。

终态非空允许柱的底盘中，取最早完成最后一次移动的盘，记为 $D_*$，该步为 $H:u_0\to x$。截至该步已经启动的盘必是最小的某 $k+1$ 枚，除 $D_*$ 外其余 $k$ 枚为旧盘。没有启动的 $r$ 枚为新盘，故 $k+r=n-1\le92$。在 $H$ 后，新盘都比 $D_*$ 大，不能再用 $x$，因而构成四柱疏散。$H$ 以前含该步的路径长度为 $P$，以后旧盘、新盘的费用分别为 $Q,L$。第 $k+1$ 枚盘首动前，较小 $k$ 枚已完成一次疏散，故
$$
 P\ge1+V_5(k)\ge1+\max(32k-1249,64k-3905).
$$
记 $\Delta=L-64r+1344$。若能证
$$
 Q+\Delta\ge32k-1249,
 \tag{2}
$$
则 $P+Q+L\ge 64k+64r-3841=64n-3905$。零次或一次覆盖还允许把 $H$ 时回到 $A$ 的旧盘数从前段另计，这时直接使用相应分支的总费用结论。

#### 3. 穷尽覆盖次数

将另两根允许柱记为 $y,z$，$y$ 是新盘较早末用者。未使用视为在 $H$ 末用。从首个新盘动作起扫描至 $y$ 末用当步。每次用齐四根外柱 $A,B,y,z$ 就记一次覆盖，并把完成动作同时作为下一次扫描的首步。没有动作时覆盖数取零。记总数为 $b$。

| $b$ | 数学论证 | 已足够的条件 |
|---|---|---|
| 0 | [尾段补盘和静止盘递推](research/next64/zero.md) | 最少盘数反例，不限制 $n$ |
| 1 | [一次覆盖的两块拼接与费用](research/next64/one.md) | 最少盘数反例，不限制 $n$ |
| 2 | [小新盘数的权重](research/next64/two.md)、[块长限制](research/next64/two-more.md)与[逐步预算](research/next64/height-two.md) | $k+r\le94$ |
| 3、4 | [块内多次观察](research/next64/height-advanced.md) | $k+r\le92$ |
| 5 至 8 | [双向区间费用](research/next64/height-edge.md) | $k+r\le94$ |
| 9 及以上 | [永久底段和来访盘](research/next64/persistent-94.md) | $k+r\le94$ |

前两行排除相应的最小反例。第三行在 $r\le11$ 时用十五步权重，其余使用区间预算。最后三行直接给 (2)。相关递推见[盘数递推](research/next64/height.md)、[一般区间](research/next64/persistent-extra.md)、[反向合并](research/next64/height-tail.md)和[永久底段](research/next64/persistent.md)。其共同输入为[三目标分配上界](research/next64/height-split.md)、[后段并盘](research/next64/splice.md)与[短块节省](research/next64/height-saving.md)。四柱费用使用 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及 [Grosu 引理 12、16](https://arxiv.org/pdf/1508.04272)。各行的覆盖范围都包括本文的 $n,k+r$，故不存在反例。

#### 4. 整塔构造与未证区间

对于 $83\le n\le119$，取 $a=\max(56,n-35)$，$v=n-a$。先在五柱将最小 $a$ 枚转移到一根允许柱，再在其余四柱疏散 $v$ 枚。此处 $56\le a\le84$，$27\le v\le35$。已知构造的总费用为
$$
 (64a-2561)+(64v-1344)=64n-3905.
$$
结合 (1) 即得表中全部等式。$\square$

这个构造对整塔 120 盘给出 7423 步上界。94 盘以后，本文的分支范围还不齐全，构造本身不能给出最少步数。

#### 5. 如何复核

仓库根目录运行 **python -B research/check/verify_94.py**，需 Python 3 和 Node.js，不要开启 Python 的优化模式。该[总核验程序](research/check/verify_94.py)依次运行至 84 盘的核验、分支用到的整数计算和构造公式检查。三目标分配用四柱小图广度优先搜索，低覆盖部分用路径权重或状态递推，九次以上部分核对 255 组参数。程序不遍历整个五柱汉诺塔图。路径切分、投影条件、分组下界和递推为何覆盖所有合法路径，均依赖上述数学证明。

### A100. 两次覆盖不再限制总盘数

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-two-all.md)。斜率 64 的最少盘数反例在 $r\ge12$ 时取 $m=\min(k,83)$ 枚，目标为 $Q'+\Delta\ge32m-1249$。其余见 A65。

#### 1. 从停柱出发的盘

沿用相邻停柱稿第 1 至 3 节。当前观察的停柱和空闲活动柱为 $W,F$，下一块的观察为 $W',F'$。设 $F,F'$ 上的盘数为 $f,f'$，当前在 $x$ 的有 $g$ 枚，当前在 $W$ 的有 $w=m-g-f$ 枚。

若 $f'$ 已知，则 $W$ 上至少 $d=(w-f')_+$ 枚在右端落于 $x,W'$。这两根柱都异于 $W$。从中任选 $d$ 枚，单独投影是一座整塔分配到两根别柱，故可用[双向区间稿](research/next64/height-edge.md)中的 $D(d)$。其余 $w-d$ 枚都必须移动，至少需 $E(w-d)$。再把 $F$ 上的盘向后疏散，得到外柱盘合计下界
$$
V(f)+D(d)+E(w-d).
$$
在前稿的 $c$ 内，把此项与 $B_f$ 取最大，然后按原式计算。右端 $f'\ge6$ 合为一档时不使用这一加强。右端若为终点，$W'=y,F'=z$，仍有 $W\ne W'$，左端外柱盘必移动的理由见相邻停柱稿第 1 节。

#### 2. 每步复用前段下界并处理尾段

上一步预算计算给出的分档下界 $P(f)$，对本块的每个允许观察点都成立。因此逐个观察扫描时，每次进入新观察均可用 $\max(q(f),P(f))$ 更新累计费用下界，再按前稿检查预算。这两项均为同一前段的下界，只取较大值。

若尾段长度下界 $\ell_3\ge3$，将尾段允许观察扩大到从第 2 步至第 $\ell_3-1$ 步。每个这样的右端都有前稿第 1 节的全部投影性质。事实上尾段前两步已用齐除 $y$ 外的三柱，而 $y$ 在 $T$ 用过，故从末非尾块的左观察开始已经完整覆盖。即使左右空闲外柱集相同，也可截至从左观察起首次完成覆盖的动作，使用 $J$。且每个观察点的下一步仍在尾段内，用到了当时的空闲活动柱。

尾段按实际盘数 $f$ 取档 $\bar f=\min(f,6)$。从第 2 步的累计下界 $q_2=P$ 出发，在尾段内递推
$$
q_{l+1}(i)=\max\left\{P(i),\min_{0\le j\le6}\big(q_l(j)+\tau_0(j,i)\big)\right\}.
$$
若 $i,j<6$，用前稿的 $\tau_0(j,i)=\tau(j,i)$。若至少一个等于 6，则取 $\tau_0(j,i)=\max\{i+j-1,V(i),V(j)\}$，这些量均随实际盘数不减。表不再变化时余下迭代可省。最后取
$$
\min_{0\le i\le6}\{q_{\ell_3-1}(i)+V(i)\}
$$
作为旧盘费用下界。若 $\ell_3<3$，仍然只取终点，无后续费用。

#### 3. 长度条件的补充与核验

沿用[长度补充稿](research/next64/two-more.md)的全部条件。当尾段有新启动，且前三块总长已有下界 $u+v+w\ge D_0$ 时，另有
$$
v\ge3\quad\text{或}\quad w\ge3\quad\text{或}\quad u\ge D_0-4.
$$
因为前两项同时不成立时 $v+w\le4$。只有初次估计不够的条件才需要这一细分。程序将三个长度下界分别并入原有下界，并在三个分支间取最小值。

在仓库根目录先运行 `python -B research/next64/check_height_split.py`，再运行 `node research/next64/check_height_two_all.cjs`。[整数程序](research/next64/check_height_two_all.cjs)取每个 $r$ 和全部 $0\le m\le83$ 的组合，使用相邻停柱稿的程序结构，预算仍截至 1100。最大差额仍指所需旧盘费用减去本次采用的下界。

| $r$ | 条件数 | 需再分三档 | 最大差额 |
|---:|---:|---:|---:|
| 12 | 14868 | 0 | 0 |
| 13 | 21924 | 4 | 0 |
| 14 | 27468 | 1 | 0 |
| 15 | 22176 | 0 | 0 |
| 16 | 11088 | 0 | $-4$ |
| 17 | 3528 | 0 | $-2$ |

所有档次的差额都不大于零，得到命题。$\square$

### A101. 至少十六次覆盖不再限制总盘数

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent-many.md)。以永久底段状态的两端访问盘计数排除该分支。

#### 1. 只需 83 枚旧盘

沿用上述稿件的 $H,k,r,P,Q,L,\Delta=L-64r+1344$。有 $n=k+r+1$。由最少反例及前一斜率下界，
$$
 P\ge1+V_5(k)\ge\max(32k-1248,64k-3904).
$$
因此只需对任取的 $m=\min(k,83)$ 枚旧盘证明
$$
 Q_m+\Delta\ge32m-1249.
 \tag{1}
$$
特别地，$k\ge83$ 时右侧为 1407。若 $m<83$，按永久底段稿第 2 节对记账高度和前段费用分别加 $83-m$ 和 $32(83-m)$。以下统一取 $K=83$，不对 $r$ 作限制。虚拟盘估计只用 $V_4(t)\ge64t-1344$，即原稿记号中取 $\rho=27$。此处没有从 $\Delta$ 中扣除任何旧盘费用。

沿用[块内多次观察稿](research/next64/height-advanced.md)第 1 节的加强版 $R,Y$，以及该稿重算的 $F_i,S_i$。$D$ 仍是从 $x$ 整塔到两根外柱的费用下界。$E$ 是从整塔启动全部盘的下界。$X$ 用于同一端的两堆外盘。$J$ 用于全区间未到 $x$ 的盘。所有区间两端均取原观察时刻，移位只用于另算前段下界。

#### 2. 已知两端的塔高

在一个完整覆盖区间内，先只看 $m_0$ 枚旧盘。左、右端分别有 $p,u$ 枚在 $x$。本节暂设其中没有一枚从头到尾静止在 $x$ 上。两端在 $x$ 的盘组可以部分重合。

设本段访问过 $x$ 的盘数为 $n_0$，计入两端。设两端都在 $x$ 的盘数为 $j$。访问组中两端都在外的盘数为 $c=n_0-p-u+j$。这些盘要进出 $x$，按恰两步的起终柱对计数，至少走
$$
 M(c)=2c+(c-4)_+
$$
步。令
$$
 D_1(p,j)=\max\{E(p)+j,\ D(p-j)+2E(j),\ R(p)\}.
$$
左端在 $x$ 的 $p$ 枚都要移动，其中有 $j$ 枚返回，故可用 $D_1(p,j)$。三项理由同块内多次观察稿的 $R$，这里已知返回数。

对这 $n_0$ 枚，取下界
$$
 B(p,u,n_0)=\min_{\max(0,p+u-n_0)\le j\le\min(p,u)}
 \left[M(c)+\max\left\{
 \begin{aligned}
 &E(p)+E(u),\\
 &D_1(p,j)+D(u-j),\\
 &D_1(u,j)+D(p-j)
 \end{aligned}\right\}\right].
$$
第二、三行分别以左、右为起点，把相反端在 $x$ 而本端不在的盘另算。第一行按时间分开。若左端在 $x$ 的组非空，其中最大者首动离开 $x$ 后，这 $m_0$ 枚中没有一枚在 $x$ 上。因为较小者必已让开，较大者从外面无法进入该枚盘的下方。若左端组为空，直接取左端。由两端向此时刻启动，各有 $E(p),E(u)$，移动次数不重合。全段另计 $M(c)$ 的盘不属于任何一端的塔。

再写
$$
\begin{aligned}
 B_0(p,u,n_0)&=\max\{B(p,u,n_0),R(p)+Y(n_0-p),R(u)+Y(n_0-u)\},\\
 A(m_0,p,u)&=\max\left\{R(p)+X(m_0-p),R(u)+X(m_0-u),\right.\\
 &\qquad\left.\min_{\max(p,u)\le n_0\le m_0}
   [J(m_0-n_0)+B_0(p,u,n_0)]\right\}.
\end{aligned}
$$
$B_0$ 的补充项分别从两端计访问组。没有到过 $x$ 的组另用 $J$。此外还可从任一端看全体外盘，给出 $A$ 的前两项。

若允许有盘一直静止在 $x$ 上，则删去这些盘，再按所有可能数取最小，得到
$$
 A_0(m_0,p,u)=
 \min_{0\le j\le\min(p,u)} A(m_0-j,p-j,u-j).
$$
程序按 $j=0$ 和 $j>0$ 两种情况递推这张表。在以上各式中 $p,u$ 都只数被选取的盘。未选取的盘在投影时删除。

#### 3. 永久底段状态的转移

状态 $(h,d,p,w)$ 的含义见永久底段稿第 3 节，$h+d+p+w=K$。$h$ 枚一直留在 $x$，其中包含计入的高度修正。$d$ 枚一直在外。写 $z=K-h-d$。以下 $J_i$ 通常为 $J$，已知本块长至少三时可按第 4 节加强，只用于第 $i$ 个区间。

若下一观察的永久高度不变，$d$ 也不变。设新的活动塔顶有 $q$ 枚。在原转移界之外，与下列两项再取最大
$$
 A_0(K-h,p,q),\qquad J_i(d)+A_0(z,p,q).
$$
第一项删去永久组，第二项把 $d$ 枚从其余盘中分出另算。程序还在[区间费用补充](research/next64/persistent-extra.md)第 3 节高度不变的两项 $D$ 计数中使用 $J_i$。

若下一观察的永久高度为 $h'>h$，活动塔顶有 $q$ 枚，令 $u=h'-h+q$。左端的 $p$ 枚在本段必全动，见永久底段稿第 4 节。因此删去原永久组后，没有盘能一直静止在 $x$。区间费用至少为
$$
 \max\{A(K-h,p,u),\ J_i(d)+\max(A(z,p,u),E(p)+E(u))\}.
 \tag{2}
$$
第二项同样单列 $d$ 枚。程序固定 $h,d$，对每个 $u$ 求输入状态的前段下界加 (2) 后对 $p$ 的最小值，存入 `both`。再与区间费用补充第 3 节的其余三个下界取最大。程序仍只在真正清空塔顶的中间时刻使用 $E$，没有假设此时盘组只占两根外柱。

#### 4. 短块和长块

沿用永久底段稿的记账与删选，按[未来来访稿](research/next64/persistent-94.md)第 1 节加入对 $w$ 枚的来访计数。若不指定块长也能排空，无须继续分支。否则依次给最前面的若干非尾块标记，长度至多二为短，至少三为长。已标记的是第 $0$ 至第 $l-1$ 块，$l\le b$。

* **短块。** 每个短块保证的节省量 $\sigma(e)$ 见未来来访稿第 2 节。常规插入在已标记的短块中，从左到右取到一个就跳过紧接的一块，将所取节省相加。第 $i$ 个观察处做后段并盘，只在第 $0$ 至第 $i-2$ 块中照此取。故各自的转移预算互不重叠。以常规插入的最大保证值为反例预算中的基准，在各处并盘项中扣除同一基准。
* **长块的四柱盘组。** 若第 $i$ 块标为长，令
  $$
   J_i(t)=\max\{J(t),\min_{0\le f\le t}[2W(f)+W(t-f)]\},
   \qquad W(t)=\tfrac12(\Phi_4(t+1)-1).
  $$
  这就是块内多次观察稿第 2 节用第二步所作的检验。对当前及随后共 $v$ 段的预留费用，将原来的 $vJ(t)$ 改为 $J_i(t)+(v-1)J(t)$。无论在常规预留还是并盘后的剩余盘组都可用。每个观察重新删选，预留费用不传入下一层。
* **长块的前段下界。** 取 $G_0=0$。按区间费用补充第 2 节的 $F$ 公式递推 $G$，将 $F_i(K)$ 换成 $G_i$，保留原 $S_i$。若第 $i$ 块标为长，改在第二步后切开。设空闲活动柱有 $f$ 枚。将该公式的前段下界再与
  $$
   G_i+V(f),\qquad V(g)+V(f)+[i>0]V(K-g-f)
  $$
  取最大，将区间费用中的 $X(K-g)$ 改为 $V(f)+V(K-g-f)$，另枚举 $0\le f\le K-g$ 取最小。理由同块内多次观察稿第 3 节。中间的 $G_i+V(f)$ 用第一步到第二步的反向疏散。移位后对整段未访问 $x$ 的盘只用原 $J$。以后各层都把 $G_i$ 作为额外的前段下界，和已有下界取最大。高度修正也按该稿第 5 节处理。

这些加强仅在实际满足标记条件时使用。一次核验未能排空，就从头分别核验下一块短、长的两个子情形。

#### 5. 有限核验

对 $b=16,\ldots,36$ 单独计算。对 $b\ge37$ 只取前 37 次覆盖及其后至少一个区间，常规插入只用 $\Delta\ge0$，后段并盘仍然有效。所有关于以后静止或来访的条件均看到真实终点。运行[核验程序](research/next64/check_persistent_many.cjs)前按[分配稿](research/next64/height-split.md)核对四柱半径。程序只用整数，核验命令为 `node research/next64/check_persistent_many.cjs`。

| 覆盖数 | 排空的叶子数 | 标记的最多块数 | 最晚空层 | 叶子上的累计保留状态数 |
|---:|---:|---:|---:|---:|
| 16 | 29 | 9 | 16 | 4029924 |
| 17 | 8 | 5 | 16 | 1115716 |
| 18 | 3 | 2 | 16 | 429147 |
| 19 | 2 | 1 | 17 | 290422 |
| 至少 37 | 1 | 0 | 33 | 151328 |

$b=20,\ldots,36$ 每档均无标记、单个叶子，依次在第 $17,17,17,18,18,19,19,20,21,22,23,24,24,24,24,25,25$ 层排空。所有可能路径均落入以上情形之一，故 (1) 成立，与最少反例矛盾。

### A102. 三、四次覆盖不再限制总盘数

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-budget.md)。每盘移动至多 63 次的最少反例不能落入这两类。

#### 1. 目标与观察

沿用[合并稿](research/next64/五柱至94盘.md)的 $H,x,k,r,P,Q,L,\Delta$。由最小性，每盘至多走 63 步。取任意 $m=\min(k,83)$ 枚旧盘，费用记为 $Q_m$。以 $P\ge\max(32k-1248,64k-3904)$，只须
$$
 Q_m+\Delta\ge32m-1249,\qquad \Delta=L-64r+1344.
 \tag{1}
$$
以 $K=83$ 统一计算。当 $m<K$，给累计前段费用补 $32(K-m)$，同时在每个观察的 $x$ 塔底多记 $K-m$ 枚不动的盘。如下所用的 $V$ 各斜率均不超过 32。每个前段下界的每个加式至多一个 $V$ 的参数增加 $K-m$，其余外柱盘数、活动盘数和分配费用的参数均不变，因此这是合法的记账修正。初始记账费用只用零作下界。最终目标为 $32K-1249=1407$。

按新盘动作分为编号 $0,\ldots,b$ 的非尾块和尾段。非尾块相邻两次覆盖的共同完成动作计入后块。对块长下界 $l$，只在以下动作刚结束时观察。

* 第 0 块在 $l\ge3$ 时用第 2 至 $l-1$ 步，否则用第一步。
* 第 $1,\ldots,b$ 块用第 1 至 $\max(1,l-1)$ 步。
* 尾段在 $l\ge3$ 时用第 2 至 $l-1$ 步，否则用真实终点。

非尾块长一时也有第一步。尾段允许为空。每个观察的两根可用外柱为停柱与空闲活动柱，记后者的旧盘数为 $f$。尾段这两柱中停柱取 $y$，终点则取 $y,z$。相邻块各取一个观察，两端外柱盘组能分别作正反向疏散，且始终避开 $x$ 的盘组满足四柱下界 $J$。这是[相邻停柱稿第 1 节](research/next64/height-two.md)的逐区间结论，适用于任意相邻块。特别地，尾段由第二步起才用作观察，因它的前两步和 $y$ 末用动作一起已用齐四柱。若取真实终点，按该稿的终点情形处理。

#### 2. 逐步预算的计算

沿用相邻停柱稿第 2、3 节的数对 $(p,c)$。其中 $p$ 是到当前观察的下界，$c$ 是当前观察到下一块指定观察的费用下界。各组盘数的含义及合塔投影不变，$R,Y,D$ 和 $S_j$ 使用[多次观察稿第 1 节](research/next64/height-advanced.md)的加强值，$D$ 中还包含 $V$。另用[两次覆盖补充第 1 节](research/next64/height-two-all.md)的停柱组加强。明确地，设左端 $x$ 上为 $g$ 枚，$a$ 枚会动，$n'=K-g$，其中左端在外的 $i$ 枚访问 $x$，余下 $t=n'-i$。置
$$
\begin{aligned}
 p&=\max\{V(g)+S_j(n'),\ V(g)+U,\
   \max_{0\le d\le i}[V(g+d)+S_j(n'-d)-C_5(a+d)]\},\\
 u&=\min(n'-f,f'),\\
 c&=R(a)+\max\big\{
 V(f)+\max(V(n'-f),D(n'-f-u)+E(u)),\
 Y(i)+G(t,f,f')\big\}.
\end{aligned}
$$
这里 $f'$ 为右端空闲活动柱盘数，$G$ 如相邻停柱稿。$U$ 在第 0 块只观察首步时为零，观察内部时为 $V(f)$，其余块为 $V(f)+V(n'-f)$。$S_j$ 原观察延伸至内部位置的依据见[多次观察稿第 3 节](research/next64/height-advanced.md)。

分档为 $0,\ldots,9$ 和至少 10。$f$ 枚举精确值后汇入所在档。右端为末档时用 $u=n'-f$，并且 $G$ 只取 $J(t)$ 和 $X_4(t,f)$ 的较大者。相邻同块观察之间的费用按[三四次覆盖稿](research/next64/height-three.md)的 $\tau$ 对两档中所有实际盘数取最小。尾段最后一个观察另加该档最小盘数的 $V$，若观察真实终点则不加。

以 $M_0$ 为到下一块固定观察的预算，$q$ 为到当前某档的已有下界。预先按此档与目标档制表
$$
 A(h)=\min_{p+c\le h}p,\qquad B(h)=\min_{c\le h}p.
$$
空集取正无穷。令 $q'=\max(q,A(M_0))$，然后只要 $q'\le M_0$ 且 $B(M_0-q')>q'$，就把 $q'$ 提高到 $B(M_0-q')$。这是必要条件，因为真实累计费用至少为 $q'$ 时，余费至多 $M_0-q'$。反过来，若 $B(M_0-q')\le q'$，就有数对使前段要求至多 $q'$ 且后段要求至多 $M_0-q'$。所以这是相邻停柱稿的预算筛选。各次观察均复用上块给出的本档累计下界，再用相邻步的 $\tau$ 传递。对预算二分，检查到 1407，全部排除则用 1408 作下界。对尾段用两次覆盖补充第 2 节。所得数 $Q_0$ 不超过 $Q_m+32(K-m)$。

#### 3. 长度限制的通用部分

写 $W(j)=V_4(j)$，$F(j)=2^j-1$，$G_3(j)=2^{j-1}$（$j\ge1$）。三柱块长 $l\ge1$ 时，因启动 $d$ 枚从未移动的盘至少用 $G_3(d)$ 步，故每块最多启动 $\min(7,1+\lfloor\log_2 l\rfloor)$ 枚。反向从整塔开始同理。四柱启动 $d\ge1$ 枚至少用 $W(d-1)+1$ 步。对任一连续块组，只要知道其总步数和某一方向启动数的下限，都可分别用各块长度上限之和及各块启动上限之和来检验。

由新盘限制稿，$b=3,4$ 分别有 $r\le18,19$。 $r\le12$ 时只用第 5 节的虚拟盘下界，统一取 $r=12$，不作以下限制。

**尾段没有首次启动。** 全部非尾块启动 $r$ 枚，费用至少 $W(r-1)+1$。除去最后一块仍至少启动 $r-7$ 枚，费用至少 $W(r-8)+1$。

**尾段有首次启动。** 终落 $y,z$ 的盘数分别记为 $s,e=r-s$。有 $1\le e\le7,\ 1\le s\le12$。非尾块中 $s$ 枚完成到 $y$ 的整塔转移，长度至少 $\Phi_4(s)$。若 $s\ge8$，这 $s$ 枚必须在末非尾块以前全部启动，否则[分块稿式 (2)](research/next64/blocks.md)给 $s\le7$。反向从 $y$ 也有此性质。因此全部非尾块去掉首块或去掉末块，均至少启动 $s$ 枚，费用至少 $W(s-1)+1$。

记实际尾段首次启动数为 $H_0\ge1$。由[尾块计数](research/audit84/new.md)，尾长至少 $F(H_0)2^{e-H_0}$，此量随 $H_0$ 不减。可取 $h=1$ 作 $H_0$ 的下界。在 $b=3,s\ge8$ 时，前三块最多启动 13 枚，第四块最多再启动一枚。否则两枚新启动盘的不同柱对段之间，已启动的 $s$ 枚在第四块活动柱中必须整塔换柱一次，与单盘上限矛盾。因此此时取 $h=\max(1,r-14)$。若 $h>e$ 则不可能。其余取尾长下界 $a_0=F(h)2^{e-h}$。

#### 4. 各自的长度限制

##### 三次覆盖

**尾段无首次启动且 $r\ge16$。** 第四块至少启动 $r-13\ge3$ 枚。由分块稿式 (1)，冻结在该块停柱上的有 $r-8\le t\le11$ 枚。它们在前三块完成整塔转移，三块停柱满足分块稿第 3.4 节的条件。枚举第二块冻结的其中 $t-6\le k_0\le5$ 枚。由[三块转移费用](research/next64/two.md)的两端替换，四块长度下界为
$$
 \big(F(k_0),\ \max(1,F(t-k_0)-2F(7-k_0)),\
 F(k_0),\ 2^{r-14}\big).
$$

**尾段有首次启动且 $s\ge8$。** $s$ 组的最大盘只可能在第二或第三块移动。必要时倒放这组盘的四块，使最大盘在第二块动。该块未用柱不等于起柱。若它等于起柱，则初始最小的至多七枚在第一块启动，不能使这一组最大盘在第二块移动。记第二块冻结的该组盘数为 $k_0$。删掉这些盘，前两块交换漏用柱后拼接成三柱启动，故 $k_0\ge s-7$。冻结组在第一块和最后两块各作一次三柱转移，后一处也可能是两块换名后原柱腾空再恢复。详见[多次观察稿第 4 节](research/next64/height-advanced.md)。在原柱腾空再恢复情形，各向至少启动 $k_0$ 枚，最小盘两向合计至少 $G_3(k_0)$ 步。因此 $k_0\le5$。

置 $u=F(k_0)$，$D_0=u+G_3(s-k_0)$。冻结组在第一块至少用 $u$ 步，余组前两块启动合计至少 $G_3(s-k_0)$ 步。余组第一块至多动过最小 $7-k_0$ 枚，换名后其末态可从整塔用三柱至多 $F(7-k_0)$ 步重做。故第二块至少用 $G_3(s-k_0)-F(7-k_0)$ 步。末两块合计至少 $u$ 步。于是按正反两个次序枚举，前两块和至少 $D_0$，后两块和至少 $u$，含尾段总费至少 $D_0+u+a_0$。上述倒放只用于 $s$ 组的投影，并未倒放尾段。

##### 四次覆盖且 $r\ge17$

**尾段无首次启动。** 前三块共启动的盘数上限先取 13，并按总长上限及 $W(d-1)+1$ 再缩小。对第四、第五块顺次更新。若本块开始前已启动 $h'$ 枚，现要启动 $d\ge2$ 枚，则此前启动且在活动柱上的盘至少有 $i=(h'-t)_+$ 枚，其中 $t$ 依次为 $11,12$，因为冻结组已完成三块或四块整塔转移。分块稿式 (1) 要求 $i>0$ 时
$$
 \min(i,2)+(2^{d-1}-1)2^{i-1}\le63.
$$
而且至少 $2^{d-1}$ 个柱对段之间要反复转移这 $i$ 枚，故块长至少 $1+(2^{d-1}-1)2^i$。在 $0\le h'$ 不超过已有上限、$2\le d\le7$ 的合格情形中取 $h'+d$ 最大值，同时允许原上限加一。最后若达不到 $r$，则排除。

**尾段有首次启动。** 仅取 $s_0=r-7$ 枚终落 $y$ 的盘。前两块、末两块的长度和记为 $v,w$，这里末两块指非尾块。若二者均小于 $W(s_0-2)+1$，则正反两向均未启动最大两枚。这两枚在中块做三柱整塔转移，至少三个柱对段。设中块活动柱上另有 $i$ 枚所取小盘，它们至少整塔换柱两次。$i\ge6$ 时最小者至少走 64 步，故 $i\le5$。因此中块冻结至少 $s_0-7$ 枚。冻结柱异于起终柱，因为最大两枚须在中块从起柱移到终柱。冻结组在前后各转移一次，故 $\min(v,w)\ge\Phi_4(s_0-7)$。

#### 5. 核验范围和结果

将各个真实长度截在 $[2,50]$。下端 2 包含长一的块和可能为空的尾段。上端 50 表示至少 50。用各长度下界计算第 2 节的 $Q_0$。以 $d=6,10,15$ 枚虚拟盘分别应用[单块节省](research/next64/height-saving.md)，在互不相邻的非尾块中取最大节省和 $U_d$。节省按各长度上界计算，上端 50 的节省为零。因为对任意 $j\ge1$，两次转移的节省项至多 $32j$ 而扣费 $51(2^j-1)\ge51j$。由 $W(t)\ge\max(64t-1344,32t-480)$，有
$$
 \Delta\ge\max_{d=6,10,15}
 \{64d-(b+2)\Phi_4(d)+32(27-d-r)_++U_d\}.
$$
还可用第 3、4 节给出的任一长度和下界减去 $64r-1344$。取以上各项最大为 $B$。若 $Q_0+B\ge1407$，整个长度范围内的路径均已排除。

[整数核验程序](research/next64/check_height_budget.cjs)在上述每个初始范围中，先用各个长度和的必要条件收紧下端，再核验 (1)。总长检验中把上端 50 记成 999，只为使任何包含它的和不因上界太低而被排除。所有待检长度下限均小于 999。若和中仅有一个此类上端，反推该项的下限时这项的 999 正好约掉。若仍有未排除情形，选取一个未定长度，以整数切点分成两个相邻子区间分别递归。选择顺序中的开方只用于挑选切点，不参与数学判定。若单点仍未排除则程序报错。

在仓库根目录先核验三柱分配所需的四柱小图，再运行
~~~sh
python -B research/next64/check_height_split.py
node research/next64/check_height_budget.cjs
~~~

| $b$ | $r$ 降序 | 初始范围个数 | 累计处理的范围数 |
|---:|---|---|---|
| 3 | 18 至 13，至多 12 | 9,18,30,31,32,33,1 | 45,81,289,414,478,511,512 |
| 4 | 19 至 13，至多 12 | 2,3,4,5,6,7,8,1 | 2176,3653,3851,3902,3908,3915,3923,3924 |

没有未排除的单点，故两种覆盖数均不可能。$\square$

### A103. 显式下界与五柱的常数 27

这是我的推断，不是文献里的原话。详见[独立稿](research/general/全动路径的显式常数下界.md)。

#### 1. 结论与记号

令 $\Gamma(p,n)$ 为 $p$ 柱 $n$ 盘的路径中每盘至少移动一次时的最少步数。起终态任意，允许相同。记 $\Phi_p(n)$ 为 Frame–Stewart 整塔构造步数，零盘两者均为零。定义
$$
 \kappa_3=\kappa_4=4,\qquad \kappa_5=27,\qquad
 \kappa_p=6\kappa_{p-1}+2\kappa_{p-2}\quad(p\ge6).
$$
则对所有整数 $p\ge3,\ n\ge0$ 有
$$
 \boxed{\displaystyle \Gamma(p,n)\ge \frac{\Phi_p(n)}{\kappa_p}.}
 \tag{1}
$$
任意一段路径中，删去其间未移动的盘，再只选取若干活跃盘，保留它们的动作并压缩盘号，仍是合法的全动路径。若所选盘还避开一根或多根柱，可以在更少柱数上应用相应的下界。

三柱和四柱使用 [Grosu 所引的 Szegedy 三柱定理及其四柱定理](https://arxiv.org/pdf/1508.04272#page=2)
$$
 \Gamma(3,h)=1+2^{h-2}\quad(h\ge2),\qquad
 \Gamma(4,m)=\frac{\Phi_4(m)+7}{4}\quad(m\ge3).
 \tag{2}
$$
其余小值直接等于盘数。这给出 (1) 在三柱、四柱的情形。

对 $p\ge3$ 设
$$
 B_p(j)=\binom{j+p-3}{p-2},\quad
 C_{p,j}=2^j B_p(j)-\Phi_p(B_p(j)).
$$
这里 $C$ 指整塔直线的截距参数，与疏散稿中的记号有别。由差分表，在 $B_p(j)<n\le B_p(j+1)$ 时第 $n$ 枚增量为 $2^j$。所以
$$
 \Phi_p(n)=\max_{j\ge0}\{2^j n-C_{p,j}\},\qquad
 C_{p,j}=\sum_{i=1}^j2^{i-1} B_p(i).
 \tag{3}
$$
第二式也用于定义 $C_{2,j}=2^j-1$。所有负下标 $j$ 的 $C_{p,j}$ 取零。为便于求和，用形式幂级数
$$
 F_p(z)=\sum_{j\ge0} C_{p,j}z^j
       =\frac{z}{(1-z)(1-2z)^{p-1}}.
$$
因 $F_{p-1}=(1-2z)F_p$，有
$$
 C_{p,j}-\sum_{i=0}^{j-1} C_{p,i}
 =\sum_{i=1}^j C_{p-1,i}=:S_{p-1,j}.
 \tag{4}
$$

#### 2. 对一段路径作二分

固定 $p\ge5$。在一段非空路径中移动切口，记左右活跃盘集为 $L,R$。按盘从小到大编号，写
$$
 f=\min(R\setminus L),\qquad g=\min(L\setminus R),
$$
空集最小值为 $+\infty$。切口右移时 $f$ 不减，$g$ 不增。初始 $f<g$，最后 $f>g$。取第一个 $f\ge g$ 的切口将区间分为左右两个孩子。跨过切口的这一步是左孩子的末步，记所动盘为 $e$。

对每个孩子 $v$，令 $A_v$ 为其活跃盘集，$U_v$ 为其中仅在该侧活跃的盘集。取左孩子的分界 $f_v$ 为跨步**之前**的 $f$，右孩子的分界 $f_v$ 为跨步**之后**的 $g$。令
$$
 W_v=\{d\in A_v:d>f_v\}.
$$
有两个性质。

1. $W_v$ 的投影只用至多 $p-1$ 柱。左孩子中，分界盘在末步以前未动。若末步动的是分界盘，更大的活跃盘都在此前已动，不能在分界盘原柱上，也不能进入。若末步动的不是分界盘，则分界盘整段静止。右孩子中，有限的分界盘一直静止。分界为无穷时 $W_v$ 为空。
2. 右孩子满足 $U_v\subseteq W_v$，左孩子满足 $U_v\setminus\{e\}\subseteq W_v$。左边除 $e$ 之外的独有盘在跨步前已经左边独有，因当时 $f<g$ 而大于分界盘。右边有独有盘时，新的 $f>g$，所以它们都大于分界盘。

若遇到空区间，把两个孩子也取为空，分界均取无穷，仍满足以上性质。于是可将任意路径二分到任意有限深度。

#### 3. 沿一条分支保留可另计的费用

固定斜率 $s=2^j,\ j\ge1$，将一条 $n$ 盘全动路径二分到深度 $j$，根深度为零。取非根节点中使 $|W_v|$ 最大的节点 $w$。写
$$
 W=W_w,\quad M=|W|,\quad P=\text{盘集 }W\text{ 在节点 }w\text{ 的动作数}.
$$
在节点 $w$ 的所有子区间中，选取 $W$ 中其间活跃且投影合计只用至多 $p-2$ 柱的盘集，记能选出的最大枚数为 $H$。空集也允许。于是
$$
 P\ge\max\{\Gamma(p-1,M),\,\Gamma(p-2,H)\}.
 \tag{5}
$$

沿根至 $w$ 的路径走，再延长到深度 $j$。每步不走的孩子称为旁支。在第 $d$ 步，设父节点为 $v$，沿路的孩子为 $v'$，旁支为 $v''$。写 $n_{d-1}=|A_v|,\ n_d=|A_{v'}|$。在旁支取不与 $P$ 重复计费的活跃盘，数目记为 $k_d$。我们将使每步满足
$$
 k_d\ge 2 n_{d-1}-n_d-2M-H-1 .
 \tag{6}
$$

在到达 $w$ 之前，旁支与 $w$ 的时间区间不相交，取全部活跃盘。由第 2 节的性质 2，两孩子各自的独有盘数之和至多 $2M+1$，从而
$$
 k_d+n_d=2n_{d-1}-|U_{v'}|-|U_{v''}|\ge2n_{d-1}-2M-1.
$$

到达 $w$ 后，每步总能取一个孩子为旁支使 $|U_{v''}\cap W|\le H$。若两个孩子的独有盘都与 $W$ 相交，考虑两交集并集中最小的盘。该盘只在一侧移动，在另一侧静止，且它所停的柱与 $W$ 避开的柱不同。另一侧交集中的盘都比它大，所以在该侧只用至多 $p-2$ 柱，枚数至多 $H$。若某个交集为空直接取该侧。

现在取 $k_d=|A_{v''}\setminus W|$。写 $\delta_v$ 为孩子是左侧时取一、右侧时取零的指示数。由第 2 节
$$
 |U_{v'}|\le M+\delta_{v'},\qquad
 |U_{v''}\cup(A_{v''}\cap W)|\le M+\delta_{v''}.
$$
后一式因为两个分界盘号可比较。若 $f_{v''}\ge f_w$，除至多 $\delta_{v''}$ 枚外，并集包含于 $W$。若 $f_{v''}< f_w$，除至多 $\delta_{v''}$ 枚外，并集包含于 $W_{v''}$。故
$$
 \begin{aligned}
 k_d+n_d
 &=2n_{d-1}-|U_{v'}|-|U_{v''}|-|A_{v''}\cap W|\\
 &\ge2n_{d-1}-2M-1-H,
 \end{aligned}
$$
得到 (6)。终点叶子中还有至少 $n_j-M$ 枚活跃盘不属于 $W$，每枚至少一步。

#### 4. 精确求和

按柱数归纳，再按 $j$ 归纳证明对于所有 $n$ 及每条全动路径，其长度 $T$ 满足
$$
 \kappa_p T\ge2^j n-C_{p,j}.
 \tag{7}
$$
当 $j=0$ 时用 $T\ge n$。设 $j\ge1$。沿第 3 节的分支，旁支投影分别用已证斜率 $2^{j-d}$。旁支之间、旁支与末叶的动作区间互不相交，所计费用也都不属于 $P$。因此
$$
 \begin{aligned}
 \kappa_p(T-P)
 &\ge\sum_{d=1}^j (2^{j-d} k_d-C_{p,j-d})+n_j-M\\
 &\ge 2^j n-(s-1)(2M+H+1)-M-\sum_{i=0}^{j-1} C_{p,i}.
 \end{aligned}
$$
第二行恰用 $\sum_{d=1}^j2^{j-d}(2n_{d-1}-n_d)=2^j n-n_j$。结合 (4)，只须证明
$$
 (2s-1)M+(s-1)H+(s-1)-S_{p-1,j}\le\kappa_p P .
 \tag{8}
$$

#### 5. 一般柱数的常数

由 (3) 分别用斜率 $2^{j-1},2^{j-2}$，有
$$
 \begin{aligned}
 2sM-6\Phi_{p-1}(M)
 &\le 2C_{p-1,j-1}+4C_{p-1,j-2},\\
 sH-2\Phi_{p-2}(H)
 &\le 2C_{p-2,j-1}.
 \end{aligned}
$$
当 $j=1$，其中斜率 $1/2$ 由 $\Phi_{p-1}(M)\ge M/2$ 给出。右边两项之和至多为 $S_{p-1,j}-(s-1)$。事实上，$S_{p-1,j}$ 减去上述三个截距项所得序列的生成函数是
$$
 \left(\frac1{1-z}-2z-4z^2-2z(1-2z)\right) F_{p-1}(z)
 =\frac{F_{p-3}(z)}{1-z}.
$$
因 $p-3\ge2$，其第 $j$ 项至少为 $C_{2,j}=s-1$。所以 (8) 的左边至多为 $6\Phi_{p-1}(M)+2\Phi_{p-2}(H)$。由 (5) 及较低柱数的归纳结论，这至多为 $(6\kappa_{p-1}+2\kappa_{p-2})P$。这给出 $p\ge6$ 所需常数，在五柱也可给出 $32$。

#### 6. 五柱常数降至 27

取 $p=5$，由 (3) 直接求和得
$$
 S_{4,j}=s(j^2-3j+6)-j-6 .
$$
在 (8) 的左边减去 $25\Gamma(4,M)+2\Gamma(3,H)$。只需证明所得值非正，因为这两个费用的加权和至多为 $27P$。

当 $j=1,2,3$，有 $(2s-1)M\le25\Gamma(4,M)$。按 (2)，$(s-1)H-2\Gamma(3,H)$ 的最大值依次为 $0,3,18$，而 $S_{4,j}-(s-1)$ 依次为 $0,5,32$。

当 $j\ge4$，由 (2) 和差分表，$(2s-1)M-25\Gamma(4,M)$ 在 $M=B_4(j-1)$ 最大。确实，前三枚增量为一，其后 $\Gamma(4,\cdot)$ 增量等于 $\Phi_4$ 的四分之一。在该点之前及当步增量至多 $s/16$，之后至少为 $s/8$，而 $25s/16\le2s-1<25s/8$。同理 $(s-1)H-2\Gamma(3,H)$ 在 $H=j+1$ 最大。代入
$$
 B_4(j-1)=j(j-1)/2,\qquad
 \Gamma(4,B_4(j-1))=(j-2)s/8+2,\qquad
 \Gamma(3,j+1)=s/2+1,
$$
可得减去两项后的值至多为
$$
 \frac{(10-j)2^j}{8}-\frac{j(j-1)}2-48\le0 .
$$
$j\ge10$ 时第一项非正、后两项之和为负，$j=4,\ldots,9$ 时左边依次为 $-42,-38,-31,-21,-12,-20$。这就证明了 (8)，进而得到 (7)。最后对 $j$ 取最大即得 (1)。$\square$

### A104. 五六次覆盖不再限制总盘数

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-activation.md)。在斜率 64 最小反例中按启动上界排除这两个覆盖数。

#### 1. 每块启动多少枚盘

取正放或倒放中从一座四柱完美塔开始的路径。分成若干三柱块，相邻块停柱不同，首块停柱不是起柱，每盘至多 63 步。按顺序给定各块长度上界 $l_j$，可以为无穷。记 $W(n)=(\Phi_4(n+1)-1)/2$。直接采用分块启动稿及新盘限制稿中的上限表，$A_j$ 是启动数上界，$T_j$ 是到异柱的整塔转移盘数上界，后者要求末块停柱不同于终柱。

| 已过块数 $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_j$ | 0 | 7 | 13 | 13 | 18 | 19 | 20 | 21 |
| $T_j$ | 0 | 6 | 6 | 11 | 12 | 13 | 13 | 17 |

初值 $p_0=0$。若前 $j$ 块已推出最多启动 $p_j$ 枚，写 $P_j=\sum_{q=1}^j l_q$，

$$
 t_j=\max\{t\le T_j:\Phi_4(t)\le P_j\}.
$$

考虑下一块。若有 $d\ge2$ 枚盘首次启动，则停柱不同于起柱，已经启动但在本块停柱冻结的盘至多有 $t_j$ 枚。它们在前 $j$ 块完成了整塔转移，因停柱相邻不同，转移末块的停柱符合条件。其余已启动盘中在活动三柱上的有 $i$ 枚。由[分块启动稿式 (1)](research/next64/blocks.md)有

$$
 2\le d\le7,\quad 0\le i,\quad d+i\le 8,\qquad
 \min(i,2)+(2^{d-1}-1)2^{i-1}\le63\quad(i>0).
$$

只看新启动的盘，截到其中最大盘首动，按无序柱对并段，至少有 $2^{d-1}$ 段。相邻段之间 $i$ 枚较小盘要三柱整塔换柱，故还要满足

$$
 l_{j+1}\ge 1+(2^{d-1}-1)2^i.
$$

每组合格的 $d,i$ 给出前 $j+1$ 块的启动上界 $d+\min(p_j,i+t_j)$。将所有这些值及可能只新增零至一枚的 $p_j+1$ 取最大，再与 $A_{j+1}$ 取最小。把所得值降至满足 $W(q-1)+1\le P_{j+1}$ 的最大可取正整数 $q$，即得 $p_{j+1}$。总长不够启动一枚时取零。脚本的 `capacity` 实现这项递推。删盘投影允许某些块为空，仍用原来的各停柱和长度上界。

#### 2. 初始范围

沿用逐步预算稿的非尾块 $0,\ldots,b$ 和尾段 $b+1$，新盘总数为 $r$，总步数为 $L$，$\Delta=L-64r+1344$。按 $\rho=\min(21,\max(17,r))$ 分五档。

* $\rho=17$ 时不作启动或总长限制。
* $\rho\ge18$ 且尾段无首次启动，全部非尾块至少启动 $\rho$ 枚，总长至少 $W(\rho-1)+1$。
* $\rho\ge18$ 且尾段有首次启动，记终落 $z$ 的盘数为 $e$。由分块启动稿式 (2) 有 $1\le e\le7$。其余 $r-e$ 枚在非尾块完成到 $y$ 的整塔转移，故 $e\ge\rho-T_{b+1}$。只取其中 $s=\rho-e\ge11$ 枚。非尾块总长至少 $\Phi_4(s)$。由于 $s>7$，按该式正反两向应用，末块均不能再启动其中任何盘。故去掉末非尾块后正放、去掉首非尾块后倒放，各须启动 $s$ 枚，长度各至少 $W(s-1)+1$。用第 1 节时，倒放的块序为 $b,b-1,\ldots,1$。尾段长至少 $2^{e-1}$，见[逐步预算稿第 3 节](research/next64/height-budget.md)。

以上每一组要求均在第 1 节按相应顺序检验，还用总长度约束收紧各块下限。

#### 3. 长度预算与整数核验

只保留实际长度截在 $[2,40]$ 后的值，2 包含长一的块或空尾段，40 包含所有更大的长度。对任何一组长度范围，下端点用作[逐步预算稿第 1、2 节](research/next64/height-budget.md)的观察参数。调用同一份 `prep`、`tail` 函数，按 $K=83$ 及 11 档空闲活动柱高度算出下界 $Q_0\le Q_m+32(83-m)$，其中 $m=\min(k,83)$。该稿的区间计费适用于任意相邻块。

上端点 40 视为无穷。对 $d=6,10$，按[新盘限制稿第 2 节](research/next64/block-bounds.md)，取一段 $a$ 个连续非尾块，设其长度上界之和为 $\lambda$。该段可节省

$$
 B_d(a,\lambda)=\max_{0\le u\le d}
 \{(a+1)(\Phi_4(d)-\Phi_4(d-u))-(\lambda+1)(2^u-1)\}.
$$

含无穷上界的段直接取零。设 $v_j$ 表示前 $j$ 个非尾块的最大节省，置 $v_{-1}=v_0=0$。按最后选中段的起点递推

$$
 v_{j+1}=\max\left(v_j,\max_{0\le i\le j}\left[v_{i-1}
  +B_d\Big(j-i+1,\sum_{q=i}^j l_{q+1}\Big)\right]\right).
$$

这里第 $q$ 块的长度上界写作 $l_{q+1}$，块号从零起。相邻选中段之间留一个块，保证不会重复扣费。令 $U_d=v_{b+1}$。由 $\rho$ 的定义，对 $d=6,10$ 总有 $(27-d-r)_+\ge (27-d-\rho)_+$，即使 $r>21$ 也成立。因此

$$
 \Delta\ge B=\max_{d=6,10}\{64d-(b+2)\Phi_4(d)+32(27-d-\rho)_++U_d\}.
$$

当 $\rho\ge18$ 时还检验全部长度上界之和是否达到 $64\rho-1344+B$，因为 $r\ge\rho$。若 $Q_0+B\ge1407$，则逐步预算稿式 (1) 成立，排除这组范围。否则将某个未定长度分为相邻的两个整数区间递归检查。选区间和选切点时的实数运算只影响顺序。若所有长度均已定而仍未排除，程序报错。

在仓库根目录先按[分配稿](research/next64/height-split.md)核验四柱小图，再运行[启动核验脚本](research/next64/check_height_activation.cjs)。

~~~sh
python -B research/next64/check_height_split.py
node research/next64/check_height_activation.cjs
~~~

各档中递归处理的范围总数如下，均无未排除的单点。

| $b$ | $\rho=17$ | 18 | 19 | 20 | 21 |
|---:|---:|---:|---:|---:|---:|
| 5 | 33 | 196 | 2625 | 4462 | 1 |
| 6 | 1 | 124 | 2735 | 67570 | 76979 |

这就排除了五次与六次覆盖。$\square$

### A105. 五柱整塔至 96 盘的合并论证

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱至96盘.md)。

#### 1. 结论

令 $d_5(N)$ 为五柱整塔最少步数。候选结论为
$$
 d_5(N)=128N-7937\qquad (84\le N\le96).
$$

| 整塔盘数 $N$ | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 疏散最少步数 $V_5(N-1)$ | 1407 | 1471 | 1535 | 1599 | 1663 | 1727 | 1791 | 1855 | 1919 | 1983 | 2047 | 2111 | 2175 |
| 整塔最少步数 $d_5(N)$ | 2815 | 2943 | 3071 | 3199 | 3327 | 3455 | 3583 | 3711 | 3839 | 3967 | 4095 | 4223 | 4351 |

把 $n$ 盘从起柱 $A$ 疏散到指定三根允许柱，最少步数记为 $V_5(n)$。整塔最大盘首动前和末动后分别给一次疏散，反过来可以先疏散、再移动最大盘、交换两根禁柱后倒放。因此
$$
 d_5(n+1)=2V_5(n)+1.
$$

#### 2. 新斜率的归纳目标

前稿已给全局下界 $V_5(n)\ge32n-1249$。设
$$
 V_5(n)\ge64n-3905
 \tag{1}
$$
在 $n\le95$ 中有反例，取盘数最少者及其一条最短路径。由两条直线在 $n=83$ 相交，$84\le n\le95$。每盘至多走 63 步，否则删去这一盘就得到更小反例。

终态非空允许柱的底盘中，取最早完成最后一次移动的盘，记为 $D_*$，该步为 $H:u_0\to x$。截至该步已经启动的盘必是最小的某 $k+1$ 枚，除 $D_*$ 外其余 $k$ 枚为旧盘。没有启动的 $r$ 枚为新盘，故 $k+r=n-1\le94$。在 $H$ 后，新盘都比 $D_*$ 大，不能再用 $x$，因而构成四柱疏散。$H$ 以前含该步的路径长度为 $P$，以后旧盘、新盘的费用分别为 $Q,L$。第 $k+1$ 枚盘首动前，较小 $k$ 枚已完成一次疏散，故
$$
 P\ge1+V_5(k)\ge1+\max(32k-1249,64k-3905).
$$
记 $\Delta=L-64r+1344$。若能证
$$
 Q+\Delta\ge32k-1249,
 \tag{2}
$$
则 $P+Q+L\ge 64k+64r-3841=64n-3905$。零次或一次覆盖还允许把 $H$ 时回到 $A$ 的旧盘数从前段另计，这时直接使用相应分支的总费用结论。

#### 3. 穷尽覆盖次数

将另两根允许柱记为 $y,z$，$y$ 是新盘较早末用者。未使用视为在 $H$ 末用。从首个新盘动作起扫描至 $y$ 末用当步。每次用齐四根外柱 $A,B,y,z$ 就记一次覆盖，并把完成动作同时作为下一次扫描的首步。没有动作时覆盖数取零。记总数为 $b$。

| $b$ | 数学论证 | 已足够的条件 |
|---|---|---|
| 0 | [尾段补盘和静止盘递推](research/next64/zero.md) | 最少盘数反例，不限制 $n$ |
| 1 | [一次覆盖的两块拼接与费用](research/next64/one.md) | 最少盘数反例，不限制 $n$ |
| 2 | [小新盘数的权重](research/next64/two.md)与[两次覆盖的逐步预算](research/next64/height-two-all.md) | 最少盘数反例，不限制 $n$ |
| 3、4 | [块长范围和预算](research/next64/height-budget.md) | 最少盘数反例，不限制 $n$ |
| 5 至 8 | [双向区间费用](research/next64/height-edge.md) | $k+r\le94$ |
| 9 及以上 | [永久底段和来访盘](research/next64/persistent-94.md) | $k+r\le94$ |

前两行排除相应的最小反例。第三行在 $r\le11$ 时用十五步权重，其余使用区间预算。三、四次覆盖同样用至多 83 枚旧盘，配合前段的两条下界排除反例。最后两行直接给 (2)。相关递推见[盘数递推](research/next64/height.md)、[一般区间](research/next64/persistent-extra.md)、[反向合并](research/next64/height-tail.md)和[永久底段](research/next64/persistent.md)。其共同输入为[三目标分配上界](research/next64/height-split.md)、[后段并盘](research/next64/splice.md)与[短块节省](research/next64/height-saving.md)。四柱费用使用 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及 [Grosu 引理 12、16](https://arxiv.org/pdf/1508.04272)。各行的覆盖范围都包括本文的 $n,k+r$，故不存在反例。

#### 4. 整塔构造与未证区间

对于 $83\le n\le119$，取 $a=\max(56,n-35)$，$v=n-a$。先在五柱将最小 $a$ 枚转移到一根允许柱，再在其余四柱疏散 $v$ 枚。此处 $56\le a\le84$，$27\le v\le35$。已知构造的总费用为
$$
 (64a-2561)+(64v-1344)=64n-3905.
$$
结合 (1) 即得表中全部等式。$\square$

这个构造对整塔 120 盘给出 7423 步上界。96 盘以后，本文的分支范围还不齐全，构造本身不能给出最少步数。

#### 5. 如何复核

仓库根目录运行 **python -B research/check/verify_96.py**，需 Python 3 和 Node.js，不要开启 Python 的优化模式。该[总核验程序](research/check/verify_96.py)依次运行至 84 盘的核验、分支用到的整数计算和构造公式检查。三目标分配用四柱小图广度优先搜索，低覆盖部分用路径权重或状态递推，九次以上部分核对 255 组参数。程序不遍历整个五柱汉诺塔图。路径切分、投影条件、分组下界和递推为何覆盖所有合法路径，均依赖上述数学证明。

### A106. 七次覆盖的启动间隔

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-seven.md)。在斜率 64 的最小反例中排除七次覆盖。

#### 1. 区间上界

四柱新盘路径的八个非尾块及尾段按顺序编号 $0,\ldots,8$。尾段停柱取 $y$，与第 7 块的停柱不同。每盘至多 63 步。以下只用各块长度上界 $l_s$，允许正无穷。

对任一连续区间 $[i,j)$，记 $P_{ij}$ 是按原序从完美塔启动的盘数上界，$R_{ij}$ 是按逆序从完美塔启动的上界，$C_{ij}$ 是从一座完美塔到异柱另一座完美塔的盘数上界。与[分块启动稿](research/next64/blocks.md)相同，启动要求首块停柱不同于起柱，整塔转移还要求末块停柱不同于终柱。整塔上界同时适用于正反两向。空区间三项全为零。宽度 $w=j-i$ 的初始上限为

| $w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_w$ | 0 | 7 | 13 | 13 | 18 | 19 | 20 | 21 | 25 | 26 |
| $T_w$ | 0 | 6 | 6 | 11 | 12 | 13 | 13 | 17 | 18 | 19 |

按宽度从小到大计算。先按[逐块启动稿第 1 节](research/next64/height-activation.md)单步更新 $P_{ij}$，所用前缀为 $[i,j-1)$，已启动数及冻结数的上界分别取 $P_{i,j-1}$ 和 $C_{i,j-1}$。逆向以 $R_{i+1,j}$ 及 $C_{i+1,j}$ 同样更新 $R_{ij}$。每个方向都用 $A_w$ 和区间总长限制。令

$$
 H_{ij}=\max\{0\le h\le19:\Phi_4(h)\le \sum_{s=i}^{j-1}l_s\}.
$$

整塔转移有 $C_{ij}\le\min(T_w,H_{ij})$。再考虑有 $m$ 枚盘的一次整塔转移，任选最大盘在第 $s$ 块的一个动作。正放至第 $s$ 块、倒放至第 $s$ 块都已全部启动。记

$$
 p=P_{i,s},\qquad q=R_{s+1,j},\qquad h=\min(H_{i,s},H_{s+1,j}).
$$

则

$$
 m\le \min\{P_{i,s+1},R_{s,j},
       \max(\min(p,q)+1,h+8),\
       \max(\max(p,q)+1,h+7)\}. \tag{1}
$$

**仅一侧也能给出限制。** 若 $p\le m-2$，则至少两枚最大的盘都要在第 $s$ 块首次启动。由[分块启动稿式 (1)](research/next64/blocks.md)，活动三柱上的总盘数至多八。故停柱上冻结 $t\ge m-8$ 枚。若 $q\le m-2$ 则同理倒放。两侧长度各至少 $\Phi_4(t)$。当停柱异于对应侧的整塔端点时，冻结组在该侧投影为完整转移。若停柱等于该侧端点，最大盘在第 $s$ 块内的动作表明该盘在这一块不在停柱。它从该端点离开或进入该端点时，冻结组曾全部让开。因此该侧须从原柱清空再复原，$t>0$ 时两向至少各启动 $t$ 枚，合计至少 $2(W(t-1)+1)>\Phi_4(t)$，其中 $W(d)=(\Phi_4(d+1)-1)/2$。

**两侧同时受限。** 若 $p,q\le m-2$，最大的两枚只能在第 $s$ 块完成三柱整塔转移，至少三个不同柱对段。另有 $a$ 枚较小盘在活动三柱上，则段间至少两次转移整塔。若 $a\ge6$，最小者至少走 $2\cdot2^5=64$ 步。因此 $a\le5$，停柱冻结数至少 $m-7$。同样有 $h\ge m-7$。这证明 (1)。取 (1) 右端对 $i\le s<j$ 的最大值，再与 $T_w,H_{ij}$ 取最小作为 $C_{ij}$。

#### 2. 每次启动后还需几步

记 $r$ 为实际新盘数。若 $r\ge19$，只保留其中最小的 $\rho=\min(21,r)$ 枚，仍按原块顺序、停柱和上界计。各块可以因删盘而变空。它们从 $A$ 的完美塔开始，最终都在 $y,z$ 上。令 $a_j=P_{0,j}$，$t_j=C_{0,j}$。

按大小顺序把保留的盘编号 $1,\ldots,\rho$。第 $d$ 枚首次启动若在块 $j$，则 $d\le a_{j+1}$。此时较小的 $d-1$ 枚只能在另两柱。停柱上的一组至多 $t_j$ 枚，因为它们在第 $j$ 块之前已整塔转移。另一组至多 $t_{j+1}$ 枚，因为区间截到这一步时也完成了转移，且这一组所在柱不同于该块停柱。两组所在柱均不是 $A$。故较小一组也至少有

$$
 h(d,j)=\bigl(d-1-\max(t_j,t_{j+1})\bigr)_+
$$

枚。这次启动后到下次启动之前，至少还要 $W(h(d,j))$ 步。理由是，若有下次启动，两根空闲柱中至少一根须被第 $d$ 枚或第 $d+1$ 枚用到。否则第 $d$ 枚只能在起柱和新到柱往返，下一枚无法启动。到首次被用时，原来在该柱的一组盘必须让开用到的两柱，形成四柱疏散。若这是最后一次启动，也有同一下界，延至终点即可。若两柱中有一根不允许终落，则该柱上的盘在终点已到两根允许柱上。否则两根都是允许终柱，第 $\rho$ 枚此后必须进入其中之一，仍须先让开。

以下两个限制用到尾段上界 $k_0=l_8$。

1. 若第 $\rho$ 枚在尾段启动，则终落 $z$ 的盘数 $e\le7$，其余 $\rho-e$ 枚在前八块完成到 $y$ 的整塔转移。由[逐块启动稿第 2 节](research/next64/height-activation.md)，须有
   $$
   \rho\le t_8+7,\qquad k_0\ge 2^{\max(0,\rho-1-t_8)}.
   $$
2. 若第 $\rho$ 枚在第 7 块首次启动，且
   $$
     k_0<W(\rho-9)+1,\qquad t_7+7<\rho,
   $$
   则这一块至多首次启动一枚。否则设有 $d\ge2$ 枚首次启动，由分块启动稿式 (1) 有 $d\le7$，冻结数 $t\ge \rho-8$，另有 $i=\rho-t-d$ 枚在活动柱上。若尾段把全部冻结盘都动过，则从冻结塔至少付 $W(t-1)+1$ 步，超出上界。因此至少一枚一直不动，停柱只能是 $z$，因为第 7 块停柱不同于 $y$。新启动的 $d$ 枚全比它大，只能终落 $y$，因而在第 7 块已三柱整塔转移到 $y$。这至少用 $2^d-1$ 个柱对段。由 $t\le t_7$ 知 $i+d\ge8$，故 $i\ge1$。段间反复转移那 $i$ 枚盘，最小者至少走
   $$
     (2^d-2)2^{i-1}\ge 2^{d-1}2^{i-1}\ge64
   $$
   步，矛盾。

**跨块记账。** 设 $v_d$ 为已经启动恰 $d$ 枚时，离下一次可启动或终点至少还缺的步数。初始 $v_0=0$，其余为正无穷。处理第 $j$ 块，依次对 $1\le d\le\min(\rho,a_{j+1})$ 更新。以 $u=v_{d-1}$ 为此前已有的最低耗时，当 $u<l_j$ 时作

$$
 v_d\leftarrow\min\{v_d,\ u+1+W(h(d,j))\}.
$$

第 1 条不满足时跳过第 8 块的 $d=\rho$ 更新。第 2 条适用时，第 7 块的 $d=\rho$ 只可用进块前的 $v_{\rho-1}$。全块更新后将有限的 $v_d$ 改为 $(v_d-l_j)_+$，上界为无穷时改为零。不可达的正无穷保持不变。

这里每次启动加一步，启动后的让开费用在下次启动之前付清，时间段互不重叠。用块长上界抵扣只会少记剩余费用。对任意真实路径，逐次启动的归纳表明，块内新启动时刻加上尚须支付的费用不小于相应的更新下界。未再启动的情形由保留原值覆盖。故尾段结束后若 $v_\rho\ne0$，该范围不可能。

#### 3. 与旧盘预算合并

若 $r\le18$，取 $\rho=18$，不用上述启动限制或总长检验。其余同第 2 节取 $\rho$。沿用[逐块启动稿第 3 节](research/next64/height-activation.md)的长度截断、旧盘费用 $Q_0$、连续段节省和虚拟盘下界 $B$，其中 $b=7$。$\rho=18$ 时 $r\le\rho$，$\rho=21$ 时对虚拟盘数 $6,10$ 都有 $(27-\rho-d)_+=0$，故 $B$ 仍为 $\Delta$ 的下界。$\rho\ge19$ 时检验总长度上界至少为 $64\rho-1344+B$。若 $Q_0+B\ge1407$，则逐步预算稿式 (1) 成立。剩余范围按第 2 节检查，仍无法排除时按整数切点二分一个未定长度。单点未排除即报错。

在仓库根目录运行[分配小图](research/next64/check_height_split.py)和[核验程序](research/next64/check_height_seven.cjs)。

~~~sh
python -B research/next64/check_height_split.py
node research/next64/check_height_seven.cjs
~~~

| $\rho$ | 18 | 19 | 20 | 21 |
|---:|---:|---:|---:|---:|
| 处理范围数 | 1 | 343 | 11267 | 279641 |

没有未排除的单点。这就排除了七次覆盖。$\square$

### A107. 九至十五次覆盖的长块分段

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent-100.md)。排除 $9\le b\le15,\ k+r\le100$。

#### 1. 计数准备

按永久底段稿第 2 节，置
$$
 m=\min(k,83),\qquad \rho=\min(27,100-m),\qquad
 K=100-\rho,\qquad \delta=\Delta-32(k-m).
$$
在 $k+r\le100$ 下有 $17\le\rho\le27$。对 $0\le e\le10$，有
$$
 32(27-e-r)_+\ge32(27-e-\rho)_+ +32(k-m).
$$
任取 $m$ 枚旧盘，以 $Q_m$ 计其在 $H$ 后的费用。仍用高度修正 $K-m$，累计前段费用补 $32(K-m)$。因此只须排除
$$
 Q_m+32(K-m)+\delta\le32K-1250.
$$
保持十六次以上覆盖稿中 $F_i,S_i,G_i$ 的计算、短块节省、后段并盘和前段下界。如果某次计算未排空，则给下一个区间分为长至多二和长至少三两种，记为短、长。下面给出两个补充。

**首步并盘。** [后段并盘](research/next64/splice.md)的公式在 $i=0$ 同样有效。若 $e$ 枚从首步新盘动作后到真实终点都未占用 $x$，它们在首步后已只在两根空闲外柱。首步新盘动作前将补入的小塔直接从 $A$ 分配到这两根外柱，按该稿费用至多 $\Phi_4(e)$。然后播放首步新盘动作以及这 $e$ 枚和新盘在其后的实际动作，仍是四柱疏散。令 $q_e$ 为这 $e$ 枚在首步后的费用，则
$$
 q_e+\delta\ge64e-\Phi_4(e)+32(27-e-\rho)_+ .
$$
所以预留费用在 $i=0$ 也取并盘项，此时不加任何短块节省。

#### 2. 长块中的两次观察

沿用十六次以上覆盖稿第 2 节的区间费用 $A(m_0,p,u)$ 和 $A_0(m_0,p,u)$。前者要求这 $m_0$ 枚无一静止在 $x$ 上，后者允许静止。$p,u$ 是区间两端位于 $x$ 的枚数。以下只对标记为长的基本区间 $[t_i,t_{i+1}]$ 增补下界，不改变永久底段状态的观察端点。

先将 $A,A_0$ 定义中的 $J$ 换为该稿第 4 节的长块下界 $J_i$，分别记为 $A^*,A_0^*$。这是因为整段未访问 $x$ 的组恰好满足使用 $J_i$ 的条件。允许静止的情形仍是删去所有静止在 $x$ 上的盘后再按可能的盘数取最小。

在本块第二步新盘动作刚结束时再观察。此刻 $x$ 上有 $g$ 枚所选盘，空闲活动柱有 $f$ 枚，停柱上有 $s-f$ 枚，其中 $s=m_0-g$。从本块第一步到第二步为左段，其后至 $t_{i+1}$ 为右段。设
$$
\begin{aligned}
 a_0&=\max\{D((p-g)_+),\ D((g-p)_+)+V(f)\},\\
 a_1&=\max\{R(p),R(g)+V(f)\},\\
 b_0&=\max\{A_0(m_0,g,u),\ V(f)+V(s-f)+D((g-u)_+)\},\\
 b_1&=\max\{A(m_0,g,u),\ V(f)+V(s-f)+R(g)\}.
\end{aligned}
$$

* 左段费用至少为 $a_0$。在 $x$ 的盘减少时，净减少的枚数可从左端整塔投影至右端两外柱。增加时则倒放这项。第二步的空闲活动柱在第一步必已用过，因此该柱上的 $f$ 枚倒放得 $V(f)$，与倒放净增加项的盘组不交。若左段内有一刻这 $m_0$ 枚都不在 $x$，则左段左、右两端在 $x$ 的两组各自在相应方向都全部动过，费用至少为 $a_1$。
* 右段费用至少为 $b_0$。第二、第三步合用本块三根活动柱，再接覆盖完成动作，故右段仍满足完整覆盖的区间条件，使用原始的 $A_0$ 即可。也可分别正放两堆外盘，再加上净离开 $x$ 的盘。若右段内有一刻这组盘都不在 $x$，则可用 $A$，并且起始在 $x$ 的这 $g$ 枚全动，所以至少有 $b_1$。

若整个基本区间中没有一枚始终静止在 $x$，则两段至少有一段满足上述清空条件。事实上 $p=0$ 时左端已经适合。$p>0$ 时，左端在 $x$ 的最大所选盘首动刚结束，较小的已让开，较大的此前又不能进入，故可用此刻。这只要求所选的 $m_0$ 枚在这时全在外，不要求所有旧盘都在外。

于是可将长块上的费用更新为
$$
\begin{aligned}
 \widehat A_0(m_0,p,u)&=\max\{A_0^*,\ \min_{g,f}(a_0+b_0)\},\\
 \widehat A(m_0,p,u)&=\max\{A^*,\ \min_{g,f}\min(a_0+b_1,a_1+b_0)\}.
\end{aligned}
$$
取 $0\le g\le m_0$，$0\le f\le\lfloor s/2\rfloor$。当真实 $f>s/2$ 时，用 $s-f$ 代替，右段两塔之和不变，左段下界只可能减少。程序对每个 $g$ 先把 $a_0,a_1$ 中的 $V(f)$ 改为零、把 $b_0,b_1$ 分别降至 $A_0,A$。若这样两个最小值都不会更新，跳过此 $g$。

在十六次以上覆盖稿第 3 节的两种转移中，对已标记的长块将 $A,A_0$ 换成上面两式。单列 $d$ 枚时，这些盘另计 $J_i(d)$，两段计数只用于另外的 $m_0$ 枚，因而各组费用可相加。向前递推的 $G_i$ 仍只在前段下界中取最大，不与本节的两段费用重复相加。

#### 3. 有限核验

先按[三目标分配稿](research/next64/height-split.md)核验四柱小图，再运行[整数核验程序](research/next64/check_persistent_100.cjs)。它独立重算上述各表。

~~~sh
python -B research/next64/check_height_split.py
node research/next64/check_persistent_100.cjs
~~~

每档检查 $\rho=17,\ldots,27$。下表中叶子数、保留状态数按各档全部 $\rho$ 合计，最晚空层从 0 起计。

| $b$ | 叶子数 | 最多标记的块数 | 最晚空层 | 累计保留状态数 |
|---:|---:|---:|---:|---:|
|9|54|9|9|4664854|
|10|32|4|10|2744143|
|11|28|4|11|2415848|
|12|23|3|12|2001657|
|13|22|3|13|1935913|
|14|16|2|14|1427665|
|15|13|1|14|1145863|

合计 77 组初始参数，全都在各自最晚一层或更早排空。按永久底段稿的归纳，反例本应在每层至少保留一个状态，故命题成立。

### A108. 六枚虚拟盘的插入费用

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/virtual-six-auto.md)。

#### 1. 所求下界

设四柱新盘路径从 $A$ 的 $r$ 盘整塔疏散到 $y,z$，移动 $L$ 步。设 $b\ge1$，第 $0,\ldots,b$ 块为按覆盖分出的非空三柱块，每块第一步计入该块，之后为不再用 $y$ 的尾段。末非尾块含有 $y$ 的末用动作。记第 $j$ 个非尾块长为 $\ell_j$，给定其上界 $l_j\in\{1,2,\ldots\}\cup\{+\infty\}$。定义 $U$ 为下文算法返回的节省量，则
$$
 \Delta=L-64r+1344
 \ \ge\ 384-17(b+2)+32(21-r)_++U.
 \tag{1}
$$

在原四柱路径上加入六枚更小的虚拟盘。只要每个新盘动作前将虚拟盘放在该步空闲的两柱上，新盘动作便能照走。两次新盘动作之间可任意移动虚拟盘，只需遵守六枚盘之间的大小规则。首步前它们从 $A$ 整塔出发，末非尾块完成后让它们整塔落到 $y$，尾段就不再动。下文给出至多 $17(b+2)-U$ 步的插入方案。由四柱疏散下界 $V_4(r+6)\ge\max\{64(r+6)-1344,32(r+6)-480\}$ 即得 (1)。

#### 2. 盘位和转移

每块取一根未用柱 $W$。每个动作处的另一根空闲柱记为 $F$。长一的块可任选其未用柱之一为 $W$。以六位二进制数 $u$ 表示六枚虚拟盘各在 $W,F$ 中的哪一根，低位是最小盘，零、一分别表示 $W,F$。写 $P_{ab}(u)$ 为将 $W,F$ 具体取作柱 $a,b$ 的盘位。

四柱六盘图有 $4^6=4096$ 个顶点。一个顶点用每盘两位的柱号表示，柱内顺序由大小唯一确定。边为合法单盘移动。对每个 $P_{01}(u)$ 用广度优先搜索算至全部顶点的距离 $D_u$。图的无向性给出反向距离，柱号任意置换不改变距离。

在完成一个新盘动作后，令向量 $x_u$ 表示截至此处让虚拟盘处于 $P_{WF}(u)$ 的费用上界。每个分量可以用自己的路径。以下讨论下一次新盘动作。临时重命名当前的 $W,F$ 为 $0,1$，其余两柱为 $2,3$。若下一对空闲柱按停柱、另一柱的顺序为 $(a,c)$，则新向量可取
$$
 x'_v=\min_u\{x_u+D_u(P_{ac}(v))\}.
$$
若只知 $(a,c)$ 落在某个集合中，则对上式右端在该集合取最大。真实路径的柱对已经给定，因此对不同柱对可各取一个使费用最少的前一盘位，所得最坏上界对所有柱对同时有效。

* **起点。** 第一个新盘动作从 $A$ 出发，故 $A$ 在空闲两柱以外。重命名为 3，首向量为 $x_u=D_u(P_{23}(63))$。
* **块内。** $W$ 不变，若 $F$ 改变，则新对可重命名为 $(0,2)$，记相应运算为 $I$。若 $F$ 未变，可直接保留原向量。第 3 节将验证每个用到的向量都满足 $Ix\ge x$，故即使不预设相邻无序柱对不同，统一用 $I$ 也安全。
* **跨块。** 后块首步完成覆盖，必用前块停柱 $0$。故新对都不含 $0$，除去交换 $2,3$ 的对称性，只能为 $(2,3),(1,2),(2,1)$。对这三种分别取最小费用，再逐分量取最大，记此运算为 $J$。若前一块只有一步，则后块首步还需用到 $1$，保留全部三种仍为上界。
* **结束。** 末块用过 $y$，故 $y\ne W$。整塔到 $y$ 的费用上界为
  $$
   E(x)=\max_{a=1,2}\min_u\{x_u+D_u(P_{a0}(0))\}.
  $$
  这里 $a=1$ 对应 $y=F$，$a=2$ 代表其余两柱。

#### 3. 归一化与长度上界

$I,J,E$ 都保序，将所有输入分量加同一常数会使每个输出也增加该常数。对首块用首向量，往后每块开始时把前块归一化向量送入 $J$。设所得向量为 $x$。块长取 $l$ 时用 $y=I^{l-1}x$，计算
$$
  c=E(y),\qquad z=y-c\mathbf 1.
$$
以 $z$ 为新状态，另累计 $c$。虽在中途计算了 $E$，实际并不要求每块结束时合塔。由加常数的性质，累计值加上归一化向量恰好恢复原费用上界向量，直到最后一次才用 $E$ 真正合塔。于是累计各次 $c$ 便是总插入费用上界。归一化后的向量分量可以为负。基本整塔转移费 $\Phi_4(6)=17$，把首块的 $34-c$ 和以后各块的 $17-c$ 相加就得到 (1) 的 $U$。

[核验程序](research/next64/check_virtual_six.cjs)从初始状态出发，对每个遇到的入口向量从 $l=2$ 逐次应用 $I$。每一步都检查结果逐项不减。遇到相等时已有不动点，所有更大长度都用这个结果。若单调性或有限步稳定检查失败，程序即报错。因此实际块长不足上界时，仍可使用上界对应的向量。上界为一时也可放宽到二。对每个长度都计算并登记下一归一化状态，直到没有未处理的状态。六盘情形含初始状态共 260 个，每个状态均在长度不超过 24 时验证了相等。故对任何有限长度及无穷上界均有相应的转移。所有距离和归一化费用均以整数计算。

核验命令为 `node research/next64/check_virtual_six.cjs`。在同目录程序中使用 `const {fastVirtual}=require("./check_virtual_six.cjs")`，初始化 `const save=fastVirtual(6)`，以 `save(hi,b)` 返回 $U$。只读数组 `hi` 的前 $b+1$ 个值，分别是每块的长度上界。若另有尾长，应显式传入 $b$。任意大上界可用 `Infinity`，也可统一取 24 或更大整数。下表是所有非尾块采用同一上界时的部分返回值。

| 长度上界 | 1 块 | 2 块 | 3 块 | 4 块 | 10 块 | 15 块 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 12 | 19 | 24 | 60 | 91 |
| 3 | 4 | 7 | 12 | 15 | 39 | 60 |
| 4 | 3 | 5 | 9 | 11 | 29 | 45 |
| 5 | 2 | 3 | 6 | 7 | 19 | 30 |
| 6 | 1 | 1 | 3 | 3 | 9 | 15 |
| 7 | 0 | 0 | 0 | 0 | 0 | 0 |

一块的数值只演示表中首项，使用时同样要有首步从 $A$ 出发和末块用过 $y$ 的条件。

### A109. 八次覆盖的启动间隔与插入费用

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/height-eight.md)。排除斜率 64 最小反例中的八次覆盖。

#### 1. 启动间隔和费用

使用[七次覆盖稿](research/next64/height-seven.md)第 1、2 节，九个非尾块编号 $0,\ldots,8$，尾段编号 9。步骤、停柱、转移、正反启动上界的定义均不变。换言之，原稿中的末非尾块 7 改为 8，尾段 8 改为 9，末两处的 $t_7,t_8$ 顺次改用 $t_8,t_9$。原有的宽度 $0,\ldots,9$ 上界仍可用，对宽度 10 增加 $A_{10}=27,\ T_{10}=19$ 两个上限，依据为[盘数限制表](research/next64/block-bounds.md)。$H_{ij}$ 仍只需算到 19。整体转移的两侧估计、启动后同一组盘在下一次启动前的疏散，以及尾段两个必要条件的论证均逐块适用。启动检验照旧只在 $\rho=\min(21,\max(18,r))\ge19$ 时使用。

按[逐块启动稿](research/next64/height-activation.md)第 3 节取 $U_6,U_{10}$。另按[六盘插入稿](research/next64/virtual-six-auto.md)从九个非尾块的长度上界得到节省 $U$。三项都用长度范围的上端，40 表示无穷。六盘表在长度 24 以内已经稳定，所以输入 40 也覆盖了任意更长的块。于是
$$
 \Delta\ge B=\max\{214+32(21-\rho)_++\max(U_6,U),\ 150+U_{10}\}.
$$
其中 $214=6\cdot64-10\Phi_4(6)$，$150=10\cdot64-10\Phi_4(10)$。两次六盘插入可以任选其一，只取较好的节省。$\rho\ge19$ 时总长上界应至少为 $64\rho-1344+B$。

#### 2. 复核

以各长度下端按[逐步预算](research/next64/height-budget.md)计算旧盘费用下界 $Q_0$，与 $B$ 相加达 1407 即排除。其余范围做启动检验。若仍可能，则二分长度范围，未能排除的单点使程序报错。和七次覆盖共用[整数程序](research/next64/check_height_seven.cjs)，在[八次覆盖入口](research/next64/check_height_eight.cjs)传入 $b=8$，相应地启用六盘表。仓库根目录运行

~~~sh
python -B research/next64/check_height_split.py
node research/next64/check_virtual_six.cjs
node research/next64/check_height_eight.cjs
~~~

| $\rho$ | 18 | 19 | 20 | 21 |
|---:|---:|---:|---:|---:|
| 处理范围数 | 1 | 303 | 14311 | 1271329 |

全部排除。由逐步预算稿第 1 节，$m=\min(k,83)$ 枚旧盘的费用加上 $\Delta$ 至少为 $32m-1249$。和前段合计即矛盾。$\square$

### A110. 九至十五次覆盖的双重费用下界

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/persistent-all.md)。排除斜率 64 最小反例中余下的九至十五次覆盖。

#### 1. 目标和记账

沿用十六次以上覆盖稿第 1 节。取 $m=\min(k,83)$ 枚旧盘，记其 $H$ 之后费用为 $Q_m$。设 $K=83$，将 $K-m$ 计入各处永久高度，给旧盘累计前段费用加 $32(K-m)$。由
$$
 P\ge\max(32k-1248,64k-3904),\qquad n=k+r+1
$$
只要排除
$$
 Q_m+32(K-m)+\Delta\le1406,\qquad \Delta=L-64r+1344
 \tag{1}
$$
即可。这里不限制 $r$。程序从头计算所需的 $F_j,S_j,V,E,D,R,X,Y,J,W,C_5$ 各表，使用的参数及公式同十六次以上覆盖稿。

时刻 $t_i$ 是第 $i$ 个非尾块首步刚结束，$0\le i\le b$，$t_{b+1}$ 为真实终点。各 $t_i$ 的状态为 $(h,d,p,w)$，$h+d+p+w=K$，具体定义见[永久底段稿](research/next64/persistent.md)第 3 节。$h$ 是 $x$ 上永久静止的底段，$d$ 枚在外且大于最小的真实永久盘，$p$ 枚在 $x$ 且以后还会动，$w$ 枚在外且小于这枚永久盘。若无所选真实永久盘，以 $D_*$ 作分界盘。写 $z=K-h-d=p+w$。本稿公式中的 $z$ 都表示盘数。

#### 2. 长块下界也用于末区间

长度从本块首步数到下一块开始以前。末非尾块一直数到较早末用的允许柱 $y$ 的末用动作，含该步。取 $l=2$ 表示没有下界要求，$l=3,4$ 表示至少有相应步数。本节将[两段计数稿](research/next64/persistent-100.md)的 $A,A_0$ 记作 $A^{(2)}, A_0^{(2)}$，分别用于没有所选盘始终静止在 $x$、允许有此类盘的情形。三步、四步时以 $A^{(l)},A_0^{(l)}$ 记加强值。

对始终不在 $x$ 上的 $t$ 枚，其基本费用 $J_2(t)=J(t)$。对 $l=3,4$，依次取
$$
\begin{aligned}
 J_3(t)&=\max\{J_2(t),\ \min_{0\le f\le t}(2W(f)+W(t-f))\},\\
 J_4(t)&=\max\{J_3(t),\
 \min_{0\le f\le t}\max(2W(f)+W(t-f), W(f)+J_3(t))\}.
\end{aligned}
$$
在本块第二步完成时，设这组有 $f$ 枚在空闲活动柱。由[多次观察稿第 2 节](research/next64/height-advanced.md)，该组在此前至少付 $W(f)$，其后至少付 $W(f)+W(t-f)$。这给出 $J_3$。若 $l=4$，从第二步开始的剩余观察区间仍有至少三步，故其后还可用 $J_3(t)$。

对 $l=3,4$，先按十六次以上覆盖稿第 2 节将 $J$ 替为 $J_l$ 算两个基本下界，再按两段计数稿第 2 节分成左、右两段取最大值。右段的 $b_0,b_1$ 公式中分别使用 $A_0^{(l-1)}$、$A^{(l-1)}$，其余项不变。右段内含第二、第三步，仍具备完整区间的条件。末区间也适用，因为移位后两根允许外柱的末用动作都未过去，对没有再用的禁柱则正放到终点。始终在外的盘组仍可按[高度递推第 1 节](research/next64/height.md)的截断使用 $J$。末区间不用移位后的并盘，只在原 $t_b$ 并盘。

以下 $J_i^*, A_i, A_{0,i}$ 统一表示当前区间按已知长度选出的 $J_l,A^{(l)},A_0^{(l)}$。其中 $A_i$ 在程序中叫 `forward`，$A_{0,i}$ 叫 `stay`。

#### 3. 同时记录两个累计量

给定一条真实路径和在 $t_i$ 的状态，写
$$
 P_i=32(K-m)+\text{从 }H\text{ 到 }t_i\text{ 的所选旧盘总费},\qquad
 D_i=\text{其中属于此时 }d\text{ 枚的费用}.
$$
这里带下标的 $D_i$ 是实际费用，和整塔至两外柱的函数 $D(\cdot)$ 区分。对每个状态，程序保存两个下界
$$
 c\le P_i,\qquad a\le P_i+D_i.
$$
第二项对永久外盘的步数多计一次，仅用于推导第一项的加强。它不直接加入疏散费用。两表初始各取零，不要求同一条路径同时取得两张表的最小值。

##### 当前观察处

先像十六次以上覆盖稿一样用前段估计和排除条件。再令
$$
 H_i^*=\max\{F_i(K-d),\ V(h+p)+S_i(w),\ V(K-d)-C_5(z)\}.
$$
则 $P_i-D_i\ge H_i^*$。第一项直接投影到 $d$ 枚以外的盘。即使有高度修正也成立，程序检查 $F_i(j)-F_i(j-1)\le32$。第二项按当前 $x$ 上的盘与其余 $w$ 枚分开，第三项把顶上 $z$ 枚按当前位置分配后倒放至 $H$。这正是永久底段稿式 (4) 中去掉 $d$ 枚费用后的计数。由整数性及 $D_i\ge S_i(d)$，依次更新
$$
 c\leftarrow\max\{c,\lceil(a+H_i^*)/2\rceil\},\qquad
 a\leftarrow\max\{a,c+S_i(d)\}. \tag{2}
$$
仍按未来来访稿第 1 节排除预算不够的状态，不给两张表加上新盘费用。

##### 向下一层转移

若 $h$ 不变，$d$ 枚也不变。到相邻状态原来使用的区间下界为 $v$，即两段计数稿中的 $A_{0,i}$ 与其他下界所取的最大值。于是 $c+v$ 和 $a+v+J_i^*(d)$ 分别是两张表的传入下界。第二项额外计一次 $d$ 枚在本区间的费用。

若 $h$ 增加，记新永久高度、新永久外盘数及新活动塔高分别为 $h',d',p'$。有 $d'\ge d$，且旧永久外盘组包含于新组。设 $u=h'-h+p'$。取
$$
 v=\max\{A_i(K-h,p,u),\
   J_i^*(d)+\max(A_i(z,p,u),E(p)+E(u))\}.
$$
正是十六次以上覆盖稿式 (2) 在当前区间的版本。第一张表仍使用该稿第 3 节的全部下界，第二张表使用
$$
 a+v+J_i^*(d)+S_{i+1}(d'-d). \tag{3}
$$
事实上 $D_{i+1}$ 等于原 $D_i$，加上原 $d$ 枚的本区间费用，再加新进入永久外组的 $d'-d$ 枚从 $H$ 到 $t_{i+1}$ 的全部费用。后者在 $t_{i+1}$ 均位于外柱，故可用最后一项。等式中分组依据是盘的身份，对新加入者不要求它们在更早时刻也在外。

程序固定 $h,d,u$，对各 $p$ 分别取 $c+v$ 及 $a+v+J_i^*(d)$ 的最小值，第二项随后才加 $S_{i+1}(d'-d)$。所有抵达同一新状态的候选逐表分别取最小。因此任何满足 (1) 的真实路径，都在各层同时满足两张表所记下界。

#### 4. 虚拟盘预算

记已标明上界的非尾块长度为 $\ell_j$，没标明时取 $+\infty$。实际短块只需上界二。另有一个分支使用上界三。记 $U_e(s)$ 为在编号 $0,\ldots,s-1$ 的非尾块上取得的虚拟 $e$ 盘节省，$s\le0$ 时取零。每次可跳过一块，或取以下一组，并跳过紧邻该组的上一块。

* 单块用[短块构造](research/next64/height-saving.md)的 $S_e(\ell_j)$，无上界时取零。
* 当 $e=6$ 时，连续两块各至多二步可省 12 步，连续三块各至多二步可省 19 步，见[虚拟六盘稿第 2 节](research/next/virtual-six.md)。

在这些选择之间取最大总节省。由于每组都多占用紧随其后的一次转移，上述间隔保证预算不重叠。置
$$
 B=\max_{0\le e\le10}\{64e-(b+2)\Phi_4(e)+U_e(b+1)\},\qquad \xi=\Delta-B\ge0 .
$$
第 $i$ 层从 $t_i$ 做并盘时，记
$$
 T_e(i)=64e-(i+1)\Phi_4(e)+U_e(i-1).
$$
这里 $i=0$ 的理由见两段计数稿第 1 节。设 $s$ 枚从本观察起一直不在 $x$ 上，它们在后段的费用加 $\xi$ 至少为
$$
 Z_i(s)=\max_{0\le e\le\min(s,10)}
 \{J_i^*(s-e)+(b-i)J(s-e)+T_e(i)-[e>0]B\}. \tag{4}
$$
$e=0$ 时只是每段的四柱费用之和。$e>0$ 时并入其中 $e$ 枚，其余按各段的四柱下界逐项相加。所有预算删选使用当前的 $B$ 和 $Z_i$。即使下一层获知更多短块，上层删选也已由当时的条件保证。两张表内的传入下界都不依赖于把 $\xi$ 加进费用，故更换 $B$ 不影响归纳。

#### 5. 末区间

设 $t_b$ 的状态为 $(h,d,p,w)$。除原有下界外，枚举终点在 $x$ 的所选盘数 $h+u$，其中 $0\le u\le z$。直到终点，$p$ 枚必全部动过。记这一段实际旧盘费用为 $v$。删去原 $h$ 枚后没有始终静止在 $x$ 的盘，因此 $v+\xi$ 至少为
$$
 g=\max\left\{\begin{aligned}
 &A_b(K-h,p,u),\\
 &Z_b(d)+A_b(z,p,u),\\
 &\min_{\max(p,u)\le n_0\le z}
  [Z_b(K-h-n_0)+B_0(p,u,n_0)]
 \end{aligned}\right\}.
$$
其中 $B_0$ 是十六次以上覆盖稿第 2 节的访问组下界。第一行全段计算，第二行分出原 $d$ 枚，第三行按实际访问 $x$ 的数目 $n_0$ 计费。最后一种情形，剩余的 $K-h-n_0$ 枚从本观察到终点始终在外，故 (4) 适用。

再记
$$
 H_*=\max\{F_{b+1}(K-d),\ V(h+u)+S_{b+1}(z-u)\}.
$$
这是从 $H$ 到终点删去这 $d$ 枚后的费用下界，仍含高度修正。故 $P_b+v\ge D_b+J(d)+H_*$。与 $P_b+v+\xi\ge P_b+g$ 相加，结合 $\xi\ge0$，得到
$$
 P_b+v+\xi\ge\max\left\{
 c+g,\quad
 \left\lceil\frac{a+g+J(d)+H_*}{2}\right\rceil,\quad
 F_{b+1}(K),\quad V(h+u)+S_{b+1}(K-h-u)
 \right\}.
$$
后两项直接用终点投影。若每个 $u$ 所得下界都超过 $1406-B$，即可排除此状态。没有区间费用被重复加入 (1)。

#### 6. 核验程序

[整数程序](research/next64/check_persistent_all.cjs)从第零块开始标记若干个非尾块。每遇到一个待标记的块，依次按长至少三、长至多二两种条件分别计算该层，并沿保留状态递归。其余块不作长度要求。当前层没有保留状态就不再分支。若 $b=9$ 时到终点仍有保留状态，记下完整的长短模式。重新从第零块计算，这次各层都可以使用全部已知短块的常规节省。若第 7 号块长至少三，另分成恰三和至少四两种。其他覆盖数若未排空，或重算还有保留状态，程序即报错。

$G_i$ 的更新仍用十六次以上覆盖稿第 4 节，对长块只使用第二步移位。为复用计算，先把每个候选写为 $\max(G_i,q)+w$。长块时把前段下界中的 $V(f)$ 从最大式各项中减去，再加进 $w$，即得这种形式。相同 $q$ 的 $w$ 仅取最小。用前缀最小和后缀最小制表的理由同[多次观察稿第 5 节](research/next64/height-advanced.md)。超过 1600 的下界降为 1600，高于 (1) 的费用上限。表中不可达标记为 $10^9$。所有用到的整数和数组下标均在精确表示范围内。

在仓库根目录运行以下命令，前两条分别核查三目标分配的小图和连续短块的虚拟六盘节省。

~~~sh
python -B research/next64/check_height_split.py
python -B research/next/check_virtual_six.py
node research/next64/check_persistent_all.cjs
~~~

下表的标记块数为首次核验时的最多标记数。叶子数按最终排空的分支计。保留状态数按每次实际计算的层累加，包括重算。

| $b$ | 标记块数 | 重算前未排空模式数 | 重算次数 | 叶子数 | 最晚空层 | 累计保留状态数 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 10 | 1 | 2 | 825 | 9 | 2137559 |
| 10 | 10 | 0 | 0 | 1015 | 10 | 2285567 |
| 11 | 11 | 0 | 0 | 1933 | 11 | 2781337 |
| 12 | 12 | 0 | 0 | 2699 | 11 | 3551803 |
| 13 | 7 | 0 | 0 | 128 | 13 | 2979317 |
| 14 | 4 | 0 | 0 | 16 | 14 | 1223685 |
| 15 | 3 | 0 | 0 | 8 | 15 | 824256 |

全部分支都已排空。若有满足 (1) 的反例，则其实际块长总会落入所查分支之一，且相应真实状态必须一直保留，与表中结果矛盾。因此命题成立。

### A111. 一般斜率下按入柱次序截断旧盘

这是我的推断，不是文献里的原话。详见[独立稿](research/general/按入柱次序截断旧盘.md)。一次截断与对所有时刻同时截断相结合，给出反例至少跳过四枚旧盘的必要条件。

#### 1. 选取按大小依次进入固定柱的盘

从五柱疏散中第一枚终态允许柱底盘永久落位的动作 $H:u\to x$ 开始。$H$ 以后，尚未启动的 $r$ 枚大盘称为新盘，费用为 $L$，它们在 $x$ 以外的四柱完成一次疏散。此前动过的盘中除刚刚固定的底盘外任选 $m$ 枚旧盘，记这些盘在 $H$ 后的费用为 $Q$。它们都比新盘小，而且每枚都在 $H$ 后动过，因为否则另有允许柱的底盘更早永久落位，或终点未清空禁柱。

按时间从前到后，取若干旧盘各一次进入 $x$ 的动作，使相应盘从大到小严格排列。称为一条链。链长为 $h$，跳过的旧盘数为 $g=m-h$。每枚链上盘只保留从 $H$ 后到选定入柱动作（含该步）的运动。其余动作数记为 $R$，包括跳过的盘的所有动作和链上各盘所选时刻以后的所有动作。

**截断引理。** 对每条链都有
$$
 Q\ge V_5(m-g)+R .
 \tag{1}
$$
只看链上盘。每枚盘在选定动作后就停在 $x$，以后所需移动的盘都比它小，故把它留在此处不影响后续合法性。投影在末端形成整塔。所有这些盘都比 $H$ 固定的底盘小，所以在 $H$ 刚结束时避开 $x,u$。倒放得一次疏散。全过程未用到任何三目标分配上界。

#### 2. 从末端逆向选择

现从小盘到大盘扫描所选旧盘。截止时刻初取路径终点之后。对每枚盘，若它在 $H$ 之后且在当前截止以前进入过 $x$，选取最后一次这样的入柱动作，并将截止改为该动作。若没有，则跳过该盘，不改截止。最后按时间正向排列，得到第 1 节的一条链。

把选定动作按时间正序记为 $\tau_1<\dots<\tau_h$，对应盘为 $c_1>\dots>c_h$。令 $\tau_{h+1}$ 为路径终点之后。以下性质直接来自逆序选择。

* 对跳过的盘 $e$，设 $c_j$ 为链上比它小的最大盘，若不存在就令 $j=h+1$。在 $H$ 到 $\tau_j$ 之前，$e$ 没有进入过 $x$。
* 对链上盘 $c_j$，在 $\tau_j$ 之后到 $\tau_{j+1}$ 之前，它没有再次进入 $x$。

#### 3. 用一枚小盘接入四柱

若 $g\ge1$，则
$$
 L+R\ge V_4(r+1)-1+(g-1).
 \tag{2}
$$
在四柱上把一枚虚拟小盘放在新盘塔顶。任取一枚跳过的盘 $e$。它在 $H$ 后位于外柱，至多一步就能把虚拟盘移到该柱，之后让虚拟盘跟随 $e$。保留全部新盘动作。若跟随盘在四根外柱间移动，就让虚拟盘照做。虚拟盘比所有新盘小，在跟随盘真实所在柱上时，绝不会挡住新盘原有的合法动作。

若跟随盘将进入 $x$，记这一步为 $t$。在所有 $\tau_j<t$ 中取最后一个。上述两条性质保证这个 $j$ 存在。第一次换盘时它已经达到跳盘的截止，后续每次换盘时下标严格增加。此处 $c_j$ 比当前跟随盘小，它已在 $\tau_j$ 进入过 $x$，在 $t$ 前必已让开，所以在 $t$ 时停在某根外柱。把虚拟盘移到它所在的外柱，至多一步，以后改为跟随 $c_j$。这一步用原跟随盘进入 $x$ 的动作支付。改跟 $c_j$ 之后只用它在 $\tau_j$ 以后的动作。若不再有下一次选定时刻，最后一次改跟的盘也就不能再进入 $x$。

因此全部跟随和换盘动作均可由 $R$ 中互不重复的动作支付。其余 $g-1$ 枚跳盘未被使用，且每枚至少动过一次。最后跟随盘仍在外柱，终点避开两根禁柱，所以虚拟盘与 $r$ 枚新盘一同完成四柱疏散。包括初始对位在内，总费用至多 $L+R-(g-1)+1$，即得 (2)。若有换盘，每次改跟的 $c_j$ 在 $\tau_j$ 后离开 $x$ 的动作还没有用过，可以再各增加一步下界。

#### 4. 对下一条斜率的应用

设 $s\ge1$，已有两条疏散下界 $V_5(n)\ge sn-C$ 和 $V_4(n)\ge2sn-D$，且 $\Delta=L-2sr+D\ge0$。由 (1)、(2) 得
$$
 Q+\Delta\ge
 \begin{cases}
 sm-C,&g=0,\\
 sm-C+(2-g)(s-1),&g\ge1 .
 \end{cases}
$$
故逆向选择跳过至多两枚盘时必有 $Q+\Delta\ge sm-C$。在[下一斜率最少反例的截断](research/general/五柱高覆盖的渐近排除.md)中，$s=2^a,\ m=\min(k,B_5(a+2)-1)$，反例须对每种选择的 $m$ 枚旧盘都满足相反的严格不等式。因此每一种选择的逆向扫描都至少跳过三枚。

#### 5. 任意时刻改变截断的盘集

在第 4 节的最少反例中，令 $s=2^a\ge8$，以下证明必须 $g\ge4$。取 $H$ 后任意时刻 $t$（允许刚完成 $H$）。令

* $A(t)$ 包含所有跳盘和所有 $\tau_j\le t$ 的链上盘。
* $q(t)$ 为 $A(t)$ 中在外柱的盘数。
* $R(t)$ 为第 1 节的 $R$ 中在 $t$ 之后的费用。

这时 $A(t)$ 中在 $x$ 上的盘，都大于尚未到选定时刻的每枚链上盘。对已经入选的盘，这是选择顺序。对跳盘，只要链中还有更大的盘未到选定时刻，它的截止就尚未到来，不可能在 $x$ 上。这里也包含比链上所有盘都小的跳盘，它从未进入 $x$。

因此当前 $x$ 上属于 $A(t)$ 的盘可以全部从此留在那里。先只看这些盘和未到选定时刻的链上盘，保留各自到 $t$ 为止的真实动作。此后前者静止，后者在各自选定时刻截断，就在 $x$ 形成 $m-q(t)$ 盘整塔。没有用到 $R(t)$ 中的任何一步。用倒放疏散及反例严格不等式，得
$$
 R(t)+\Delta< s q(t).
 \tag{3}
$$

若 $r=0$，则 $\Delta=D= s(a^2+3a+2)$，由第 1 节已须 $g>D/s$。以下取 $r>0$。令 $t_0$ 为第一步新盘动作刚完成时，$t_1,\ldots,t_b$ 为新盘用齐四根外柱的各次完整覆盖刚完成时，扫描计到允许外柱较早末用的当步，完成动作兼作下次扫描首步。若某根允许外柱从未使用，取 $b=0$。另令 $t_{b+1}$ 为路径终点，置 $Y_i=R(t_i)+\Delta$。

若 $b=0$，由[虚拟盘插入](research/general/五柱高覆盖的渐近排除.md)在三枚处有 $\Delta\ge6s-10>3s$，已排除 $g\le3$。以下取 $b\ge1$。在各段 $[t_i,t_{i+1}]$，左端在外的 $q(t_i)$ 枚都要移动。新盘刚使用的两柱无旧盘，另两柱在下一次覆盖中会使用。若已是末段，某根未再使用的空闲外柱必为禁柱且终点清空。这些盘全段的动作都属于 $R$。故
$$
 Y_0\le sg-1,\qquad Y_{b+1}=\Delta,\qquad
 Y_i-Y_{i+1}\ge q(t_i)\ge 1+\lfloor Y_i/s\rfloor.
 \tag{4}
$$
第一式由第 1 节和严格违例直接得到。于是
$$
 b+1\le \int_\Delta^{sg-1}\frac{du}{1+\lfloor u/s\rfloor}.
 \tag{5}
$$
每一段 $[Y_{i+1},Y_i]$ 单独积分即至少为一。

设 $g\le3$。由 (5)，
$$
 b+1\le
 \begin{cases}
 11s/6-\Delta-1/3,&0\le\Delta\le s,\\
 4s/3-\Delta/2-1/3,&s\le\Delta\le2s,\\
 s-\Delta/3-1/3,&2s\le\Delta<3s .
 \end{cases}
$$
另一方面[虚拟盘插入](research/general/五柱高覆盖的渐近排除.md)在一枚和三枚处给出
$$
 b+1\ge\max\left(2s-\Delta,\frac{6s-\Delta}{5}\right)-1.
$$
在前三个区间逐个相减，下界均比上界至少大 $s/6-2/3>0$，矛盾。于是 $g\ge4$。$\square$

### A112. 五柱至 120 盘及全域斜率 64

这是我的推断，不是文献里的原话。详见[独立稿](research/next64/五柱至120盘.md)。全部覆盖次数已逐项合并。[独立小图复核](research/audit120/edges.md)比较了 4544 个区间下界，其中 4022 个等于放宽条件后的最小费用，未见高估。该复核只涉及 1 至 8 枚旧盘，不能代替一般证明。

#### 1. 定理及 120 盘的数值

$d_5(N)$ 是整塔从一柱移到另一柱的最少步数。$V_5(n)$ 是从起柱 $A$ 的完美塔出发，使 $A$ 和另一指定柱 $B$ 同时空出的最少步数。则本稿给出的结论为
$$
 \begin{aligned}
 V_5(n)&\ge64n-3905 &&(n\ge0),\\
 V_5(n)&=64n-3905 &&(83\le n\le119),\\
 d_5(N)&=128N-7937 &&(84\le N\le120).
 \end{aligned}
$$
结合此前各段，Frame–Stewart 构造在五柱 $1\le N\le120$ 达到最优。

| 整塔盘数 $N$ | 疏散盘数 $n=N-1$ | $V_5(n)$ | $d_5(N)$ |
|---:|---:|---:|---:|
| 84 | 83 | 1407 | 2815 |
| 96 | 95 | 2175 | 4351 |
| 100 | 99 | 2431 | 4863 |
| 102 | 101 | 2559 | 5119 |
| 110 | 109 | 3071 | 6143 |
| 119 | 118 | 3647 | 7295 |
| 120 | 119 | 3711 | 7423 |

理由是 $d_5(n+1)=2V_5(n)+1$。最大盘首动前和末动后各需一次疏散，后者用倒放看。反过来，先疏散，再将最大盘移到 $B$，交换 $A,B$ 后倒放疏散路径即可。这也说明最大盘动多次不会改善整塔最少步数。

#### 2. 最小反例与共同预算

已有 $V_5(n)\ge32n-1249$，对全部盘数成立。若第一行的全域下界有反例，取盘数 $n$ 最小者及其中一条最短路径。两直线交于 $n=83$，故 $n\ge84$。每盘至多走 63 步，否则删去它及其动作，保留其余盘相对大小，会给出更小反例。

终点各非空允许柱的底盘中，取最早完成最后一次移动的一枚 $D_*$，记这一步为 $H:u_0\to x$。此步刚结束时，除 $D_*$ 外已经启动的 $k$ 枚称旧盘，尚未启动的 $r$ 枚称新盘，$n=k+1+r$。盘必按从小到大顺序启动。所有新盘都比 $D_*$ 大，故在余下路径中只能用 $x$ 以外四柱。每枚旧盘在 $H$ 后都要动过，否则禁柱未清空或某允许柱更早固定了底盘。相邻两次新盘动作的无序柱对不同，否则同一枚新盘往返，删除这两步仍合法，违背最短性。这里旧盘都小于新盘。

记至 $H$ 含该步的费用为 $P$，之后的旧、新盘费用分别为 $Q,L$。新盘投影是一条四柱疏散。第 $k+1$ 枚盘首动以前，较小的 $k$ 枚已经完成一次疏散。结合最小性得
$$
 \begin{aligned}
 P&\ge 1+V_5(k)\ge\max(32k-1248,64k-3904),\\
 \Delta&=L-64r+1344\ge0.
 \end{aligned}
$$
取 $m=\min(k,83)$ 枚旧盘，记其在 $H$ 以后的费用为 $Q_m$。若
$$
 Q_m+\Delta\ge32m-1249, \tag{1}
$$
就有
$$
 P+Q+L\ge(64k-3904+32(83-k)_+)+(32m-1249)+64r-1344
 =64n-3905.
$$
因为 $(83-k)_++m=83$。因此只需证明 (1) 或直接证明相同的总费用下界。特别地 $k>83$ 时不该要求 $Q_m$ 独自承担随 $k$ 增长的部分。

#### 3. 按覆盖次数分支

另两根允许柱记作 $y,z$，$y$ 是新盘较早末用的一根，未使用按在 $H$ 末用处理。扫描新盘动作至 $y$ 末用当步。自首步起，每当四根外柱 $A,B,y,z$ 全被用过，记一次完整覆盖，再从刚完成覆盖的这一步重新扫描。总次数记为 $b$。没有动作可扫时取零。分块时，覆盖完成动作只计入后一块的长度。最后一个非尾块包含 $y$ 的末用，其后的尾段不用 $y$。当 $b\ge1$ 时非尾块共有 $b+1$ 个，每块至多使用三柱，后一块首步用到前块未用的每根柱。

| 完整覆盖次数 | 适用的证明 | 核验内容 |
|---|---|---|
| 0 | [零覆盖](research/next64/zero.md) | 尾段递归补盘，另计回到 $A$ 的旧盘 |
| 1 | [一次覆盖](research/next64/one.md) | 两块拼接和静止盘递推 |
| 2 | [$r\le11$ 的权重](research/next64/two.md)和[其余两次覆盖](research/next64/height-two-all.md) | 权重逐项核验和逐步观察 |
| 3、4 | [逐步费用与块长范围](research/next64/height-budget.md) | 四柱分配、观察间费用和分支划分 |
| 5、6 | [逐块启动限制](research/next64/height-activation.md) | 启动数与整塔容量 |
| 7 | [相邻启动间隔](research/next64/height-seven.md) | 跨块保留尚需的步数 |
| 8 | [八次覆盖](research/next64/height-eight.md)和[六枚虚拟盘的插入](research/next64/virtual-six-auto.md) | 启动间隔与六盘图上的有限状态表 |
| 9 至 15 | [永久外盘费用](research/next64/persistent-all.md) | 同时记录前段总费及其中永久外盘所占费用 |
| 至少 16 | [较多覆盖](research/next64/persistent-many.md) | 逐项处理到 36 次，其余在第 37 次后保留尾区间 |

前两行给出总费矛盾。其余各行在最小反例假设下分别排除相应分支，使用 (1) 或更强条件。九至十五次处引用[长块的区间计数](research/next64/persistent-100.md)只用其区间下界和首步并盘论证，重新核验全部状态，不继承那里 $k+r\le100$ 的数值限制。两次覆盖的旧稿也只调用其中不限制 $n$ 的 $r\le11$ 部分。所有 $b$ 均已覆盖，不再预设 $n$ 的上限。由此排除最小反例，得到全域下界。

各分支共用[新盘分块](research/next64/blocks.md)、[旧盘投影](research/next64/height.md)、[按指定位置分配](research/next64/height-split.md)、[后段并盘](research/next64/splice.md)及[短块插入](research/next64/block-bounds.md)中的相应引理。四柱结果见 [Bousch 的四柱定理](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/)及 [Grosu 引理 12 和 16](https://arxiv.org/pdf/1508.04272)。

#### 4. 达到下界的路径

取 $83\le n\le119$。令 $a=\max(56,n-35)$ 和 $v=n-a$，则 $56\le a\le84$，$27\le v\le35$。先把最小 $a$ 枚在五柱上整塔转移到一根允许柱，再用其余四柱疏散剩余 $v$ 枚。总费用恰为
$$
 d_5(a)+V_4(v)=(64a-2561)+(64v-1344)=64n-3905 .
$$
特别地，120 盘整塔的第一次疏散先转移 84 枚，再疏散 35 枚，共 $2815+896=3711$ 步。移动最大盘，再对称返回，共 $2\cdot3711+1=7423$ 步。$\square$

#### 5. 如何复核及下一条斜率

在仓库根目录用 Python 3 和 Node.js 运行[总核验程序](research/check/verify_120.py)，不要启用 Python 的优化模式。

~~~sh
python -B research/check/verify_120.py
~~~

程序先运行[前一段总核验](research/check/verify_84.py)，其中包含对连续短块的[虚拟六盘核验](research/next/check_virtual_six.py)。随后运行本阶段的分支程序，重建小图、检查权重和各类有限递推，最后独立计算 $84\le N\le120$ 的整塔构造。核验没有枚举 $5^{120}$ 个配置。计算所依据的路径分解、投影条件及状态递推的完备性须由数学论证保证。另有[至 102 盘的核验](research/check/verify_102.py)，以旧的九至十五次覆盖计数替换本稿的双重计费，作为较短区间的交叉核对。

本稿下界对 $n\ge120$ 仍成立，但第 4 节的构造不再沿这条直线。下一步是证明 $V_5(n)\ge128n-11521$，它与斜率 64 的直线相交于 $n=119$。仅用本稿，121 盘整塔还有 $7551\le d_5(121)\le7679$，其中上界可先转移 85 盘，再用四柱转移 36 盘。

### A113. 从第 128 级起的覆盖次数和余费限制

这是我的推断，不是文献里的原话。详见[独立稿](research/general/低覆盖的显式排除.md)。若至斜率 $2^a$ 的全部下界成立且 $a\ge128$，则下一条线的最小反例必须满足 $b+2>2^a/63$。

#### 1. 结论

置 $s=2^a$，$a\ge128$。假设五柱 Frame–Stewart 疏散费用的全部斜率至 $s$ 的下界已经成立。若斜率 $2s$ 有最少盘数反例，采用[高覆盖稿第 1 节的切分与截断](research/general/五柱高覆盖的渐近排除.md)，则反例的完整覆盖数 $b$ 满足
$$
 x=\frac{b+2}{s}>\frac1{63},\qquad b\ge\frac{s}{64}.
 \tag{1}
$$
记 $l=\lfloor(b+2)/17\rfloor$，所取旧盘在第 $l$ 次覆盖刚完成以后的费用为 $F_l$。则
$$
 F_l<46s,\qquad x\ge1/2\ \Longrightarrow\ F_l<30s.
 \tag{2}
$$

记 $\Phi_p$ 为 Frame–Stewart 整塔构造步数，$V_p$ 为实际最小疏散步数，$W_p(n)=(\Phi_p(n+1)-1)/2$，$B_p(t)=\binom{t+p-3}{p-2}$。以下 $\Phi_4$ 在实数上按相邻整数线性插值。写
$$
 K=B_5(a+2)-1,\quad A=a^2+3a+4,\quad
 C=sK-W_5(K),\quad D=s(A-2).
$$
由差分表 $W_5(K)=sA-1,\ \Phi_5(K)=2s(A-1)-1$。第一枚允许柱底盘永久落位到固定柱的动作记为 $H$。$H$ 后 $r$ 枚新盘只能使用其余四根外柱。设新盘费用为 $L$，$\Delta=L-2sr+D,\ \delta=\Delta/s$。旧盘从 $H$ 时已启动且不含固定底盘的 $k$ 枚中任选 $m=\min(k,K)$ 枚，费用为 $Q$。由[高覆盖稿式 (2)、(3)](research/general/五柱高覆盖的渐近排除.md)，
$$
 Q+\Delta<sm-C\le sA-1,\qquad
 \delta\ge J(x):=\max_{d\in\mathbb Z_{\ge0}}(2d-x\Phi_4(d)).
 \tag{3}
$$
每枚旧盘在 $H$ 后都动过，故 $Q\ge\Gamma(5,m)\ge\Phi_5(m)/27$。因为 $\Phi_5$ 在 $m\le K$ 时每枚增量至多 $2s$，$sm-\Phi_5(m)/27$ 在此范围非减。于是
$$
 A-\delta>\frac{2(A-1)}{27}.
 \tag{4}
$$

#### 2. 向任意三根目标柱分配

记 $U(z)$ 为在五柱上将 $z$ 盘从任一整塔重排至指定三根柱上的任意配置的统一构造上界，$U(0)=0$。当 $B_5(t)<z\le B_5(t+1)$ 时，可取
$$
 U(z)\le8\Phi_5(z),\qquad t\ge104\ \Longrightarrow\ U(z)\le2\Phi_5(z).
 \tag{5}
$$

若 $1\le m'\le z$，择一根异于起柱和全部目标的暂存柱，将最小 $z-m'$ 枚移到该柱。余下 $m'$ 枚在四柱上按从大到小处理每枚目标异于起柱的盘，把上方整塔移开再复原。最后递归分配暂存的盘。费用满足
$$
 U(z)\le\Phi_5(z-m')+U(z-m')+v(m'),\qquad
 v(m')=\sum_{i=0}^{m'-1}(2\Phi_4(i)+1)\le2m'\Phi_4(m').
 \tag{6}
$$
最后一式用 $\Phi_4(i)\le\Phi_4(m')-1$。

先证第一界。$t=0$ 直接成立，$t\ge1$ 取 $h=\lceil t/2\rceil,\ m'=B_4(h)$。因 $m'\le B_4(t)=B_5(t)-B_5(t-1)$，按盘数归纳只需在 $z=B_5(t),B_5(t+1)$ 两端检验 $9\Phi_5(z-m')+v(m')\le8\Phi_5(z)$。中间各点由左边的凸性和右边的线性得到。两端分别等价于
$$
 \Phi_5(B_5(t))+v(m')\le9m'2^{t-1},\qquad
 \Phi_5(B_5(t+1))+v(m')\le9m'2^t .
$$
用 $\Phi_5(B_5(t))=(t^2-t+2)2^{t-1}-1$。在 $t=1,\ldots,11$，$m'$ 可能为 $1,3,6,10,15,21$，对应 $v$ 依次为 $1,11,68,304,1119,3633$。两式右减左的较小值依次为
$$
 7,\ 4,\ 66,\ 70,\ 445,\ 573,\ 2641,\ 3793,\ 14498,\ 20898,\ 75216.
$$
对 $t\ge12$，用 $\Phi_4(B_4(h))=(h-1)2^h+1\le h2^h$ 得
$$
 v(m')/2^{t-1}\le4m'h\,2^{h-t}\le m'/2.
$$
这里 $4\lceil t/2\rceil 2^{-\lfloor t/2\rfloor}\le1/2$ 可按奇偶分别验证。由于 $m'\ge t(t+2)/8$，有 $(9-1/2)m'\ge t^2+t+2$，故两式成立。

再证第二界。对 $t\ge96$ 改用 $h=\lceil7t/8\rceil,\ m'=B_4(h)$。仍有 $m'\le B_4(t)$，且 $m'\ge3(t^2+t+2)/8$。按同样的两个端点计算，得
$$
 \Phi_5(z-m')\le\tfrac58\Phi_5(z),\qquad
 v(m')\le\tfrac1{20}\Phi_5(z).
$$
后一式用 $2h\,2^{h-t}\le1/20$（在每组 $8i\le t<8i+8$ 用 $h\le7i+7$，$i\ge12$）及 $m'2^t\le\Phi_5(B_5(t))$。若 $t\ge104$，连续九层的指数均至少 $96$，因为每层至多降低一。故从 $r_0=8$ 起反复取 $r_{i+1}=5(1+r_i)/8+1/20$，九层后 $U(z)/\Phi_5(z)\le r_9=9/5+(8-9/5)(5/8)^9<2$，得 (5)。

#### 3. 完整覆盖之间的余费

当 $b\ge1$ 时，记 $t_0$ 为新盘首步刚结束时，$t_i$ 为第 $i$ 次完整覆盖动作刚结束时，$t_{b+1}$ 则为路径终点。从 $t_i$ 起的旧盘余费记为 $F_i$，$F_{b+1}=0$。置
$$
 y_i=(F_i+\Delta)/s,\qquad T_i=F_i-F_{i+1}.
$$
于是 $y_0<A,\ y_{b+1}=\delta$。在 $[t_i,t_{i+1}]$ 中以固定柱上静止底段的最小盘为分界，若为空则以 $H$ 固定的底盘为分界。其余所选旧盘中较小者 $z$ 枚，较大者 $g$ 枚。全部都在这段中动过，后 $g$ 枚不用固定柱。这里 $0\le i\le b$，第一段也是完整覆盖，末段未再使用的空闲外柱是终点要清空的禁柱。

如[高覆盖稿第 3 节](research/general/五柱高覆盖的渐近排除.md)，将静止组和 $z$ 枚合塔，只需重排顶部 $z$ 枚到 $t_i$ 所在位置，再倒放至 $H$，得到 $m-g$ 枚的疏散。以 $Q-F_i\ge s(m-g)-C-U(z)$ 代入 (3)。本段费用按不相交盘组使用全动下界，以及[按柱数递推稿第 1 节](research/next64/height.md)中的四柱端点下界，得
$$
 s y_i< s g+U(z),\qquad
 T_i\ge\Phi_5(z)/27+G(g),\quad
 G(g)=
 \begin{cases}
 0,&g=0,\\
 (\Phi_4(g+2)-1)/4,&g\ge1 .
 \end{cases}
 \tag{7}
$$
因此
$$
 T_i\ge G(g)+(s/216)(y_i-g)_+.
 \tag{8}
$$

#### 4. 对大余费的覆盖次数积分

先以 $\Phi_4(g)/4$ 替换 (8) 中的 $G(g)$。置 $d_*=B_4(a-5)$。令 $f(y)$ 在 $[0,d_*]$ 上等于 $\Phi_4(y)/4$，在其后以斜率 $s/216$ 线性延长。前一段最后斜率 $s/256$，后一段原有斜率至少 $s/128$，故 $f\le\Phi_4/4$ 且增量斜率至多为 $s/216$。所以 (8) 推出 $T_i\ge f(y_i)$。

若 $y_j\ge d>0$，则
$$
 \begin{aligned}
 j&\le s\int_{y_j}^{y_0}\frac{dy}{f(y)}
 \le s\,H(d)+216\log a,\\
 H(d)&=\int_d^\infty\frac{4\,dy}{\Phi_4(y)} .
 \end{aligned}
 \tag{9}
$$
下文 $\log$ 为自然对数。每段 $[y_{i+1},y_i]$ 上的积分乘 $s$ 至少为 $T_i/f(y_i)\ge1$。在 $d_*$ 以上用 $f(d_*)\ge(a-6)s/128$，故这部分至多
$$
 216\log\left(1+\frac{128A}{216(a-6)}\right)\le216\log a.
$$
对 $v\ge2$，有
$$
 H(B_4(v))\le 8\log(2v/(v-1))\,2^{-v}.
 \tag{10}
$$
因为在 $[B_4(t),B_4(t+1)]$ 上，$\Phi_4(y)=(t-1+y-B_4(t))2^t+1$。略去末项一，逐段积分为 $4\log(2t/(t-1))2^{-t}$，求和即得。

#### 5. 排除 $x\le1/63$

若 $x\le1/63$，则
$$
 H(J(x))\le 0.9 x .
 \tag{11}
$$
确实 $J(x)$ 在相邻的 $2^{1-u}$ 之间线性，因为 $\Phi_4$ 的斜率为二的幂。$H$ 为凸函数，故只需检验区间两端。对 $x=2^{1-u},\ u\ge8$，取 $d=B_4(u)$ 得
$$
 J(x)\ge u^2-u+2-x\ge B_4(u+2).
$$
由 (10) 满足 (11)。在 $x=1/64,1/63$ 两端，取 $d=28$ 得 $J(x)\ge 56-769x\ge43.75$。从 $43.75$ 积分到 $45=B_4(9)$ 再用 (10)，得
$$
 H(43.75)\le\frac5{14.75\cdot256}+\frac{8\log(9/4)}{512}<0.9/64 .
$$

令 $\lambda=\lfloor\log_2(b+2)\rfloor,\ \theta=(b+2)2^{-\lambda}$，$u=a+1-\lambda$。在 (3) 取 $d=B_4(u)$，有
$$
 \begin{aligned}
 A-\delta&\le A-u(u+1)+2\theta(u-1)+x\\
 &=(2\lambda+2\theta)a+2+3\lambda-\lambda^2-2\theta\lambda+x\\
 &\le(2\lambda+2\theta)a+3.
 \end{aligned}
 \tag{12}
$$
当 $b=0$，(12) 与 (4) 直接矛盾。故取 $b\ge1$。在 (9) 取 $j=b+1,\ d=J(x)$，由 (11) 得
$$
 b+2\le2160\log a+10\le 2^{a/9}.
$$
末式在 $128$ 处成立，其后右侧的增长率更大。于是 $\lambda\le a/9$，由 (12)
$$
 A-\delta\le0.255 a^2,\qquad \delta\ge0.745 a^2 .
$$

这个范围还有更大的逐段费用。由 (5)，若 $z\le B_5(104)$，则
$U(z)\le 8\Phi_5(B_5(104))<0.001sa^2$。其余取 $U(z)\le2\Phi_5(z)$。因此 (7) 给
$$
 T_i\ge \Phi_4(g)/4+\frac{s}{54}(y_i-g-0.001a^2)_+ .
$$
用 $\Phi_4(g)/4\ge(s/54)(g-a^2/2)$，这是因为从 $B_4(a-3)<a^2/2$ 以后斜率至少为 $s/32$。合并得
$$
 b+1\le\frac{54(A-\delta)}{\delta-0.501a^2}.
 \tag{13}
$$
代入以上粗估得 $b+1<57$。于是 $\lambda\le5$，(12) 给 $A-\delta\le14a+3,\ \delta\ge a^2-11a$。再取 (13) 得
$$
 b+1\le\frac{54(14+3/a)}{0.499a-11}<15.
$$
故 $b+2\le15,\ \lambda\le3$，同理用 $A-\delta\le10a+3,\ \delta\ge a^2-7a$ 得 $b+1<10$。此时 $b+2\le10$，所以 $2\lambda+2\theta\le8.5$。于是 (12) 给出 $A-\delta\le8.5a+3$，与 (4) 矛盾。故 (1) 成立。

#### 6. 第 $l$ 个切点的余费

仍使用 (8)，这次保留完整 $G$ 并在整数间线性插值。取 $d_*=B_4(a-5)-2$，$f(y)$ 在 $[0,d_*]$ 上取为 $G(y)$，之后以斜率 $s/216$ 延长。仍有 $T_i\ge f(y_i)$。由同样的积分，若 $y_l\ge d\ge1$，则
$$
 l\le s\,H_2(d+2)+216\log a,\qquad
 H_2(w)=\int_w^\infty\frac{4\,dy}{\Phi_4(y)-1}.
 \tag{14}
$$
这里 $G(y)=(\Phi_4(y+2)-1)/4$ 对 $y\ge1$ 恒成立，且 $f(d_*)=(a-6)s/128$。(10) 对 $H_2$ 原样成立。

若 $F_l\ge cs$，则 $y_l\ge c+J(x)$。我们证明
$$
 17 H_2(c+2+J(x))\le0.95x
 \tag{15}
$$
在 $c=46,\ x\ge1/64$ 及 $c=30,\ x\ge1/2$ 均成立。由 (14)，这与 $l\ge sx/17-1$ 及 $216\log a+1<0.05s/(64\cdot17)$ 矛盾。

与 (11) 一样，只需检验相邻二的幂处，$x\ge2$ 时 $J(x)=0$。先取 $c=46,\ x=2^{-k}$，$1\le k\le6$。有
$$
 48+J(2^{-k})\ge48+(k+1)^2-(k+1)+2-2^{-k}\ge B_4(k+7).
$$
因此 (10) 对 $H_2$ 的估计给出 $17H_2(48+J(x))/x\le17\cdot8\log(16/7)/128<0.95$。

再取 $c=30$，检验 $x=1/2,1,2$。此时 $32+J(x)$ 分别为 $35.5,33,32$，均在 $[28,36]$。对这三项用
$$
 H_2(w)\le\frac4{128}\log\frac{14}{w-22}
              +\frac8{256}\log\frac{16}7
$$
即可，右边依次小于 $0.0275,0.034,0.037$。这同时覆盖 $c=46$ 的其余情形，故 (15) 和 (2) 均成立。$\square$

### A114. 区间内不使用固定柱的盘与新盘的统一余量

这是我的推断，不是文献里的原话。详见[独立稿](research/general/分段费用的统一余量.md)。当所取区间含至少 $3(b+2)/4$ 次覆盖且该组非空时，插盘余量与实际费用之和至少超过线性项 $s/2$。

#### 1. 命题

设 $s=2^a$，$a$ 为非负整数，$B_4(k)=k(k+1)/2$，$\Phi_4$ 为四柱整塔最短步数，
$$
 W(n)=\frac{\Phi_4(n+1)-1}{2},\qquad
 R=B_4(a+2)-1,\qquad D=2sR-W(R).
$$
新盘在四根外柱上从整塔开始疏散，盘数 $r$，长度 $L$，相邻新盘动作的无序柱对不同，令 $\Delta=L-2sr+D$。按高覆盖稿在两根允许外柱中较早末用的一根末用时刻为止计完整覆盖数 $b$，记
$$
 p=b+2,\qquad x=p/s.
$$
第 $0$ 个时刻 $t_0$ 是新盘首步刚结束时，$t_i$ 为第 $i$ 次完成覆盖的动作刚结束时。每个完成动作归入后块，故共有 $b+1$ 个非尾块及一个尾段。

**命题。** 取 $0\le i<j\le b$，$v=j-i\ge 3p/4$。设 $G$ 是在 $[t_i,t_j]$ 中始终只用四根外柱的一组旧盘，每枚均小于全部新盘。记 $g=|G|\ge1$，$q_G$ 为这组盘在该区间的实际费用。则对任意块长组合，
$$
 \boxed{\Delta+q_G-sg\ \ge\ s/2.} \tag{1}
$$
这只计至 $t_j$，不要求末区间也符合下面的分段条件。$g=0$ 时只能统一保证非负。第 5 节给出投影条件下的取等实例。

#### 2. 每段的四柱费用与插入

记
$$
 J(g)=\left\lceil\frac{\Phi_4(g+2)-1}{4}\right\rceil\quad(g\ge1),
 \qquad J(0)=0 .
$$
在每个 $[t_h,t_{h+1}]$，$i\le h<j$，两端各只允许 $G$ 在两根空闲外柱上，且这两对外柱不同。因四柱在区间中已用齐，$G$ 的每枚盘都移动过。由[四柱区间下界第 1 节](research/next64/height.md)，每段至少付 $J(g)$，从而 $q_G\ge vJ(g)$。

对任意非负整数 $d$，在每个非尾块及尾段前各转移至多一次 $d$ 盘虚拟塔，四柱疏散下界 $W(r+d)\ge 2s(r+d)-D$ 给出
$$
 \Delta\ge 2sd-p\Phi_4(d). \tag{2}
$$
若 $J(g)$ 已经足够，(2) 可按 $x$ 精确优化。令 $m=\max(0,\lceil\log_2(2/x)\rceil)$，取 $d=B_4(m)$。因为每步整塔差分在第 $k$ 组为 $2^k$，这正是 (2) 的最大点之一。于是
$$
 \frac{\Delta+vJ(g)-sg}{s}
 \ge 2B_4(m)-x\bigl((m-1)2^m+1\bigr)+(v/s)J(g)-g. \tag{3}
$$
若再对 $g\ge0$ 取最小，$J$ 的前四个增量均为一，此后自 $B_4(k)-2$ 到 $B_4(k+1)-2$ 的增量为 $2^{k-2}$，$k\ge3$。因此 $v\ge s$ 时可取 $g=0$，否则可取 $g=B_4(\lceil\log_2(4s/v)\rceil)-2$。在 $v=3p/4$ 时，式 (3) 右端可为零，例如 $x=1,g=4$ 或 $x=1/2,g=8$。式 (1) 还要利用实际块长。

#### 3. 把两个整数盘数的估计加权

令 $\widehat\Phi_4$ 为 $\Phi_4$ 在相邻整数间的线性插值，$\mu=g/2+1/4$。对 $\lfloor\mu\rfloor,\lceil\mu\rceil$ 两个整数的 (2) 取权重使平均盘数为 $\mu$。于是
$$
 \Delta+q_G-sg\ge s/2+p\,c_g,\qquad
 c_g=\tfrac34 J(g)-\widehat\Phi_4(\mu). \tag{4}
$$
$1\le g\le13$ 直接按整塔差分求得

| $g$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $J(g)$ | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 12 | 16 | 20 | 24 | 28 | 32 |
| $4c_g$ | 0 | 0 | −1 | −2 | 0 | 0 | −2 | −4 | 0 | 4 | 8 | 8 | 4 |

对 $g\ge13$ 取 $B_4(k)\le g+2<B_4(k+1)$，则 $k\ge5$。由 $g\le B_4(k+1)-3$ 得
$$
 \mu+\tfrac12\le\tfrac12 B_4(k+1)-\tfrac34\le B_4(k-1),
$$
最后一步等价于 $k^2-5k+1\ge0$。故 $\widehat\Phi_4$ 从 $\mu$ 至 $\mu+1/2$ 的增量至多 $2^{k-3}$。同时 $J(g+1)-J(g)=2^{k-2}$，所以 $c_{g+1}-c_g\ge 2^{k-4}$。只剩 $g=3,4,7,8$。

#### 4. 四个例外

每个区间对应一个非尾块，长度不含下一次完成覆盖的动作。假设其中 $u$ 块短，其他 $v-u$ 块长，长短阈值见下表。短块按编号奇偶选较多的一类，至少有 $u/2$ 块互不相邻。每块可用[单块构造](research/next64/height-saving.md)节省至少
$$
 S_d(l)=\max_{0\le h\le d}
 \{2(\Phi_4(d)-\Phi_4(d-h))-(l+1)(2^h-1)\}
$$
步，其中 $l$ 是短块长度上限。选中的块在前后转移中互不重复。长块则直接加强 $G$ 的实际费用。以下 $\eta$ 表示每个长块超过 $J(g)$ 的保证值。

| $g$ | 取 $d$ | $l$ | $S_d(l)$ | $\eta$ | $\min(S_d(l)/2,\eta)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 2 | 1 | 1 | $1/2$ |
| 4 | 2 | 1 | 2 | 1 | 1 |
| 7 | 4 | 2 | 5 | 2 | 2 |
| 8 | 4 | 2 | 5 | 4 | $5/2$ |

对 $g=3,7,8$，在长度至少三的块的第二步观察。若 $f$ 枚在空闲活动柱，前一步已使用此柱，下一步也将用它。故此前倒放它们有 $W(f)$，此后两柱上的盘组分别正放有 $W(f)+W(g-f)$。按 $0\le f\le g$ 取最小，$2W(f)+W(g-f)$ 的最小值依次为 $4,12,16$，得表中 $\eta$。

对 $g=4$，长度至少二就需五步。否则四盘各恰走一步。对任何固定初柱及末柱，至多一枚能从前者一步直达后者，否则小盘先到并挡住大盘。由于初末各至多两柱，要容纳四枚盘，两端必须各两柱，且每个初末柱对都恰有一枚。这还迫使初末支撑不交，因起终柱相同不能一步直达。设初始两柱为停柱 $W_0$ 和空闲活动柱 $F_0$。第二个新盘动作已用到 $F_0$，所以起初在 $F_0$ 的两枚已分别到了两根不同的末柱上。此刻空闲两柱中仍有 $W_0$，它不属于末支撑，只剩一柱可用，矛盾。

在 (4) 的加权前，表中 $d$ 的那一项是
$$
 \Delta+q_G-sg\ge 2sd-p\Phi_4(d)+vJ(g)-sg
             +uS_d(l)/2+(v-u)\eta.
$$
另一项不作加强。四种情况下表中 $d$ 均恰好占 $3/4$ 的权重。因此 (4) 右端还可增加至少
$$
 \tfrac34 v\min(S_d(l)/2,\eta)
 \ge \tfrac9{16}p\min(S_d(l)/2,\eta).
$$
分别为 $9p/32,9p/16,9p/8,45p/32$，足以补上 $-pc_g$ 的 $p/4,p/2,p/2,p$。式 (1) 得证。

#### 5. 投影条件所能给出的常数

取 $s=32$。[新盘取等稿](research/next64/high-obstruction.md)中 $r=27$ 的第一条路径满足 $L=384,\ \Delta=0,\ b=62$。取 $i=0,j=48$，则 $v=48=3p/4$。只配一枚较小的旧盘，在每块首步时停在该块停柱，下一块首步前把它一步移到下一停柱。相邻停柱不同，新盘块内未用本块停柱，所以所有动作合法。于是 $q_G=48$，恰有 $\Delta+q_G-sg=16=s/2$。这说明只用本命题的区间投影条件，常数不能统一增大。未要求该组盘位可嵌入一条五柱最短反例路径。若 $G$ 为空，取同一新盘路径就有 $\Delta+q_G=0$。

### A115. 整塔到三根指定柱任意配置的费用上界

这是我的推断，不是文献里的原话。详见[独立稿](research/general/三目标分配的显式上界.md)。从固定柱分配到含它在内的三根柱时，五柱重排费用的相对超额至多 $2/t$。

#### 1. 记号与结论

记 $\Phi_p(z)$ 为 $p$ 柱整塔转移的 Frame–Stewart 构造步数。取定三根目标柱，每一枚盘的目标均在其中指定。从整塔开始，将各盘送至各自目标。允许有目标柱最终为空。记起柱属于三根目标柱时的最坏最少费用为 $U_p^+(z)$，起柱不属于目标柱时记为 $U_p^-(z)$。零盘费用取零。

四柱时
$$
 U_4^+(z)\le\frac43\Phi_4(z),\qquad
 U_4^-(z)\le\frac53\Phi_4(z).
 \tag{1}
$$
五柱时，两种费用均不超过 $2\Phi_5(z)$。并且对 $t\ge1$，$B_5(t)<z\le B_5(t+1)$ 时，
$$
 \boxed{\displaystyle
 U_5^+(z)\le\left(1+\frac2t\right)\Phi_5(z),\qquad
 U_5^-(z)\le\left(1+\frac8{3t}\right)\Phi_5(z).}
 \tag{2}
$$
其中 $B_p(t)=\binom{t+p-3}{p-2}$，故 $B_3(t)=t$。在新盘动作刚结束时，所选旧盘至多占固定柱及两根空闲外柱。若从固定柱出发重排，可直接用 (2) 的第一项。

#### 2. 标准分割

在 $B_p(t)<z\le B_p(t+1)$、$t\ge1$ 时，选
$$
 z=l+m,\qquad B_p(t-1)\le l\le B_p(t),\qquad
 B_{p-1}(t)\le m\le B_{p-1}(t+1).
$$
两区间的下端相加为 $B_p(t)$，上端相加为 $B_p(t+1)$，故分割存在。由差分表
$$
 \Phi_p(z)=2\Phi_p(l)+\Phi_{p-1}(m).
 \tag{3}
$$
在下端费用相等，因为各斜率的重数相加吻合，此后不论增哪一组，每枚都增 $2^t$。单盘时取 $l=0,m=1$。

#### 3. 四柱时调换暂存柱

先回顾三柱上**任意两种配置**之间的转移。若最大盘的两端位置相同，留下它即可。否则把其余盘从实际初态汇集到第三柱，移最大盘，再把其余盘从第三柱分配到最终位置。按盘数归纳，费用至多 $2\Phi_3(m-1)+1=\Phi_3(m)=2^m-1$。

对四柱按 (3) 分割。起柱属于目标柱时，先把最小 $l$ 盘整塔移到唯一未指定的柱上，再用另外三柱按要求分配较大的 $m$ 盘。最后递归分配暂存盘。因此
$$
 U_4^+(z)\le\Phi_4(l)+\Phi_3(m)+U_4^-(l).
 \tag{4}
$$
起柱不属于目标柱时，记起柱为 $A$，三根目标柱为 $B,C,D$。让 $C$ 为较大 $m$ 枚中至少一枚的目标，这总能通过重命名做到。按以下次序操作。

1. 把最小 $l$ 枚整塔从 $A$ 移到 $B$。
2. 用 $A,C,D$ 三柱分配其余 $m$ 枚。目标为 $C$ 的直接到位，目标为 $B,D$ 的都暂留在 $A$，使 $D$ 为空。
3. 把最小 $l$ 枚整塔从 $B$ 移到 $C$。较大的盘均不妨碍这一步。
4. 在 $A,B,D$ 三柱上，把 $A$ 上剩余的整塔按要求分到 $B,D$。盘数至多 $m-1$，费用至多 $\Phi_3(m-1)\le\Phi_3(m)/2$。
5. 从 $C$ 出发递归分配暂存盘。

因此
$$
 U_4^-(z)\le2\Phi_4(l)+\tfrac32\Phi_3(m)+U_4^+(l).
 \tag{5}
$$
设
$$
 e_+(z)=U_4^+(z)-\tfrac43\Phi_4(z),\qquad
 e_-(z)=U_4^-(z)-\tfrac53\Phi_4(z).
$$
由 (3) 至 (5) 得
$$
 e_+(z)\le e_-(l)-\tfrac13\Phi_3(m),\qquad
 e_-(z)\le e_+(l)-\tfrac16\Phi_3(m).
$$
由 $e_+(0)=e_-(0)=0$ 按盘数同时归纳，证明 (1)。

#### 4. 五柱的递归

在五柱上总能选一根异于起柱和三个目标的暂存柱。把最小 $l$ 枚移到该柱，用其余四柱分配较大的 $m$ 枚，再递归分配暂存盘，得
$$
 U_5^\pm(z)\le\Phi_5(l)+U_4^\pm(m)+U_5^-(l).
 \tag{6}
$$
用 $U_4^\pm\le2\Phi_4$，由 (3) 和归纳先得 $U_5^\pm(z)\le2\Phi_5(z)$。

取 $t\ge1$，在第 2 节规定的范围内使 $m$ 尽量小，即 $m=\max(B_4(t),z-B_5(t))$。有
$$
 R=\frac{\Phi_4(m)}{\Phi_5(z)}\le\frac2t.
 \tag{7}
$$
可在 $[B_5(t),B_5(t+1)]$ 两端核对，因分子分段线性且凸，分母线性。两端分别使用
$$
 \Phi_4(B_4(u))=(u-1)2^u+1,\qquad
 \Phi_5(B_5(u))=(u^2-u+2)2^{u-1}-1
$$
在 $u=t,t+1$ 的值，得到 $\Phi_4(B_4(u))\le(2/u)\Phi_5(B_5(u))$，因为 $u+2\le2^{u+1}$。

对 (2) 按 $t$ 归纳。$t=1,2$ 由粗界成立。$t\ge3$ 时，$l$ 在指数 $t-1$ 对应区间内，因为 $z>B_5(t)$ 且 $m$ 取最小。设
$$
 D_\pm(z)=\frac{U_5^\pm(z)}{\Phi_5(z)}-1 .
$$
由 (1)、(3)、(6) 和归纳假设，注意 $2\Phi_5(l)/\Phi_5(z)=1-R$，
$$
 \begin{aligned}
 D_-(z)
 &\le \tfrac23 R+\frac4{3(t-1)}(1-R)\\
 &\le \frac4{3t}+\frac{4(t-2)}{3t(t-1)}
 \le\frac8{3t}.
 \end{aligned}
$$
$R$ 的系数非负，故可代入 (7)。同理由 (1) 得
$$
 D_+(z)\le \tfrac13 R+\frac4{3(t-1)}(1-R).
$$
当 $3\le t\le5$ 时取 $R=0$ 即得 $D_+\le4/(3(t-1))\le2/t$。当 $t>5$ 时取 $R=2/t$，得
$$
 D_+(z)\le\frac2{3t}+\frac{4(t-2)}{3t(t-1)}\le\frac2t .
$$
这就完成 (2) 的证明。$\square$

### A116. 五柱最优性归约至一个显式有限区间

这是我的推断，不是文献里的原话。详见[独立稿](research/general/五柱猜想的显式有限归约.md)。归纳步只需从指数 256 起。这给出 3,101,560 的充分检验上限，已完成的整塔候选证明仍到 120 盘。

#### 1. 两个结论

令 $\Phi_p(N)$ 为 Frame–Stewart 整塔构造费用，$W_p(n)=(\Phi_p(n+1)-1)/2$，$V_p(n)$ 为实际最短疏散费用。记 $B_5(t)=\binom{t+2}3,\ B_4(t)=\binom{t+1}2$。令
$$
 K_a=B_5(a+2)-1,\quad s=2^a,\quad C_a=sK_a-W_5(K_a).
$$
$W_5(n)$ 是所有直线 $2^a n-C_a$（整数 $a\ge0$）的上包络，相邻两条交于 $n=K_a$。

**归纳步。** 对每个整数 $a\ge256$，若 $0\le j\le a$ 时对所有 $n\ge0$ 均有 $V_5(n)\ge 2^j n-C_j$，则对所有 $n\ge0$ 也有
$$
 V_5(n)\ge 2^{a+1}n-C_{a+1}.
 \tag{1}
$$

**有限归约。** 因此若五柱整塔在 $1\le N\le B_5(264)=3\,101\,560$ 的最少步数都等于 $\Phi_5(N)$，则任意盘数都成立。该上限只是充分条件。本文并没有完成这一有限区间的证明，尤其不能直接用归纳步从 120 盘推至 121 盘。

#### 2. 两次观察的选择

反设 (1) 有反例，取盘数最少者的一条最短路径。全部沿用[低覆盖稿](research/general/低覆盖的显式排除.md)的切分和记号。$H$ 是第一根允许柱终态底盘永久落位的一步，固定柱记为 $X$。其后 $r$ 枚未启动盘为新盘，费用为 $L$。从此前已启动且不是该底盘的 $k$ 枚中任取 $m=\min(k,K_a)$ 枚旧盘，费用 $Q$ 只计算所选旧盘在 $H$ 以后的移动。令
$$
 \Delta=L-2sr+s(a^2+3a+2).
$$
记完整覆盖数为 $b$，切点为 $t_i$，第 $i$ 次覆盖刚完成以后的旧盘余费为 $F_i$，切点处在 $X$ 以外的所选盘数为 $d_i$，$t_{b+1}$ 是终点。置 $p=b+2,\ x=p/s,\ \ell=\lfloor p/17\rfloor$。由低覆盖稿第 1 节与[最低塔高稿第 2 节](research/general/五柱高覆盖的渐近排除.md)，
$$
 \begin{aligned}
 &Q+\Delta<sm-C_a,\quad p>s/63,\quad F_\ell<46s,\quad \ell\ge p/18,\\
 &F_i+\Delta<sd_i,\qquad F_i-F_{i+1}\ge\Gamma(5,d_i)\ge d_i\ge1
 \qquad(1\le i\le b).
 \end{aligned} \tag{2}
$$
这里最后一段的两根允许外柱从 $t_b$ 起都用过，禁柱在终点清空，所以留在外柱的盘全动。$\Delta\ge0$ 来自四柱定理。

按 $x$ 的范围使用更细的 $F_\ell<cs$。下表的 $x_0$ 是该行 $x$ 的下界。$M$ 将作为两个观察点处外盘数的上限。

| $x$ | $x_0$ | $c$ | $M$ | $\Phi_5(M/2+1)-1$ | $18c/x_0$ |
|---|---:|---:|---:|---:|---:|
| $x\ge1/2$ | $1/2$ | 30 | 114 | 1150 | 1080 |
| $1/4\le x<1/2$ | $1/4$ | 34 | 160 | 2622 | 2448 |
| $1/8\le x<1/4$ | $1/8$ | 40 | 216 | 6014 | 5760 |
| $1/64<x<1/8$ | $1/64$ | 46 | 452 | 54270 | 52992 |

首末两行用低覆盖稿式 (2)。中间两行按该稿第 6 节式 (14) 的同一积分 $H_2$ 计算。在该稿式 (15) 中把系数 $0.95$ 放宽到 $0.96$，仍有 $216\log a+1<0.04s/(64\cdot17)$。当 $c=34,x=1/4$ 时，该式的积分起点是 $34+2+7.75=43.75$。当 $c=40,x=1/8$ 时，积分起点是 $40+2+13.875=55.875$。两项分别满足
$$
 \begin{aligned}
 17H_2(43.75)&\le17\left(\frac5{14.75\cdot256}
      +\frac{8\log(9/4)}{512}\right)<0.24,\\
 17H_2(55.875)&\le17H_2(55)\le17\frac{8\log(20/9)}{1024}<0.12.
 \end{aligned}
$$
第一行把积分截在 $45=B_4(9)$，第二行用 $55=B_4(10)$。另一端分别用 $c=30$ 和已经证明的 $c=34$，因为 $H_2$ 非增。段内如原稿用凸性。因此四行均成立。

在 $\ell,\ldots,b$ 之中任意连续 $\ell$ 个下标内，至少有一处 $d_i\le M$。因为在每段左端的外盘只分居两柱，至下一观察各自完成一次疏散。由归纳假设，所用盘数不超过 $K_a$ 时 $V_5=W_5$，且 $W_5$ 差分非减。故若这些 $d_i$ 全部大于 $M$，每段至少付 $2W_5(M/2)=\Phi_5(M/2+1)-1$，由表及 $\ell\ge sx_0/18$ 得 $F_\ell>cs$，矛盾。

先在 $[\ell,2\ell-1]$ 取到这样的 $i$。再按以下两种情形取 $j$，同样要求 $d_j\le M$。写 $v=j-i$，在整个区间 $[t_i,t_j]$ 仍然只用四柱的旧盘组中，稍后指定一组 $G$，记盘数 $g$，本区间的实际费用为 $q_G$。我们使任意这样的组均满足
$$
 \Delta+q_G-sg+F_j\ge s/2.
 \tag{3}
$$

* 若 $x\le3/2$，取 $j\in[b-2\ell+1,b-\ell]$。则 $v\ge p-4\ell\ge3p/4$。若 $g\ge1$，由[分段费用的统一余量](research/general/分段费用的统一余量.md)即得 (3)。这里相邻新盘动作的柱对不同，否则可删去中间同一盘的往返。若 $g=0$，插一枚虚拟盘给出 $\Delta\ge2s-p\ge s/2$。
* 若 $x>3/2$，取 $j\in[i+s,i+s+\ell-1]$。整个窗口在 $b$ 以内，因为 $p-s-3\ell\ge14p/17-s>0$。有 $v\ge s$，故 $q_G\ge vg\ge sg$。由 (2)，$F_j\ge b+1-j\ge14p/17-s$。于是 $\Delta+F_j\ge(2s-p)_++14p/17-s\ge11s/17$。

当 $x\le1/4$ 时还需更大的余量。令
$$
 D(x)=\max_{d\ge0,\ d\in\mathbb Z}(2d-x\Phi_4(d)),\qquad
 J(0)=0,\quad J(g)=(\Phi_4(g+2)-1)/4\quad(g>0).
$$
按统一余量稿第 2 节，此时 (3) 的左侧除以 $s$ 至少为
$$
 D(x)+\min_{g\in\mathbb Z_{\ge0}}\{3xJ(g)/4-g\}.
$$
在相邻的 $2^{1-u}$ 之间，第一项线性，第二项为一族仿射函数的下包络，故只需检查端点。当 $x=2^{1-u}$ 且 $u\ge3$，取 $d=B_4(u)$。又由 $J$ 的差分，第二项在 $g=B_4(u+2)-2$ 最小。因此上式至少为
$$
 (u^2-u+2-2^{1-u})-\tfrac12 u^2-u+\tfrac12
 =\tfrac12u^2-2u+\tfrac52-2^{1-u}.
$$
具体地第一项为 $u^2-u+2-2^{1-u}$，第二项为 $-u^2/2-u+1/2$。它们的和在 $u\ge3$ 严格递增。于是
$$
 \frac{\Delta+q_G-sg+F_j}{s}\ge
 \begin{cases}
 19/8,&x\le1/8,\\
 3/4,&1/8<x\le1/4,\\
 1/2,&x>1/4 .
 \end{cases}\tag{4}
$$

#### 3. 在区间最低塔高处分组

在 $[t_i,t_j]$ 中取所选盘在 $X$ 上枚数最少的一刻。该刻的盘在整个区间形成静止底段。以底段最小盘为界，若为空则以 $H$ 固定的底盘为界。其余盘中比界盘大的取为 $G$，其余较小的记为 $Z$，盘数 $z$。$G$ 全程不能进入 $X$，满足 (3)。$Z$ 在区间最低处全部在外。

设 $E(0)=0$，$E(w)=(\Phi_5(w)+1)/2$（$w>0$）。对 $w\le K_a$，归纳假设给 $V_5(w-1)=W_5(w-1)$，故一座 $w$ 盘塔全部启动至少花 $E(w)$。置
$$
 T=E(z+g-d_i)+E(z+g-d_j).
$$
从两端看 $X$ 上底段以外的盘，它们都要在最低处以前分别离开该柱，左右按时间不重叠，故 $T\le F_i<cs$。又因 $d_i,d_j\le M$，
$$
 \Phi_5((z-M)_+)\le T.
 \tag{5}
$$

记 $U(z)$ 为五柱从 $X$ 整塔到指定三柱的统一分配上界，三柱中含 $X$。从 $X$ 整塔开始，把顶端 $Z$ 按 $t_i$ 的位置分配，只有两根空闲外柱，且至多 $M$ 枚离开 $X$。然后沿静止组和 $Z$ 倒放到 $H$，就是一次 $m-g$ 枚的疏散。故它们在 $t_i$ 前的费用至少为 $s(m-g)-C_a-U(z)$。加上 $T,q_G,F_j$，同[最低塔高稿式 (5)](research/general/五柱高覆盖的渐近排除.md)。记 (4) 对应的下界为 $\eta$。由 (2)、(4) 得
$$
 \eta s\le\Delta+q_G-sg+F_j<U(z)-T.
 \tag{6}
$$

若 $z\le B_5(232)$，则由[三目标分配稿](research/general/三目标分配的显式上界.md)的粗界，$U(z)\le2\Phi_5(B_5(232))<2^{249}<s/2$，已经矛盾。其余令 $B_5(t)<z\le B_5(t+1)$，则 $t\ge232$。因起柱 $X$ 是三个指定终柱之一，该稿式 (2) 给出 $U(z)\le(1+2/t)\Phi_5(z)$。由 (5) 和差分表，
$$
 \Phi_5(z)\le T+M\cdot2^t,\qquad
 (26796-M)2^t\le\Phi_5(z)-M\cdot2^t\le T<cs.
$$
第二项用了 $232\cdot231/2=26796$ 及 $\Phi_5(B_5(t))=(t^2-t+2)2^{t-1}-1$。于是
$$
 \frac{U(z)-T}{s}
 <\frac{2c}{232}+\left(1+\frac2{232}\right)\frac{Mc}{26796-M}.
$$
按前表四行顺序，右侧分别小于 $0.388,0.500,0.673,1.193$，均不超过相应的 $\eta$。这与 (4)、(6) 矛盾，归纳步得证。

#### 4. 如何得到有限上限

取 $A=256,\ N_*=B_5(A+8)$。假设整塔等式已至 $N_*$。由整塔与疏散恒等式可得 $n<N_*$ 时 $V_5(n)=W_5(n)$。在 $n\ge N_*$ 时，改用 $V_5(n)\ge\Gamma(5,n)\ge\Phi_5(n)/27$。在 $n=N_*$ 有
$$
 \frac{\Phi_5(N_*)}{27}>2^A\big(4(A+8)^2+2\big)
 > 2^A(N_*-K_A)+W_5(K_A).
$$
前者由 $\Phi_5(B_5(t))$ 的公式直接代入。后者用 $N_*-K_A\le3(A+8)^2+1$ 和 $W_5(K_A)=2^A(A^2+3A+4)-1$。往后 $\Phi_5(n)/27$ 的每步增量至少 $2^{A+8}/27>2^A$。这就保证斜率 $2^A$ 的直线在所有 $n$ 上成立。更低各线在 $n\ge N_*$ 上均不超过该线。

至此归纳步的起始条件完整。对 $a=A,A+1,\ldots$ 依次使用 (1)，全部支撑直线都成立，故 $V_5(n)\ge W_5(n)$。反向有构造上界，于是 $d_5(N)=\Phi_5(N)$ 对全部盘数成立。$\square$

#### 5. 常数核对

在仓库根目录运行 **python -B research/general/check_cutoff.py**。[有理数核对脚本](research/general/check_cutoff.py)用差分和构造递推两种算法重算四组费用，检查积分、分段下界、费用余量和最终上限。对数用双曲反正切的幂级数并以几何级数放大余项。第 3 节的四个误差上界按表中顺序为 $1725/4447,6647/13318,298/443,15709/13172$。最接近临界的是第二项，仍比 $1/2$ 小 $6/6659$。这个脚本只核对归约常数，没有验证归约的有限前提。

### A117. 固定柱数的精确盘数三分法

这是我的推断，不是文献里的原话。详见[独立稿](research/general/固定柱数的精确盘数三分法.md)。

#### 1. 三分法

设 $d_p(N)$ 为 $p$ 柱 $N$ 盘整塔转移的真实最短步数，$\Phi_p(N)$ 为 Frame–Stewart 构造步数。若 $d_p(N)=\Phi_p(N)$，称盘数 $N\ge1$ **精确**。设
$$
 B_p(t)=\binom{t+p-3}{p-2},\qquad U_p(a)=B_p(a+2)\quad(a\ge0).
$$
固定 $p\ge5$，必有且仅有以下三种情形之一。

1. 所有盘数精确。
2. 只有有限多个盘数精确。这等价于至少有一个交点 $U_p(a)$ 不精确。
3. 有不精确的盘数，但所有交点精确。这时存在固定非负整数 $L,R$，使对所有充分大的整数 $N$，其精确的充要条件为
   $$
   N=U_p(a)+t,\qquad -L\le t\le R,\quad a,t\text{ 为整数},\ a\ge0 .
   $$
   特别地，记 $A_p(X)$ 为不超过 $X$ 的精确盘数个数，则
   $$
   A_p(X)=(L+R+1)((p-2)!\,X)^{1/(p-2)}+O_p(1).
   $$

因此只要精确盘数有正的上自然密度，就对所有盘数精确。本稿没有判定哪个柱数会出现第 2 或第 3 种情形。第 4 节还证明，若某个 $p$ 有无穷多个精确盘数，则更低柱数具有一族共同的斜率下界。

#### 2. 分割不等式

由 [Grosu 定义 1 后的式 (2)](https://arxiv.org/pdf/1508.04272#page=3)，在 $B_p(t)<N\le B_p(t+1)$ 时，
$\Phi_p(N)-\Phi_p(N-1)=2^t$。置 $S=2^{a+1}$，则 $U_p(a)$ 是整塔费用 $\Phi_p$ 的斜率 $S,2S$ 的交点。以 $U_p(-1)=1$ 补充记号。在 $p\ge4$、$a\ge0$ 时，
$$
 \begin{aligned}
 U_p(a+1)&=U_p(a)+U_{p-1}(a+1),\\
 \Phi_p(U_p(a+1))&=2\Phi_p(U_p(a))+\Phi_{p-1}(U_{p-1}(a+1)).
 \end{aligned} \tag{1}
$$
第一式用二项式递推。为得第二式，令 $m_p(t)=\binom{t+p-3}{p-3}$ 是斜率 $2^t$ 的重数。由 $m_p(t)=m_p(t-1)+m_{p-1}(t)$，约定 $m_p(-1)=0$，乘 $2^t$ 从 $0$ 累加至 $a+2$ 即得。第一式在 $a=-1$ 也成立。

对整数 $t\ge1-U_p(a)$，记
$$
 P_{p,a}(t)=\frac{d_p(U_p(a)+t)-\Phi_p(U_p(a))}{2^{a+1}}-t.
$$
这与[稳定最大误差稿](research/general/固定柱数的稳定最大误差.md)中疏散盘数的 $P_{p,a}$ 数值相同。$P_{p,a}(0)\le0$。对每个固定 $t$，由于交点两边的斜率段长度都趋于无穷，对充分大的 $a$，
$$
 P_{p,a}(t)\le t_+=\max(0,t),
 \qquad\text{取等当且仅当 } U_p(a)+t\text{ 精确}.
 \tag{2}
$$

整塔分割构造给出
$d_p(l+r)\le2d_p(l)+d_{p-1}(r)$，其中 $l,r\ge1$。取
$l=U_p(a)+u,\ r=U_{p-1}(a+1)+v$，由 (1) 有
$$
 P_{p,a+1}(u+v)\le P_{p,a}(u)+P_{p-1,a+1}(v).
 \tag{3}
$$
特别地，在 $v=0$ 时，$P_{p,a+1}(u)\le P_{p,a}(u)$。这里只用到构造的上界，没有对最短路径的分割方式作假设。

#### 3. 一个差额怎样传到其余盘数

设 $U_p(A-1)\le N_0\le U_p(A)$，其中 $A\ge0$，且
$$
 \delta=\frac{\Phi_p(N_0)-d_p(N_0)}{2^{A+1}}>0.
$$
则对每个 $a\ge A$，以下整段整数上都有
$$
 \begin{gathered}
 U_p(a-1)+N_0-U_p(A-1)\le N\le U_p(a)+N_0-U_p(A),\\
 \Phi_p(N)-d_p(N)\ge 2^{a+1}\delta .
 \end{gathered} \tag{4}
$$
确实，在 $[U_p(a-1),U_p(a)]$ 上，$P_{p,a}(N-U_p(a))$ 正是负的归一化差额。起初 $a=A$ 时区间为单点。每升一级，在 (3) 中令右子项盘数取遍 $[U_{p-1}(a),U_{p-1}(a+1)]$，其 $P$ 值至多为零。两个整数区间相加仍为整数区间，端点按 (1) 相加，便得第 $a+1$ 级结论。

现假设有一个不精确的盘数。由 (4)，取固定整数 $T>\max(N_0-U_p(A-1),U_p(A)-N_0)$，所有充分大的精确盘数都落在某个交点的 $[-T,T]$ 偏移内。对这些偏移，(2) 同时成立，且由 (3) 的单调性，每个偏移一旦不精确，此后一直不精确。有限个偏移的精确与否因而最终固定。

若 $-T\le u\le0$ 在稳定后不精确，则任意 $-T\le t\le u$ 都不精确。因为对充分大的 $a$，在 (3) 取 $v=t-u\le0$，
$$
 P_{p,a+1}(t)\le P_{p,a}(u)+(t-u)_+<0.
$$
若 $0\le u\le T$ 不精确，则对 $u\le t\le T$ 同理有
$P_{p,a+1}(t)<u+(t-u)=t$。所以剩下的精确偏移要么为空，要么构成包含零的整数区间。任何一级交点不精确，都由 (3) 在 $u=v=0$ 时传至所有更高交点，故恰对应最终区间为空。反之，若交点全部精确，则有无穷多个精确盘数。由 $U_p(a)=a^{p-2}/(p-2)!+O_p(a^{p-3})$ 及相邻交点间距趋于无穷，得第 1 节计数公式。

上述证明还给出，当有反例时，存在 $c_p>0$，使所有充分大的不精确盘数都满足
$$
 1-\frac{d_p(N)}{\Phi_p(N)}\ \ge\ c_p N^{-(p-3)/(p-2)}.
 \tag{5}
$$
在 (4) 的整段上，归一化差额至少为 $\delta$。若还有未覆盖的不精确偏移，则它们只有有限种，稳定后取一次 $t_+-P_{p,a}(t)>0$ 的最小值，此下界由单调性保持。对 $U_p(a-1)\le N\le U_p(a)$，最邻近的交点级别是 $a-1$ 或 $a$，因而绝对差额至少为 $2^a$ 乘一个正常数。再用 $N\asymp_p a^{p-2}$ 及
$\Phi_p(N)\le\sum_{i=0}^{a+1}2^i m_p(i)=O_p(2^a a^{p-3})$ 即得。

#### 4. 高柱数的交点精确迫使低柱数有共同支撑线

若 $p\ge5$ 有无穷多个精确盘数，则存在**同一个** $\theta\in[0,1]$，使全部 $4\le j<p$、$a\ge0$、$N\ge1$ 同时满足
$$
 d_j(N)\ge\Phi_j(U_j(a))+2^{a+1}(1+\theta)(N-U_j(a)).
 \tag{6}
$$
特别地，若较低柱数有一个交点不精确，则 $p$ 柱只有有限多个精确盘数。

为证 (6)，先注意对任一固定 $4\le j<p$、$a$ 和合法 $t$，所有 $b\ge\max(1,a)$ 都有
$$
 P_{p-1,b}(t)\le P_{j,a}(t).
 \tag{7}
$$
先由 (3) 在相同柱数上把级别升至 $b$。再逐次增加柱数，每次在 (3) 取左子项偏移为零、右子项偏移为 $t$，保持级别为 $b$。所需盘数合法，因为 $U_{j'}(b)$ 随柱数 $j'$ 非减。

对任取的有限列 $(j_i,a_i,t_i)$，其中 $4\le j_i<p$，$t_i$ 合法，允许重复，若 $\sum_i t_i=0$，则
$$
 \sum_i P_{j_i,a_i}(t_i)\ge0 . \tag{8}
$$
否则，取整数 $b\ge\max_i(a_i+|t_i|+1)$ 足够大，从第 $b$ 级的 $p$ 柱交点开始，在第 $i$ 次升到 $b+i$ 级时，在 (3) 的右子项选偏移 $t_i$。每次左子项偏移为此前的部分和，均合法，因为部分和只有有限多个且起始级别可任意高。由 (7)，所有右子项的 $P$ 之和为负，起初的 $P$ 至多为零。最终偏移回到零，得到不精确的 $p$ 柱交点，与三分法矛盾。

当 $t=0$ 时，(8) 已得 $P_{j,a}(0)\ge0$。任取一负一正两个合法偏移 $u<0<v$，允许来自不同柱数和级别，记相应的值为 $P_-,P_+$。在 (8) 取 $v$ 个 $u$ 和 $-u$ 个 $v$，得
$$
 vP_- -uP_+\ge0,\qquad \frac{P_-}{u}\le\frac{P_+}{v}.
$$
取所有负偏移比值的上确界与所有正偏移比值的下确界。前者不大于后者。由 (2) 在 $t=-1,1$ 时的上界，前者非负、后者至多为一。因此可在两者之间取同一个 $\theta\in[0,1]$，使 $\theta t\le P_{j,a}(t)$ 对所有合法偏移成立。这正是 (6)。

#### 5. 单个反例传至更高柱数时的定量下界

设第 3 节的反例来自 $j\ge5$ 柱，记
$$
 \delta=\frac{\Phi_j(N_0)-d_j(N_0)}{2^{A+1}}>0,\qquad
 \alpha=N_0-U_j(A-1),\qquad \beta=U_j(A)-N_0 .
$$
固定 $p\ge j$。对 $a\ge A$，置
$$
 m_{j,a}=1,\qquad m_{p,a}=\binom{a-A+p-j-1}{p-j}\quad(p>j).
$$
则在下列整个区间上都有
$$
 \begin{aligned}
 &U_p(a-1)+\alpha m_{p,a}\le N\le U_p(a)-\beta m_{p,a},\\
 &\Phi_p(N)-d_p(N)\ge2^{a+1}\delta\,m_{p,a}.
 \end{aligned} \tag{9}
$$

对 $p=j$，这就是 (4)。若 $p>j$ 且 $a=A$，则 $m_{p,A}=0$，结论由 $d_p\le\Phi_p$ 成立。其余情况按 $(p-j)+(a-A)$ 归纳。将 $(p,a-1)$ 和 $(p-1,a)$ 的两个区间相加，利用 (1) 及
$m_{p,a}=m_{p,a-1}+m_{p-1,a}$，得到 (9) 的区间。两个子区间非空，故所得也非空。在对应的斜率段上，$P$ 值均为负的归一化差额，由 (3) 得 (9) 的差额下界。

特别地，较低柱数有反例则每个较高柱数都有反例。取 (9) 区间的左端，得
$$
 \limsup_{N\to\infty}N^{(j-3)/(p-2)}
 \left(1-\frac{d_p(N)}{\Phi_p(N)}\right)
 \ge\frac{(p-3)!\,\delta}{(p-j)!\,((p-2)!)^{(j-3)/(p-2)}} .
 \tag{10}
$$
此处 $m_{p,a}\sim a^{p-j}/(p-j)!$、$N\sim a^{p-2}/(p-2)!$，且
$$
 \Phi_p(U_p(a-1))=\sum_{i=0}^{a}2^i m_p(i)
 \sim \frac{2^{a+1}a^{p-3}}{(p-3)!}.
$$
最后一步可按 $a-i$ 求和，固定 $a-i$ 时 $m_p(i)/a^{p-3}\to1/(p-3)!$，全体尾项由常数乘等比级数控制。由 $p-j<p-3$，从该交点增加 $\alpha m_{p,a}$ 盘不改变主项，代入即得 (10)。

所以对任意一个固定的 $p\ge5$，只要能证明相对误差是 $o(N^{-2/(p-2)})$，就能推出五柱对所有盘数精确。反向蕴含见[稳定最大误差稿](research/general/固定柱数的稳定最大误差.md)，该方向另用了本项目的最终递推候选证明。$\square$

### A118. 固定柱数的稳定最大误差

这是我的推断，不是文献里的原话。详见[独立稿](research/general/固定柱数的稳定最大误差.md)。

#### 1. 结论

设 $d_p(N)$ 是 $p$ 柱整塔转移的最少步数，$\Phi_p(N)$ 是 Frame–Stewart 构造步数。置
$$
 V_p(n)=\frac{d_p(n+1)-1}2,\qquad
 W_p(n)=\frac{\Phi_p(n+1)-1}2,\qquad
 B_p(t)=\binom{t+p-3}{p-2}.
$$
对整数 $a\ge0$ 记 $s=2^a$，
$$
 \begin{aligned}
 K_p(a)&=B_p(a+2)-1,\qquad C_{p,a}=sK_p(a)-W_p(K_p(a)),\\
 \gamma_{p,a}&=\max_{n\ge0}\frac{s n-C_{p,a}-V_p(n)}s .
 \end{aligned}
$$
这里及下文的盘数、偏移量均取整数。$K_p(a)$ 是 $W_p$ 的斜率 $s$、$2s$ 两段的交点。$\gamma_{p,a}$ 衡量斜率 $s$ 的直线最多高出真实费用多少个 $s$。对每个固定的 $p\ge5$，有
$$
 \boxed{\ \gamma_{p,a+1}=\gamma_{p,a}+\gamma_{p-1,a+1}
   \quad\text{对一切充分大的 } a.\ } \tag{1}
$$

若存在反例，设 $j$ 是使某个 $d_j(N)<\Phi_j(N)$ 的**最小柱数**。由三、四柱已知结果，$j\ge5$。以下固定任意 $p\ge j$，记 $h=p-j$。

* 有一个正的二进有理数 $\gamma$，使 $\gamma_{j,a}$ 最终等于 $\gamma$。$\gamma_{p,a}$ 最终是 $a$ 的 $h$ 次多项式，首项为 $\gamma a^h/h!$。
* 存在常数 $M_p$，使一切充分大的 $a$ 满足
  $$
  W_p(n)-V_p(n)=s\gamma_{p,a}
  \qquad(K_p(a-1)+M_p a^h\le n\le K_p(a)-M_p a^h).
  \tag{2}
  $$
* 令
  $$
   E_p(N)=N^{(j-3)/(p-2)}\left(1-\frac{d_p(N)}{\Phi_p(N)}\right),\qquad
   H_{p,j}=\frac{(p-3)!}{(p-j)!\,((p-2)!)^{(j-3)/(p-2)}} .
  $$
  则
  $$
   \boxed{\displaystyle
   \limsup_{N\to\infty} E_p(N)=H_{p,j}\gamma,\qquad
   \liminf_{N\to\infty} E_p(N)=\tfrac12 H_{p,j}\mu_p .}
   \tag{3}
  $$
  常数 $0\le\mu_p\le\gamma$ 由第 3 节的 $j$ 柱交点函数决定，$p>j$ 时所有 $\mu_p$ 相同。

若对所考察的 $p$ 及更低柱数均无反例，则 $\gamma_{p,a}$ 和相对误差均恒为零。本文没有判定反例是否存在。只用整塔分割构造即可得到的单向结论见[精确盘数三分法](research/general/固定柱数的精确盘数三分法.md)。特别地，在前述候选证明成立的条件下，固定 $p\ge5$ 的相对误差满足 $o(N^{-2/(p-2)})$ 当且仅当五柱对全部盘数精确。五柱若精确，即使更高柱数有反例，(3) 中的指数也至少是 $3/(p-2)$。

#### 2. 连续斜率的最大偏差

对 $0\le\theta\le1$，令
$$
 \begin{aligned}
 P_{p,a}(t)&=\frac{V_p(K_p(a)+t)-W_p(K_p(a))-s t}{s},\\
 G_{p,a}(\theta)&=\max_{t\ge-K_p(a)}\{\theta t-P_{p,a}(t)\}.
 \end{aligned}
 \tag{4}
$$
所以 $G_{p,a}(0)=\gamma_{p,a}$，$G_{p,a}(1)=2\gamma_{p,a+1}$。由 $V_p(n)/n\to\infty$，每一最大值均达到。取 $t=0$ 知 $G_{p,a}(\theta)\ge0$。若 $V_p=W_p$，则 $G_{p,a}\equiv0$，因为经过交点、斜率为 $(1+\theta)s$ 的直线在 $W_p$ 下方。

对 $p\ge5$，构造递推与二项式恒等式给
$$
 \begin{aligned}
 K_p(a+1)&=K_p(a)+1+K_{p-1}(a+1),\\
 W_p(K_p(a+1))&=1+2W_p(K_p(a))+W_{p-1}(K_{p-1}(a+1)).
 \end{aligned}
$$
第二式也可将[渐近最优性稿式 (3)](research/general/固定柱数的渐近最优性.md)的 $C_{p,a+1}=2C_{p,a}+C_{p-1,a+1}+2s-1$ 代入第一式验证。任取 $u\ge-K_p(a)$、$v\ge-K_{p-1}(a+1)$，以
$l=K_p(a)+u$、$r=K_{p-1}(a+1)+v$
作分割。疏散构造 $V_p(l+1+r)\le1+2V_p(l)+V_{p-1}(r)$ 给出
$$
 P_{p,a+1}(u+v)\le P_{p,a}(u)+P_{p-1,a+1}(v).
 \tag{5}
$$
对两项分别取达到 $G$ 的偏移，得
$$
 G_{p,a+1}(\theta)\ge G_{p,a}(\theta)+G_{p-1,a+1}(\theta).
 \tag{6}
$$
这个方向对全部 $a$ 成立。

反过来，达到 $G_{p,a}(\theta)$ 的 $n=K_p(a)+t$ 满足
$$
 n\ge K_p(a)-\frac{W_p(K_p(a))}{(1+\theta)s}
 \ge C_{p,a}/s\longrightarrow\infty .
$$
末步用 $K_p(a)\sim a^{p-2}/(p-2)!$、$W_p(K_p(a))/s=O_p(a^{p-3})$。因此对充分大的 $a$，达到 $G_{p,a+1}(\theta)$ 的盘数都在真实递推的适用范围内，且起点可与 $\theta$ 无关。取实现递推等式的分割，(5) 即为等式，将两项分别用其对应的 $G$ 估计，得到
$$
 G_{p,a+1}(\theta)=G_{p,a}(\theta)+G_{p-1,a+1}(\theta)
 \quad(0\le\theta\le1).
 \tag{7}
$$
在 $\theta=0$ 就是 (1)。

取 $p=j$，较低柱数的 $G$ 恒为零，故 $G_{j,a}$ 从某一级起恒为同一个函数 $G$。设 $\gamma=G(0)$。若 $V_j(n)<W_j(n)$，取斜率级别 $a$ 使 $W_j(n)=2^a n-C_{j,a}$，则相应的 $\gamma_{j,a}>0$，再用 (6) 得 $\gamma>0$。它是某个固定级别的整数除以二的幂。

#### 3. 最小反例柱数的交点函数

本节说明存在整数 $M\ge1$ 和定义在整数上的函数 $P$，具有下列性质。

1. $j$ 柱满足 (2)，其中 $M_j=M$。
2. 对每个固定整数 $t$，$P_{j,a}(t)$ 最终恒为 $P(t)$，且 $0\le P(t+1)-P(t)\le1$。
3. 对 $t\le-M$ 有 $P(t)=-\gamma$，对 $t\ge M$ 有 $P(t)=t-2\gamma$。对任意固定整数 $T\ge M$，
   $$
    G(\theta)=\max_{|t|\le T}\{\theta t-P(t)\}\qquad(0\le\theta\le1).
    \tag{8}
   $$

证明第 1 点。选取整数 $A\ge1$ 使 $a\ge A$ 时 $G_{j,a}=G$，并取达到 $\gamma_{j,A}$ 的盘数 $l$。在 (5) 中，若左子项达到 $\gamma_{j,a}$，右子项的盘数取遍
$$
 [K_{j-1}(a),K_{j-1}(a+1)],
$$
则所得父项均达到 $\gamma_{j,a+1}$，因为 (7) 在 $\theta=0$ 时成立，且 $V_{j-1}=W_{j-1}$。用交点递推并对整数区间逐项求和，知第 $a$ 级达到点包含
$$
 [K_j(a-1)+l-K_j(A-1),\ K_j(a)+l-K_j(A)]\qquad(a\ge A).
$$
取 $M> \max(|l-K_j(A-1)|,|l-K_j(A)|)$，便得第 1 点。

证明第 2 点。写 $P_a=P_{j,a}$。由 (4) 在 $\theta=0,1$ 的值，对一切充分大的 $a$ 和全部合法 $u$ 有
$$
 P_a(u)\ge\max(-\gamma,u-2\gamma).
 \tag{9}
$$
对固定 $t$，充分大的 $a$ 还满足 $P_a(t)\le t_+$，其中 $x_+=\max(x,0)$。这是因为 $V_j\le W_j$，交点左右斜率段的长度均趋于无穷。由真实递推，
$$
 P_{a+1}(t)=\min_{u+v=t}\{P_a(u)+P_{j-1,a+1}(v)\},
$$
只取合法分割。因 $V_{j-1}=W_{j-1}$，右子项总是至少 $v_+$，对有界 $v$ 和充分大的 $a$ 就等于 $v_+$。若 $|u|>2|t|+3\gamma+2$，由 (9) 有 $P_a(u)+(t-u)_+>t_+$。故对每个固定的 $t$ 和充分大的 $a$ 可写成
$$
 P_{a+1}(t)=\min_{u\ge-K_j(a)}\{P_a(u)+(t-u)_+\}.
 \tag{10}
$$
计算 $P_{a+2}(t)$ 时只需考虑有限个有界 $u$，故可令 (10) 同时对这些 $u$ 成立。将 (10) 代入两次，用 $(u-v)_++(t-u)_+\ge(t-v)_+$ 得 $P_{a+2}(t)\ge P_{a+1}(t)$。反向取 $u=t$。因此 $P_a(t)$ 最终稳定。式 (10) 右端是非减、相邻增量至多为一的函数的最小值，故稳定值也满足第 2 点。

第 1 点在交点两边给出第 3 点的两条尾部等式。对充分大的 $a$，$P_a(\pm T)=P(\pm T)$。若 $u<-T$，由 (9) 知 $\theta u-P_a(u)\le-\theta T+\gamma$，右侧在 $-T$ 取到。若 $u>T$，则 $\theta u-P_a(u)\le(\theta-1)T+2\gamma$，右侧在 $T$ 取到。有限区间内同时使用稳定性，便得 (8)。

现在定义 (3) 中的常数
$$
 \mu_p=
 \begin{cases}
   -P(0),&p=j,\\
   \min_{0\le\theta\le1}G(\theta),&p>j .
 \end{cases}
 \tag{11}
$$
因为 $P(0)\le0$、$G(\theta)\ge-P(0)$、$G(0)=\gamma$，故 $0\le\mu_j\le\mu_p\le\gamma$。由稳定性，每个 $P(t)$ 都是二进有理数。(8) 是有限条有理系数直线的最大值，故在 $[0,1]$ 上的最小值也是有理数。本文没有证明这些下极限常数严格为正。

#### 4. 较高柱数的最大偏差及等式区间

以下设 $p>j$。选固定整数 $A\ge1$ 充分大，使 (7) 对 $j\le p'\le p$、$a\ge A$ 同时成立，并保证第 3 节第 1 点对 $a\ge A$ 成立且区间非空。从 $(p,a)$ 出发，每当 $p'>j$ 且 $b>A$，将 $(p',b)$ 分成 $(p',b-1)$ 和 $(p'-1,b)$，到 $p'=j$ 或 $b=A$ 时停止。

这个二叉树中，落到 $j$ 柱的叶子数为
$$
 m=m(a)=\binom{a-A+h-1}{h}=\frac{a^h}{h!}+O_p(a^{h-1}) .
 \tag{12}
$$
确实，沿路径柱数减少 $h$ 次，相应的级别是从 $A+1$ 至 $a$ 中选取的弱递减序列，允许重复。其余叶子恰有 $a-A$ 次级别减少，最后一步为级别减少，柱数减少次数 $i$ 在 $0$ 至 $h-1$ 之间。故 $a>A$ 时其数目为
$\sum_{i=0}^{h-1}\binom{a-A-1+i}{i}=O_p(a^{h-1})$。
逐层使用 (7)，得到
$$
 \begin{aligned}
 G_{p,a}(\theta)
 &=mG(\theta)+\sum_{i=0}^{h-1}\binom{a-A-1+i}{i}G_{p-i,A}(\theta)\\
 &=mG(\theta)+O_p(a^{h-1}).
 \end{aligned} \tag{13}
$$
对 $0\le\theta\le1$ 一致成立。这里其余叶子每项都是固定级别的 $G_{p',A}$，由 (4) 直接有
$0\le G_{p',A}(\theta)\le\max(G_{p',A}(0),G_{p',A}(1))$。
事实上，柱数减少 $i$ 次的这类叶子各给出同一个 $G_{p-i,A}$，故对固定 $\theta$，左侧最终就是 $a$ 的多项式。取 $\theta=0$ 得所述次数与首项。

再证 (2)。在每个 $j$ 柱叶子取第 3 节给出的整段达到点，在每个其余叶子固定取一个达到 $\gamma_{p',A}$ 的盘数。将两个子区间的整数两两相加再加一，得到父项的区间，由 (5)、(7) 知其中全为父项的达到点。每个叶子所选区间的左右端点与相应的 $K_{p'}(b-1),K_{p'}(b)$ 相差至多一个固定常数。由 $K$ 的递推，父项两个端点的偏移量分别是子项对应偏移量的和。故根的两个端点偏移均为 $O_p(a^h)$，给出 (2)。

#### 5. 较高柱数在交点附近的下凸包

仍取 $p>j$。定义实变量函数
$$
 F(x)=\max_{0\le\theta\le1}\{\theta x-G(\theta)\}.
$$
对任意固定常数 $D>0$，在 $|t|\le D a^h$ 的整数上，一致地有
$$
 P_{p,a}(t)=m F(t/m)+O_{p,D}(a^{h-1}).
 \tag{14}
$$
这里 $m$ 按 (12) 取，允许为给定的 $D$ 增大固定起点 $A$。不同取法使 $m$ 改变 $O_{p,D}(a^{h-1})$，而 $mF(t/m)=\max_\theta(\theta t-mG(\theta))$，由 $G$ 有界可知只影响低阶误差。

先选整数 $T\ge M$ 且 $T>2D h!$，再取 $A$ 足够大，使对一切 $b\ge A$、$|u|\le T$ 有 $P_{j,b}(u)=P(u)$ 且偏移合法。于是充分大的 $a$ 都有 $|t|\le Tm$。由 (4)、(13)，
$$
 P_{p,a}(t)\ge \max_{0\le\theta\le1}\{\theta t-G_{p,a}(\theta)\}
 \ge mF(t/m)-O_{p,D}(a^{h-1}).
$$

反向需要整数分割。点集 $(u,P(u))$、$u=-T,\ldots,T$ 的下凸包在 $[-T,T]$ 上恰为 $F$ 的图像。事实上，每条下边的斜率都是两点的割线斜率，由第 3 节在 $[0,1]$ 内。按 (8)，斜率为 $\theta$ 的最高下支撑线是 $x\mapsto\theta x-G(\theta)$。因此这些线均在下凸包下方，且每条下边都包含在其中一条线上。

取包含 $t/m$ 的下边，端点横坐标为整数 $u<v$。若 $t=mv$，取全部 $m$ 个 $j$ 柱叶子的偏移为 $v$。否则令
$$
 t-mu=c(v-u)+e,\qquad 0\le c<m,\qquad 0\le e<v-u.
$$
取 $c$ 个偏移为 $v$，一个为 $u+e$，余下为 $u$。偏移和恰为 $t$，相应的 $P$ 之和至多为 $mF(t/m)+O_T(1)$，因为只有 $u+e$ 这一点可能高于下边。所有其余叶子的偏移取零，费用 $P_{p',A}(0)\le0$。由子项盘数非负和交点递推，向上合并后每次分割均合法。逐层使用 (5)，得出所需的上界，完成 (14)。

因 $F$ 是斜率在 $[0,1]$ 内的仿射函数的最大值，$x_+-F(x)$ 在 $x=0$ 取最小值 $-F(0)=\mu_p$。当 $p=j$ 时，第 3 节直接给出离散函数 $t_+-P(t)$ 在 $t=0$ 取最小值 $\mu_j$。两种情形的差别来自较高柱数可在许多 $j$ 柱子项之间分配整数偏移。

#### 6. 相对误差

令 $q=p-2$，$N=n+1$，$K_p(a-1)\le n\le K_p(a)$。对整个区间一致地有
$$
 N\sim\frac{a^q}{q!},\qquad
 W_p(K_p(a-1))\sim \frac{s a^{p-3}}{(p-3)!},\qquad
 W_p(K_p(a))\sim \frac{2s a^{p-3}}{(p-3)!}.
$$
这是[渐近最优性稿式 (3)](research/general/固定柱数的渐近最优性.md)的端点估计。由定义，
$$
 1-\frac{d_p(N)}{\Phi_p(N)}
   =\frac{W_p(n)-V_p(n)}{W_p(n)+1/2},
 \qquad 0\le W_p(n)-V_p(n)\le s\gamma_{p,a}.
$$
代入第 1 节的多项式首项，并用分母在左端最小，得 $\limsup E_p(N)\le H_{p,j}\gamma$。在 (2) 取 $n=K_p(a-1)+\lceil M_p a^h\rceil$，有精确差额，且 $W_p(n)\sim W_p(K_p(a-1))$，因为 $h=p-j<p-3$。故这个上极限达到。

同理，在 (2) 中用分母在右端最大，得 $E_p(N)\ge H_{p,j}\gamma/2-o(1)$。其余盘数都可写成 $n=K_p(b)+t$，其中 $b=a-1$ 或 $a$，且 $|t|\le D b^h$，常数 $D$ 可固定。对充分大的 $b$，这个范围只涉及交点两侧相邻的斜率段，因此
$$
 \begin{aligned}
 W_p(n)&\sim \frac{2\cdot2^b b^{p-3}}{(p-3)!},\\
 W_p(n)-V_p(n)&=2^b\bigl(t_+-P_{p,b}(t)\bigr).
 \end{aligned}
$$
若 $p=j$，第 3 节在此有限范围上一致给出 $t_+-P_{p,b}(t)\ge\mu_j$。若 $p>j$，由 (12)、(14) 和第 5 节的最小值结论，
$$
 t_+-P_{p,b}(t)\ge \frac{b^h}{h!}\mu_p-O_{p,D}(b^{h-1}).
$$
两种下界在 $t=0$ 都达到所写的精度。结合 $\mu_p\le\gamma$，得 (3) 中的下极限公式。$\square$

### A119. 任意目标分配与直径上界

这是我的推断，不是文献里的原话。详见[独立稿](research/general/任意目标分配与直径上界.md)。

#### 1. 结论

在 $p$ 柱 $n$ 盘的汉诺塔图上，记

* $\Phi_p(n)$ 为 Frame–Stewart 整塔转移的构造步数。
* $U_p(n)$ 为从一座整塔到任意给定配置的最短距离的最大值。每枚盘的目标柱可以独立指定，也可以是起柱。
* $D_p(n)$ 为图的直径，即任意两个配置之间最短距离的最大值。

则对所有整数 $p\ge3,\ n\ge0$，
$$
 U_p(n)\le(p-2)\Phi_p(n),\qquad
 D_p(n)\le2(p-2)\Phi_p(n).
 \tag{1}
$$
此外，对每个固定的 $p\ge4$，存在 $c_p>0$，使所有充分大的 $n$ 满足
$$
 \begin{aligned}
 U_p(n)&\le (2-c_p n^{-1/(p-2)})\,\Phi_p(n),\\
 D_p(n)&\le (3-c_p n^{-1/(p-2)})\,\Phi_p(n).
 \end{aligned}
 \tag{2}
$$
这给出构造上界。本文没有证明最远的两点一定是两座整塔，也不假设任意柱数上的整塔最短路已知。

#### 2. 标准分割与两目标配置

记 $B_p(t)=\binom{t+p-3}{p-2}$。在 $B_p(t)<n\le B_p(t+1)$ 时，$\Phi_p(n)-\Phi_p(n-1)=2^t$。对 $p\ge4,\ t\ge1$，取
$$
 n=l+m,\qquad B_p(t-1)\le l\le B_p(t),\qquad
 B_{p-1}(t)\le m\le B_{p-1}(t+1).
$$
两个整数区间下端相加为 $B_p(t)$，上端相加为 $B_p(t+1)$，故这样的分割总存在。各个斜率的重数在两组下端处按 Pascal 公式相加，区间内加一枚无论加到哪组均增 $2^t$，所以
$$
 \Phi_p(n)=2\Phi_p(l)+\Phi_{p-1}(m).
 \tag{3}
$$
单盘时取 $l=0,\ m=1$。以上都有 $m\ge1$。

**两目标引理。** 如果每枚盘的目标都在指定的两根柱中，则从任意整塔出发，有至多 $\Phi_p(n)$ 步的分配方法。允许一根目标柱就是起柱。

三柱上任意两个配置之间的距离至多为 $2^n-1=\Phi_3(n)$。最大盘位置相同时留下它，若位置不同，先把其余盘按归纳假设汇集到第三根柱，移最大盘，再按归纳假设从第三柱分到指定位置即可。

对 $p\ge4$，按柱数再按盘数归纳。选一根异于起柱和两根目标柱的暂存柱。先把最小 $l$ 盘整塔移至暂存柱，再在 $p-1$ 柱上按归纳假设分配其余 $m$ 枚，最后又在 $p$ 柱上按较小盘数的归纳假设分配暂存盘。最后一段可使用所有柱，因为已经放好的盘都更大，不会妨碍小盘。总费用至多为 (3) 的右边。零盘直接成立，引理得证。

#### 3. 允许全部目标柱的分配

设 $p\ge4,\ n\ge1$。起柱为 $A$，在较大的 $m$ 盘中，取目标盘数最多的柱 $C$，允许 $C=A$。选 $B$ 异于 $A,C$，再选 $E$ 异于 $B,C$，允许 $E=A$。记较大盘中目标异于 $C$ 的盘数为 $m'$，有
$$
 0\le m'\le \left\lfloor(1-1/p)m\right\rfloor .
$$
按以下五步安排。

1. 将最小 $l$ 枚整塔从 $A$ 移至 $B$，费用至多 $\Phi_p(l)$。
2. 在 $B$ 以外的 $p-1$ 柱上，把其余 $m$ 枚分到两根柱。目标为 $C$ 的放到 $C$，目标异于 $C$ 的全部暂放到 $E$。由两目标引理，费用至多 $\Phi_{p-1}(m)$。
3. 将 $B$ 上的小塔整塔移至 $C$，费用至多 $\Phi_p(l)$。
4. 在 $C$ 以外的 $p-1$ 柱上，从 $E$ 的 $m'$ 盘整塔开始按最终指定分配，费用至多 $U_{p-1}(m')$。这批盘的目标没有一枚是 $C$，也允许有盘要去 $B$。
5. 从 $C$ 上的最小 $l$ 盘整塔开始，在全部 $p$ 柱上按最终指定分配，费用至多 $U_p(l)$。

整个第 4 步均不触碰 $C$，较大盘在此步结束时已全部到位。第 1、3、5 步中较大盘的位置不妨碍小塔。因此，若写 $M=\lfloor(1-1/p)m\rfloor$，由 (3) 得
$$
 U_p(n)\le\Phi_p(n)+U_p(l)+U_{p-1}(M).
 \tag{4}
$$
这里用到 $U_{p-1}$ 非减。把较少盘数的任意目标扩充为较多盘数的目标，投影较多盘数的解到原盘集即可。

现在按柱数再按盘数归纳，三柱已证。由 (4) 和归纳假设，
$$
 \begin{aligned}
 U_p(n)
 &\le \Phi_p(n)+(p-2)\Phi_p(l)+(p-3)\Phi_{p-1}(m)\\
 &=p\Phi_p(l)+(p-2)\Phi_{p-1}(m)
 \le (p-2)\Phi_p(n),
 \end{aligned}
$$
最后一步用 $p\le2(p-2)$。由于任意两个配置可以经由同一座整塔连接，恒有 $D_p(n)\le2U_p(n)$。这就证明了 (1)。

#### 4. 固定柱数时的渐近估计

由差分表，对任意固定 $q\ge3$，当 $B_q(t)<z\le B_q(t+1)$ 且 $z\to\infty$ 时，
$$
 t=((q-2)!\,z)^{1/(q-2)}+O_q(1),\qquad
 \Phi_q(z)\asymp_q t^{q-3}2^t .
 \tag{5}
$$
第一式由 $B_q$ 的多项式表达式得到。第二式下界只取完整的上一组，上界按各组的重数 $\binom{t+q-3}{q-3}$ 配合几何级数求和。

对固定 $p\ge4$，取第 2 节的分割，$m\to\infty$。因 $M/m\le1-1/p$，由 (1)、(5) 有
$$
 U_{p-1}(M)\le(p-3)\Phi_{p-1}(M)=o(\Phi_{p-1}(m)).
 \tag{6}
$$
具体地，$M$ 对应的指数至多为 $m$ 对应指数的 $(1-1/p)^{1/(p-3)}$ 倍再加一个有界量，指数差趋于无穷。

置 $e_p(n)=U_p(n)-2\Phi_p(n)$。由 (4)、(3)，
$$
 e_p(n)\le e_p(l)-\Phi_{p-1}(m)+U_{p-1}(M).
$$
所以对充分大的 $n$，总有 $e_p(n)\le e_p(l)-\Phi_{p-1}(m)/2$。因为 $l<n$，按盘数归纳可知 $e_p$ 在全部盘数上有一个只依赖 $p$ 的常数上界（取此前有限项的最大值即可）。重新代入上式，利用 $\Phi_{p-1}(m)\to\infty$，得对充分大的 $n$，
$$
 e_p(n)\le-\tfrac14\Phi_{p-1}(m).
$$
最后，$B_{p-1}(t)\le m\le B_{p-1}(t+1)$，所以由 (5)，
$$
 \frac{\Phi_{p-1}(m)}{\Phi_p(n)}
 \asymp_p\frac{t^{p-4}2^t}{t^{p-3}2^t}
 \asymp_p n^{-1/(p-2)}.
$$
这就证明了 (2) 中的分配上界。

#### 5. 在任意两配置之间转移

给定任意起终态，仍以第 2 节的 $l,m$ 分组。只看较大的 $m$ 枚，选初态盘数最多的柱 $B$ 和终态盘数最多的柱 $C$，允许 $B=C$。再选两根互异且均不等于 $B,C$ 的柱 $E,F$。下面只让最小 $l$ 枚盘在中间作两次整塔转移。

1. 将最小 $l$ 枚从初态收为 $B$ 上一座塔。费用至多 $U_p(l)$，这是从整塔分配的逆过程。
2. $B$ 上的盘保持不动。在其余 $p-1$ 柱上，把较大盘中目标为 $C$ 的暂送 $F$，目标异于 $C$ 的暂送 $E$。这里只处理原本不在 $B$ 上的较大盘。
3. 把最小 $l$ 枚整塔从 $B$ 移到 $E$。
4. $E$ 上的盘保持不动。此时目标为 $C$ 的较大盘全在 $B,F$ 上，已无一枚留在 $E$。在其余 $p-1$ 柱上，把目标为 $C$ 的全部较大盘送至 $C$，把其余不在 $E$ 的较大盘暂送 $F$。
5. 把最小 $l$ 枚整塔从 $E$ 移到 $C$。
6. $C$ 上的盘保持不动。在其余 $p-1$ 柱上，把其余较大盘全部送到最终目标。
7. 从 $C$ 上的最小 $l$ 盘整塔出发，将这组盘分到指定位置，费用至多 $U_p(l)$。

其中第 2 步只处理起点不在 $B$ 的较大盘，第 6 步只处理目标不在 $C$ 的较大盘。两组盘数都至多为 $M=\lfloor(1-1/p)m\rfloor$。由删盘投影，直径随盘数非减，故这两步各自费用至多 $D_{p-1}(M)$。

第 4 步中，所处理的较大盘在这一步起始时只占 $B,F$，结束时只占 $C,F$。在 $E$ 以外的 $p-1$ 柱上，先由两目标引理倒放汇集到任一整塔，再由同一引理分配到指定位置，费用至多 $2\Phi_{p-1}(m)$。若 $B=C$，两端用同一对柱，仍可经过整塔转移。第 1、3、5、7 步全部只涉及最小盘组。因此
$$
 D_p(n)\le2U_p(l)+2\Phi_p(l)+2\Phi_{p-1}(m)+2D_{p-1}(M).
$$
固定 $p$ 而 $n$ 足够大时，$l$ 也足够大，可用第 4 节的 $U_p(l)\le2\Phi_p(l)$。又由 (6) 及 $D_{p-1}(M)\le2U_{p-1}(M)$，得到
$$
 \begin{aligned}
 D_p(n)&\le6\Phi_p(l)+(2+o(1))\Phi_{p-1}(m)\\
 &=3\Phi_p(n)-(1-o(1))\Phi_{p-1}(m).
 \end{aligned}
$$
代入第 4 节的比值估计，必要时取两项可用常数中较小者，即得 (2) 的直径上界。$\square$

### A120. 五柱整塔第 121 盘

这是我的推断，不是文献里的原话。详见[独立稿](research/next128/五柱121盘.md)。

#### 1. 目标与分解

用 $\Phi_p$ 表示 Frame–Stewart 整塔构造步数。先暂存 85 盘，四柱转移余下 36 盘，再放回暂存盘，得
$$
 d_5(121)\le 2\Phi_5(85)+\Phi_4(36)=2\cdot2943+1793=7679.
$$
因 $d_5(n+1)=2V_5(n)+1$，只须证 $V_5(120)\ge3839$。若有更短的最短疏散，每盘至多走 127 步，否则删掉它给出至多 3710 步的 119 盘疏散，与 $V_5(119)=3711$ 矛盾。

沿用[合并稿第 2、3 节](research/next64/五柱至120盘.md)的路径分解。起柱 $A$ 与指定柱 $B$ 终点同空。终点各堆中最早固定的底盘 $D_*$ 在 $H$ 步落到 $x$，此后不动。除它外，已启动的旧盘有 $k$ 枚，未启动的新盘有 $r$ 枚，$k+r=119$。至 $H$ 止费用为 $P$，此后旧、新盘各花 $Q,L$。记 $H$ 刚结束时在 $A$ 的旧盘数为 $a$。以下只用已得的全域下界
$$
 V(t)=\max(t,2t-3,4t-21,8t-97,16t-369,32t-1249,64t-3905)\le V_5(t).
$$
第 $k+1$ 枚首动时比它小的盘已经疏散，所有已启动盘都离开了 $A$。故 $P\ge1+V(k)+a\ge64k-3904+a$。令 $\Delta=L-64r+1344$。充分条件为
$$
 Q+a+L\ge127+64r,\qquad\text{即}\qquad Q+a+\Delta\ge1471. \tag{1}
$$

新盘只能用 $A,B,y,z$。其中允许柱 $y$ 的末用时刻 $T$ 不晚于 $z$，未用视为在 $H$ 末用。从第一步新盘动作扫至 $T$，每次用齐四柱记一次覆盖，以完成动作作为下一块首步，共 $b$ 次。记首步新盘动作后为 $t_0$，第 $i$ 次覆盖完成后为 $t_i$，真实终点为 $t_{b+1}$。

#### 2. 零覆盖

按[零覆盖稿第 1、3、5 节](research/next64/zero.md)，此处不用虚拟盘。终落 $y,z$ 的两组新盘数分别记作 $s,e$。前段漏用 $B,z$ 中某柱 $w$，后段不用 $y$。在第二组投影中交换前段的 $w,y$，接点这两柱均空，两组各成三柱转移。故 $L\ge f(s)+f(e)$，其中 $f(j)=2^j-1$。三柱整塔转移最小盘至少走 $2^{j-1}$ 步，所以 $s,e\le7$。

置 $E(0)=0$，$E(j)=1+V(j-1)$（$j>0$），$K(j)=\max(E(j),2j-2)$，$W(j)=(\Phi_4(j+1)-1)/2$。对两堆高 $u,v$，取 $U(u,v)$ 为下列各值最小者。

- 两堆在各自疏散的反方向都没有静止盘时，取 $V(u)+V(v)+K(u)+K(v)$。
- 否则令含最小静止盘的一堆高 $\alpha$，对面高 $\beta$，枚举 $(\alpha,\beta)=(u,v),(v,u)$。两堆中小于该盘的数目为 $0\le p<\alpha,0\le q\le\beta$。取
$$
 \max\{V(\alpha)+K(q),V(\alpha+q)-\Phi_5(p+q)\}
 +\max\{V(\beta),W(\beta-q)+V(q)\}+K(p).
$$

这是零覆盖稿式 (5) 只并入全部 $q$ 枚小盘、并将对面实际启动数放宽至 $q$ 的版本。对面较大的盘因静止盘阻挡只能用四柱。减去的 $\Phi_5$ 是重新分到两柱的构造上界。

对 $u+v+i=k$ 的全部非负分拆取最小，得 $Q+a$ 的以下下界。最后一列为加上 $f(s)+f(e)-127-64r$ 后对所有允许 $s,e$ 的最小余量。

|情形|所取表达式|余量|
|---|---|---:|
|$r=0$|$V(u)+E(v)+E(i)$|640|
|$r>0,T=H$，即 $s=0$|$U(u,v)+E(i)$|282|
|$T>H$，仅用两柱，$s=1$|$U(u,v)+V(i)$|218|
|$T>H$，已用三柱，$s\ge1$|$U(u,v)+2V(i)$|39|

第一行最大盘只动一次且在 $H$ 落到 $x$，$B$ 上的一堆要疏散。第二行在新盘首步观察，未用的 $y$ 堆至少一个方向全动。后两行在 $T$ 观察，仅用两柱时只有一步，第三堆可沿正向疏散。用过三柱时空闲活动柱已用过，往前往后都能疏散。各行均满足 (1)。

#### 3. 至少一次覆盖

以下忽略 $a$。四柱公式给出 $W(t)\ge\max(64t-1344,128t-3584)$。定义
$$
 I(e,r,j)=64e-j\Phi_4(e)+64(e+r-35)_+.
$$
在每个非尾块和尾块开始前，把一座额外的 $e$ 盘小塔转至该块漏用柱，尾块取 $y$，得到四柱疏散，故 $\Delta\ge I(e,r,b+2)$。若从 $t_i$ 起有 $e$ 枚旧盘始终在外，其此后费用加 $\Delta$ 至少为 $I(e,r,i+1)$，见[后段并盘](research/next64/splice.md)及[首步并盘](research/next64/persistent-100.md)。$b=1$ 时[三柱块计数](research/next64/blocks.md)取 $j=7$ 得 $r\le15$。

用[前段递推第 2 节](research/next64/persistent-extra.md)的 $F_i(m),S_i(m)$，分别表示任取 $m$ 枚旧盘从 $H$ 至 $t_i$ 的费用下界，以及右端均在外的加强下界。按[区间费用第 1 节](research/next64/height-advanced.md)加强 $R,Y$，用上述 $V,E$ 和
$$
 D(m)=\max\bigl(\{E(m)\}\cup\{V(m+j)-f(j):1\le j\le5,\ m+j\le121\}\bigr).
$$
分配上界 $C$ 始终用[三柱分配稿第 2 节](research/next64/height-split.md)的 $C_5$ 递推，超过 46 盘也不直接代入 $\Phi_5$。递推数组上界取 119。每个覆盖区间及最后到真实终点的区间都满足所需疏散条件。

对 $1\le b\le29$，枚举 $0\le r\le119$（一次覆盖仅至 15），计算
$$
 F_{b+1}(119-r)+\max_{0\le e\le29}I(e,r,b+2)-1471.
$$
按 $b$ 递增所得最小余量依次为

    33 13 98 145 154 128 159 146 157 134
    137 106 102 65 72 77 78 69 60 59
    62 64 53 42 35 36 37 25 12

对 $b\ge30$，只算前 31 个区间，取 $e=0$，除 $32\le r\le38$ 外最小余量为 2。若还有覆盖，第 31 个区间也可用同一下界，无须把截断处视为真实终点。

#### 4. 七个剩余参数

按[永久底段](research/next64/persistent.md)、[未来来访](research/next64/persistent-94.md)和[两端塔高](research/next64/persistent-many.md)递推。取实际 $k=119-r$，无高度补齐，也不使用长块奖励。对覆盖数范围 $l\le b\le c$，只观察到第 $l$ 次覆盖。保留至少一个后续区间，永久静止及未来来访均相对于真实终点定义。

若 $c$ 有限取 $B_*=\max_{0\le e\le10}I(e,r,c+2)$，否则取 $B_*=I(0,r,0)$。于是 $\xi=\Delta-B_*\ge0$。反例须满足 $Q+\xi\le1470-B_*$。在 $t_i$ 记永久底段高 $h$，其上尚需移动的盘数 $p$，受阻不能再进 $x$ 的外盘数 $d$，其余外盘数 $k-h-p-d$。设 $J(0)=0$，$J(d)=\lceil(\Phi_4(d+2)-1)/4\rceil$（$d>0$）。对 $d$ 枚受阻盘的未来费用与 $\xi$ 预留
$$
 \max_{0\le e\le\min(10,d)}
 \big\{(l+1-i)J(d-e)+I(e,r,i+1)-B_*,\ (l+1-i)J(d)\big\}.
$$
这是将其中 $e$ 枚并入新盘疏散，其余逐区间计费。另一项不并盘，只用 $\xi\ge0$。对以后的非来访盘可同样预留。其余转移沿用两端塔高稿的基本区间界。只删去费用必超预算的状态，同一状态保留前段费用下界的最小值。程序中首次无状态的下标如下。

|$r$|$[30,\infty)$|$[30,49]$|$[50,\infty)$|
|---:|---:|---:|---:|
|32|15|—|—|
|33|19|—|—|
|34|24|—|—|
|35|—|15|48|
|36|—|13|33|
|37|23|—|—|
|38|18|—|—|

所有分支均排除，故 $V_5(120)=3839$，$d_5(121)=7679$。该论证只给出了新斜率的第一个点。

#### 5. 复算

在仓库根目录先运行 [120 盘依赖核验](research/check/verify_120.py)，再运行[本稿程序](research/next128/check_121.cjs)。

    python -B research/check/verify_120.py
    node research/next128/check_121.cjs

程序核验整数递推和有限分支。路径投影、状态含义、归纳前提仍须按文稿检查。

### A121. 外部一般定理的复核（2026 年 12 月 20 日）

**来源与范围。** [agolkjaoi 的 Lean 工程](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)给出所有 $p\ge3$、$n\ge0$ 的 $H_p(n)=\Phi_p(n)$。此外，起点、终点任意且每盘至少移动一次时，最少步数在 $n<p-1$ 时为 $n$，在 $n\ge p-1$ 时为 $(\Phi_p(n)+2p-1)/4$。这些是外部定理。四篇中文重述合起来给出完整推导，各章附原文行号。

1. [整塔稿第 1 至 5 节](research/2026-12-20/towers.md)只用分割上界和二项式恒等式构造供给引理的路径。
2. [窗口引理](research/2026-12-20/window.md)从实际盘组的合法路径推出删去一枚盘时的局部不等式。两个窗口端点共用一步时，间隙的一单位余量正好抵掉这一步的重复计数。
3. [区间链](research/2026-12-20/chain.md)给出两种可能。保持整条路径的动作词而严格降低秩，或删除最小盘，令词长与总费用之和至少降低 $2^{t+1}$。
4. [按盘数与秩的归纳](research/2026-12-20/upgrade.md)从 $K_0(p)=K_t(0)=0$ 和 $K_{t+1}(p+1)=K_{t+1}(p)+2K_t(p+1)+p$ 得到任意全动路径长 $m\ge 2^tn-K_t(p)$。
5. [整塔稿第 6 至 10 节](research/2026-12-20/towers.md)把任何整塔路径节省的 $d>0$ 步带入更大盘数 $N$ 的全动路径，导出 $\Phi_p(N)+2p-1\le4m\le\Phi_p(N)+2p-1-2d$，矛盾。再按偏移量分配完成全动上界，处理零盘和首段。

**本机证据。** [复算记录](research/2026-12-20/README.md)列出固定版本、内核重放和公理。另写的[核验文件](research/2026-12-20/CheckStatement.lean)重新定义柱顶、一步移动、整塔路径和只允许正分割的递推，证明与源命题的对应，明确给出五柱结论。其最优性部分调用外部证明。旧稿的有限递推没有参与这里的证明。

### A122. 忽略辅助柱重命名时整塔最短路何时唯一（2026 年 12 月 20 日）

这是我的推断，不是文献里的原话。以下路径研究以 A121 的整塔和全动最小值为输入，未做优先权断言。固定起柱 $S$ 和终柱 $T$，全程只允许同一个辅助柱置换。对 $p\ge3$ 和 $N\ge1$，**只有一个等价类的充要条件为 $p=3$ 或 $N\le p-1$**。

证明。$N\le p-1$ 时最短长度为 $2N-1$。最大盘首动前、末动后各需至少 $N-1$ 步，故最大盘只动一次，两侧每枚其余盘恰动一次。前半依盘号从小到大，各占一根不同辅助柱，后半只得按反序收回。任意两组这样的柱名选择相差一个全局置换。三柱任意盘数时最大盘首动前须把其余盘全集中到唯一第三柱，末动后逆看也一样。长度 $2^N-1$ 强制两段都最短且最大盘只动一次，按 $N$ 归纳即得唯一。

设 $p\ge4,\ N\ge p$。按[分段公式与分组恒等式](research/2026-12-20/towers.md)在 $N=s_p(\ell)+e$ 中取 $\ell\ge2$，把 $e$ 优先分配给 $p$ 柱组。于是 $u_p=s_p(\ell-1)+\min(e,w_p(\ell-1))\ge2$，其余 $u_q\ge1$。按组从小到大依次移成整塔，所用柱数依次为 $p,p-1,\ldots,3$，再移最大盘并逆向收回（起终柱互换）。总长度 $1+2\sum_q\Phi_q(u_q)=\Phi_p(N)$。固定中点和整个后半程。第一组从 $S$ 移到 $X$ 时，首次移动组内最大盘前，其余组内盘至少使用一根 $S,X$ 以外的柱。只在该组转移中交换这根柱和另一根 $S,X$ 以外的柱，得到不同的等长路径。中点的每根辅助柱都有盘，保持该有标号中点的全局置换只能是恒等，故两路不等价。$\square$

### A123. 整塔近最优半程的非负余量分解

这是我的推断，不是文献里的原话。[完整证明与截取规则](research/paths/stability.md)。从整塔出发截到最大盘首动（含），长度写为 $V+1+\delta$，$V=(\Phi_p(N)-1)/2$。逐次在末步前被占的柱中取历史最大访客最小者，记该盘为 $b$，将当前不大于 $b$ 的 $u_q$ 盘分组并删去该柱。在这 $q$ 柱投影中，$b$ 首动前严格前缀 $A_q$ 的费用是 $(\Phi_q(u_q)-1)/2+a_q,\ a_q\ge0$。记 $h$ 为组数，$h_*=\min(p-2,N-1)$，未用组以零补齐。则

$$
2\delta=\left(\sum_q\Phi_q(u_q)-V\right)+(h_*-h)+2\sum_q a_q+2\varepsilon .
$$

证明。左起括号非负，因为可逐组移成整塔，每次封存一柱。各组保留从 $b$ 首动起的所有动作，每枚更小组内盘的末柱曾被至少和 $b$ 一样大的盘到访过，所以这些小盘随后也各动过。各组分别以 $A_q$ 结束时的盘位为初态，照原时序合并保留动作，加上最大盘首动。重插更大盘的每一步时，较小组都处在原路径该时刻的位置上，动作合法。这给出全动路，长度记为 $\Gamma_p(N)+\varepsilon$。各段无重复地计费，$V+1+\delta=\Gamma_p(N)+\varepsilon+\sum_{u_q>0}|A_q|$。用 A121 的 $2\Gamma_p(N)=V+2+h_*$ 化简即得。故最短时各项都为零。整路多走 $E$ 步时，正逆两半程的 $\delta$ 之和加上最大盘首末两次动作步号之差等于 $E$，这来自按原时间分段数步。

### A124. 任意柱数的中点柱底表及其稳定性

这是我的推断，不是文献里的原话。[证明和不等式 (5)–(7)](research/paths/stability.md)。盘由小到大从一编号。令 $s_p(\ell)\le N\le s_p(\ell+1)$。把中点的非空辅助柱底盘号递增排列，首项减零，其后作相邻差，末尾补零，依次记 $u_p,\ldots,u_3$。末项柱底为 $N-1$（$N=1$ 时表为空）。存在该柱底表的最短路径，当且仅当 $s_q(\ell-1)\le u_q\le s_q(\ell)$ 对所有 $q$ 成立。

证明。若末柱的历史最大访客到达该柱后又移动，可把它留在该柱，删除该盘的后续动作，更大盘从不碰该柱，更小盘不受影响，半程缩短。故最短时它就是柱底，逐轮删去较小组后其余柱底不变，A123 的组长便是相邻差。取 $\lambda=2^{\ell-1},l_q=s_q(\ell-1)$。帕斯卡公式和分段费用给 $\sum l_q=s_p(\ell)-1$、$V=\sum\Phi_q(l_q)+\lambda(N-s_p(\ell))$。于是第一括号分解为 $\sum_q[\Phi_q(u_q)-\Phi_q(l_q)-\lambda(u_q-l_q)]$，每项非负，按相邻增量恰在所述区间为零。反过来按组依次移成整塔，移动最大盘，再交换起终柱倒放，恰达最小值。

近最优时每根柱的历史最大访客可以按上述办法反复固定，累计至多删 $\delta$ 步、改变至多 $\delta$ 枚盘的终柱。若 $N=s_p(\ell),\ell\ge3$，每少一个单位至少使该组括号增加 $2^{\ell-2}$，故原始截取及修正后的组长向量均有 $\sum |u_q-l_q|/2\le\lfloor\delta/2^{\ell-3}\rfloor$。例如五柱 120 盘中点柱底必为 $(84,112,119)$，两侧分组在整路多走至多 31 步时仍为 $(84,28,7)$。这里尚未指定各非底盘的位置。

### A125. 首个非平凡分段内的全部指定中点

这是我的推断，不是文献里的原话。设 $p-1\le N\le\binom p2$，$h=p-2$，按中点柱底递增记各柱的底盘为 $b_j$，高度为 $c_j$。全部辅助柱都非空且 $b_j-\sum_{k<j}c_k\le p-j$ 对所有 $j$ 成立，是给定盘面能成为中点的充要条件。[证明、全部半程的生成和推论](research/paths/short.md)。

证明。一次盘从起柱直接进入空辅助柱，至多 $h$ 枚。达到 $2(N-1)-h$ 步时恰有每柱一个底盘直达，其余各动两次。给非底盘 $d$ 标区间 $[i,k]$，其中 $b_i$ 是第一个大于它的底盘，$k$ 是目的柱次序。它在每个区间内的底盘启动时均须处在某根编号大于 $k$ 的中转柱上（把终柱编号为 $h+1$）。相交的两区间不能共柱。覆盖 $j$ 的区间数恰为 $b_j-1-\sum_{k<j}c_k$，可用柱只有 $h+1-j$ 根，得必要性。反向按右端点从大到小分配中转柱。所有已经分配且与本轮相交的区间都经过本轮右端点，故不等式保证有足够余柱。正序每轮依次启动本组非底盘，直移底盘，将本轮到期盘从大到小归位。中转柱互异且未封存，每步合法，达到下界。取连续组长 $1\le u_i\le p-i$，总和可取 $h$ 到 $\binom p2-1$ 的每个整数，故下界始终可达。

相邻差 $u_j=b_j-b_{j-1}$ 加上前面各组留往后柱的盘数至多 $p-j$。在 $N=\binom p2$，求和强制各组连续。若 $p\le N<\binom p2$，取 $u_1\ge2,u_2\le p-3$，其余满足原界，总和仍可填满。将盘 1 改放第二柱，只有第二条约束增加一，仍满足。以上构造与镜像收回中，盘 1、2 从未共处辅助柱，故任何至少两枚最小盘组成的完整暂存塔都不是必经状态。

### A126. 每个柱底必直达，斜率八段及最后三柱的投影

这是我的推断，不是文献里的原话。以下令 $Y_p,\ldots,Y_3$ 按中点底盘递增编号，$I_j$ 为对应连续盘组，$H_j$ 为其底盘首动。$\alpha_j(u)=(\Phi_j(u)+1)/2$。完整证明见[柱底、取等、全动子序列替换和末三柱](research/paths/clip/rigidity.md)。

在 A123 的最短全动路径中，每组首动的是相应柱底，此前动过的盘都更小。若该柱底还要动第二次，可改它的初始位置并删去第一次动作，仍合法且全动，矛盾。因此每个柱底在每半程恰走一步。

设 $\binom p2\le N\le\binom{p+1}3$。各组 $j-1\le u_j\le\binom j2$，故 $A_j$ 加柱底首动用遍该组的 $j$ 根柱。在保留的 $R_j$ 中，除柱底外的一次盘都必须赶在下一柱底首动前离开原柱，此时只能直达 $Y_j$，每根原柱至多一枚。三柱末组只有一个辅助柱，结论相同。故 $|R_j|\ge2u_j-(j-1)=\alpha_j(u_j)$，求和强制逐组取等。每个起点各有一枚直达，其余均动两次。若本组盘跨至更迟柱，则下一柱底启动时恰在中转。若中转柱为 $Y_j$，则它和同起点的直达盘会相互阻挡。否则它压着下一组的一枚直达盘，不能第二步直接去下一柱，也不能等到再下一柱底启动后才离开，因为再下一组在此之前已用遍其柱集。故各组都完整。

任意 $N\ge\binom p2$，设 $k=u_3+1,\ a=k-2$。末三柱投影的前 $2^a$ 步必为三柱最短半程的前缀。其循环柱对词只需再找到下一个字母就能承载长 $2^a+1$ 的最短全动词，因这与最短半程的全动后缀相差一个柱名置换。偶数 $a$ 时末步即提供所需字母；奇数 $a\ge3$ 时若缺所需边，末段 $a$ 盘被迫沿三柱链做端到端转移，最小盘至少动 $2\cdot3^{a-1}>2^a$ 次，超过投影删盘给出的上界。$a=1$ 已由首段处理。将该全动子词插回 A123 的外组动作，若原末三柱全动部分有超额就会缩短全动路径，故末三柱投影最短。再用它的前 $2^a+1$ 步替换，此刻其他盘均已动过，不能再有其余动作，后续三柱仍用遍，外组必须全在三柱之外。详见上述稿第 4–5 节和[逐路核对程序](research/paths/clip/check_rigidity.py)。

### A127. 分段端点的全部中点与相邻组时序

这是我的推断，不是文献里的原话。[完整证明及所有路径的生成规则](research/paths/clip/breakpoints.md)。把 $s_j(\ell-1),s_j(\ell)$ 记为 $l_j,r_j$，$N$ 在 $s_p(\ell)$ 和 $s_p(\ell+1)$ 之间，$\ell\ge3$。固定 $3\le q<p$。若所有 $j>q$ 都有 $u_j=l_j$，或 $u_q=r_q$，则 $H_q$ 前所有 $j>q$ 组都停止，且一直在 $P_q=\{S,T,Y_q,\ldots,Y_3\}$ 以外。删去这些组后仍为最短半程。

证明。外组盘数记 $M$，外组在 A123 全动路径中的总费用记 $B$。投影到余下 $k=N-M$ 盘至少花 $\Gamma_q(k)$。帕斯卡分解 $\Gamma_p(M+k)=\sum_{j>q}\alpha_j(u_j)+\Gamma_q(k)$ 得 $B\le\sum\alpha_j(u_j)$。把第 $q$ 组的最短前缀 $A_q$ 加 $H_q$ 再截取为长 $\Gamma_q(u_q)$ 的全动子词。在原时刻插回外组，得到 $M+u_q$ 盘的全动路径。第一种条件下用上一段，第二种用本段，都有 $\Gamma_p(M+u_q)=\sum\alpha_j(u_j)+\Gamma_q(u_q)$，故 $B$ 必取等，余下投影的全动部分也取等。补回紧的 $A_j$ 即得最短半程。截至 $H_q$，第 $q$ 组用遍 $P_q$，其余早先的辅助柱已接收柱底，所以每一枚外组盘在保留部分都动过，新的全动路不能再有后续动作。从 $H_q$ 起到最大盘首动各柱底和最大盘又用遍 $P_q$，静止外组只能在其外。

在 $N=s_p(\ell)$ 时逐组套用，$I_j$ 在 $H_{j-1}$ 前只能全在 $Y_j$，且只可与相邻组交错。费用相加取等，每组自身都是最短整塔转移；任取各组最短转移并作满足这些时序的合法交织，费用也恰好。带柱名中点数为 $(p-2)!$。五柱 120 盘的三组必为 1–84、85–112、113–119。

### A128. 端点两侧各两盘，以及更一般的相邻组判据

这是我的推断，不是文献里的原话。[完整证明](research/paths/extra-disk.md)。置 $q=p-1,\ u=u_p,\ k=N-u,\ e=u-l_p,\ d=r_q-u_q,\ \lambda=2^{\ell-2}$。较大 $k$ 盘的半程超额记 $x$，从 $H_q$ 起第 $p$ 组尚有 $a$ 步。若 $\min(e,d)\le2$，则 $I_p$ 在中点整组成塔，较大 $k$ 盘半程最短。

证明。A127 再截取时只保留至 $H_q$ 的外组动作，它们已覆盖全部外盘，所以 $\Gamma_p(u+u_q)\le\alpha_p(u)-x-a+\Gamma_q(u_q)$。从 $l_p+r_q=s_p(\ell)$ 两侧分别算增量得 $x+a\le\lambda\min(e,d)/2$。若从 $H_q$ 起始终有外组盘在 $P_q$ 中，把一枚新的最小盘加到较大组截取后的全动路径。令新盘始终占原外盘占的一根柱，只有该柱失去最后一枚外盘时才跳到另一根有外盘的柱。每次大盘动时它都避开两端，且大盘用遍全部柱，它必动过。于是 $x+a\ge\Gamma_q(k+1)-\Gamma_q(k)\ge\lambda$。两界只能同时取等。若 $H_q$ 时至少两枚在外，选择第一步外组动作未动的盘来跟踪即省一步，故恰有一枚 $g$。此时外组保留段已用 $\alpha_p(u)-\lambda=\alpha_p(u-1)$ 步。删掉 $g$ 的至少一步，余盘已在 $Y_p$ 聚齐，倒放至柱底首动组成一条过短半程，矛盾。故必有聚齐时刻，已费 $\Phi_p(u)$，投影下界相加取等，不再分开。逐组应用即知只要各相邻组满足该判据，特别是总盘数离所选区间任一端点至多两盘，结论逐组成立。

### A129. 四柱所有最短路径的递推

这是我的推断，不是文献里的原话。A128 或 A126 在 $p=4,\ N\ge6$ 给出连续中点。设 $n=N-1,\ s=\max\{j:\binom{j+1}2\le n\}$，则首组大小 $t=n-s$，或在 $n<\binom{s+2}2-1$ 时也可为 $n-s+1$。两组投影分别是四柱 $t$ 盘和三柱 $n-t$ 盘的最短整塔转移，因各自下界相加恰好取等。所有合法交织反向也恰好取等。详细证明见[四柱研究稿](research/paths/four.md)，另有用 Bousch 势函数的独立证明。

计数证明。将最短疏散中恰有一根非起柱被占的每个时刻按顺序记下该柱。将小组最短路在其最大盘处拆成正向疏散和另一疏散的倒放，两者共享小组中点。大组在小组最大盘移动前不能启动。以后每个时刻能放入大组动作恰需小组在专用柱之外只占该动作的空闲柱，或小组已全到专用柱。三柱空闲柱构成相邻项不同的周期三字母串。因而只须把这个串的一个前缀匹配到第二条疏散的倒序记录中，剩余大组动作在小组全部到位后走完。新记录恰是第一条记录追加若干次专用柱号。追加长度是首次匹配前表示原起柱的记录数；不匹配则是其总数加一。每次递归至多增加一个等字母段，小盘初值核对后归纳知倒序记录至多 $s-1$ 段，三柱字串长度足够，按无限周期串计算吻合。保存每个中点的条数、三种字母的频数、六种周期的前缀匹配数和十二项匹配前的字母计数即可闭合，逐项公式及证明见第 9、10 节。对每个中点的半程数取平方求和得到整路数。[程序](research/paths/four_count.py)与[四柱已知数表](https://oeis.org/A143807/internal)前 11 项、独立轨道广搜至 14 盘、非压缩递推至 24 盘一致。文献范围与不同计数对象见[检索记录](research/paths/literature-supplement.md)。

### A130. 取等的动作顺序与禁边代价

这是我的推断，不是文献里的原话。以下推导在本仓库[柱对顺序](research/paths/chain/柱对顺序与近最优余量.md)与[带两端空柱的图下界](research/paths/chain/禁用柱对与两端空柱.md)给出完整细节，基于 agolkjaoi 的区间链证明。

令 $t\ge1,\ \lambda=2^t,\ r=2^{t-1}$。全动路径的余量 $\delta=m+K_t(p)-\lambda n$ 控制如下结构。其柱对词可按次序截为 $r$ 块，相邻块共用切分字母，每块包含一个可由每枚盘只动一次实现的柱对排列子序列，全部缺边数之和至多 $\delta$。证明是令 $L_t$ 为词中可实现子序列的最大收益，$D_t=K_t-L_t$。闭链取单个整词窗口，预算取穿过一个字母时两侧 $L_{t-1}$ 之和的最大值。间隙可嵌入邻近切口，于是 $D_t$ 不小于两侧 $D_{t-1}$ 和的最小值，递归到权二。此时一次盘以外的贡献非正，删去它们得到精确的最大一次盘数。空词由 $K_t(p)\ge r\binom p2$ 单计。整塔半程在前面补一条避开起柱的取等全动路，即得起柱的星形边及 $r-1$ 份全柱对排列，余量版本见该文第 4 节。

更强地，任意移动图上 $n$ 盘全动路初末分别避开 $A,B\subseteq S$，记 $\Lambda_t(X)=K_t(|X|)-(2^t-1)f(X)$，$f$ 数禁边。则 $\lambda n\le m+\Lambda_t(S)-\Lambda_t(A)-\Lambda_t(B)+\Lambda_t(A\cap B)$。完整归纳见图下界第 2–6 节。单侧收益允许初端避开预备集合的一部分并补其上一层常数，零盘给出所需的下界。切分少一柱的间隙时，若两见证柱组成合法边可容许多一单位，否则不允许，费用差由第 4 节式 (9) 精确抵消。不可拆区间删最小盘时若仅有一次删除，塌缩的间隙由该被删边提供合法见证。其余情况两端各扣上一层权重，沿链求和得到至少 $\lambda$ 的下降。按链秩和盘数归纳，空链见证基例及端点修正见第 6 节。因而普通全动路每完全漏用一个柱对至少损失 $\lambda-1$，又可合并独立柱集加强。单个柱对只由一枚盘使用时，删去它即知取等路径里该盘只能移动一次。[动作词核验](research/paths/chain/check_order.py)及[图下界核验](research/paths/chain/check_graph.py)分别独立列举。

### A131. 五柱 120 盘整路计数

这是我的推断，不是文献里的原话。[完整证明与计算方法](research/paths/clip/counting.md)、[程序](research/paths/clip/count_five.py)、[整数表](research/paths/clip/counts.txt)。以 A127 为前提，在五柱分段端点固定一中点，设其最短疏散数为 $C_\ell$。则整路数为 $6C_\ell^2$，因为有六种柱名排列且两侧可独立拼接。

证明。最小组为另一断点整塔，选它的内部中点和两条疏散，第二条倒放后与四柱剩余半程交错。按组投影可唯一恢复所有选择。五柱疏散中，记录起柱以外被占柱不超过两根的每个时刻及其占用集合。倒放时一旦超过两根，给较大组的四柱就不足两个空端点，不能插入任何一步；这种状态加上已固定的组柱，扣掉上层起柱后仍占至少三根柱，也不产生上层的记录。故略去这些时刻不丢信息。对记录串相同的路径累加权，和四柱真实盘面有向图作联合递推，每次推进小组，或在两端都空时推进大组。证明各项逐一对应及另一种两层递推见第 5、6 节。120 盘每中点的疏散数为 265 位，整路数为 531 位，模 $1000000007$ 得 $296530161$。重跑脚本核对了 120 盘完整输出。计算核对共享结构定理，未构成对 A127 的独立证明。

### A132. 整塔增量为十六的整段也必按连续盘号成塔

这是我的推断，不是文献里的原话。[三步容量证明](research/paths/clip/level4.md)和[另一份覆盖证明](research/paths/chain/layer4.md)。对 $s_p(4)=\binom{p+1}3\le N\le s_p(5)=\binom{p+2}4$，任一最短整塔路径在中点按连续盘号分组，每组投影及逐组删盘的半程都最短。以下不要求 A128 的相邻差判据成立。

证明。沿用 A128 记号，$|R_p|=4u-p^2+1-x$。下一组最短前缀 $Q=A_q+H_q$ 多插一盘至少增加四步。令 $\tau$ 为 $Q$ 第一次用遍全部 $q$ 柱的动作，含此步的后缀也用遍，否则在未用柱之间换一次位置就能插入一枚新最小盘，总增量至多两步。$H_q$ 时将第一组分成已在组柱 $Y_p$ 的 $J$ 和其余 $O$，令 $d_i,f_i$ 为 $R_p$ 中至此和此后的次数。$O$ 每枚 $f_i\ge1$，若从未访组柱，插入 $Q$ 跟踪它得 $1+d_i\ge4$。故 $O$ 中 $d_i<3$ 的只能先入组柱再离开，记有 $a$ 枚。由 $\tau$ 两侧都用遍 $q$ 柱，它们在 $\tau$ 时都还在组柱，与 $J$ 中 $d_i=1$ 的直达盘同时在场，起柱必互异。于是 $J$ 的一次盘数 $c_1\le p-1-a$。

将 $J$ 截至 $H_q$ 的动作倒放，得到从整塔出发到最大盘首动的半程，结束时原柱为空。两步盘对应的非起柱无序柱对不能重复，故 $c_2\le\binom{p-1}2$。投影到至多三步的盘，用[三步容量定理](Frame-Stewart-Lean-2026-12-08/Frame-Stewart-H1-完整中文证明.md)得 $c_1+c_2+c_3\le\binom p2$。因此 $4|J|-\sum_Jd_i\le2c_1+c_2+(c_1+c_2+c_3)\le p^2-1-2a$。$O$ 至少用 $4|O|-a$ 步，合计迫使 $x=a=\sum_Jf_i=0$，$O$ 每枚恰有 $d_i=3,f_i=1$。若其最后一步仍在其余柱间移动，可将它加到 $E_q$，多一枚全动盘却只多一步，违反此段全动增量至少为四。故各盘最后都在组柱，删去该组后继续归纳。$\square$

[逐路检查](research/paths/clip/check_rigidity.py)现也核对 A128 和本条，另将 156 个递归例子优先移动当前可动的较大组，其中 114 个改变了次序。全部通过。大盘数样例只核对构造，不能穷尽全部路径。

### A133. 复审原有最短路结构研究（基线 4ef2d86）

以 agolkjaoi 的整塔与全动精确值为前提，逐项核对了[柱底、删盘、截取、再次截取及增量十六](research/paths/review/core.md)、[柱对次序、两端空柱及覆盖证明](research/paths/review/chain.md)。原稿的两处表述已澄清。A123 只立即给出各组自身前缀和合成全动路径的最短性；删掉整组后的投影是否最短，必须另证。A125 的最终柱下标现在也对底盘定义，搬到该柱的第二步只对非底盘执行。这些是范围及记号的修正，未改变定理陈述。

本次在上述版本重跑 9 组命令，含 17,697 条归一化最短半程、各类柱对词、四柱轨道广搜到 14 盘与非压缩递推到 24 盘、五柱计数到 120 盘。每项均通过，五柱计数的程序输出与整数表逐行一致。这是复算，不把共享结构假设的递推当成独立验证。

### A134. 五柱 38 盘全部中点及任意柱数的第三个偏移

这是我的推断，不是文献里的原话。[从前后两段的步数界证明](research/paths/high/next3.md)，[按四柱覆盖段倒推的独立证明](research/paths/review/cover38.md)。沿用 A128 的 $q=p-1,\ell,\lambda,u,k,e,x,a$。设 $p\ge5,\ell=5$，只要第一组的 $e\le3$，它就完整停在组柱 $Y$ 上，内组投影最短。下证此结论，不使用内组投影预先最短的假设。

令 $H$ 为第二组柱底首动，$P$ 为除 $Y$ 以外的柱集。$Q$ 为第二组到 $H$ 的最短前缀，$E$ 为内组去掉各自首动前缀后得到的全动路径。从第一组柱底首动到 $H$，记第一组盘 $i$ 的动作数为 $d_i$，各 $d_i\ge1$。令 $B=x+a$。将 $Q$ 再截取得到的全动子词和第一组到 $H$ 的保留段合并，用 $s_p(5)$ 处左斜率四的全动支持线，余量为 $4e-B$。再删 $d_i>4$ 的盘，故 $B+\sum(d_i-4)_+\le4e\le12$。

反设自 $H$ 起始终有第一组盘在 $P$。A128 的错位盘引理迫使此后至少有一步从 $Y$ 离开。把 $E$ 贪心切成 $c$ 个刚用遍 $P$ 的区间，相邻区间共用一步，编号从零起。每段选末步首次用到的一柱，让新最小盘在末步前换到下一段的选柱（余尾选缺柱），得 $x+c\ge8$。同样可在每个切口转移一座 $q-1$ 盘整塔，得 $x+(2q-3)c\ge8(q-1)$。段首在外的 $h_j$ 枚盘均须在该段内部首次动一次，另有从 $Y$ 出发的一步，故 $a\ge1+\sum h_j$。若 $h_j$ 都至少为二，则 $c\le3$，又 $B\ge8(q-1)-(2q-5)c+1>12$。取第一个 $h_j=1$，有 $B\ge9+j,\ j\le3$。

设当时唯一在外盘 $g$ 此前在保留段共走 $D_g$ 步，第一组此后共 $a'$ 步。删 $g$、倒放其余盘得 $x+a'+D_g\le8$，由其后尚有 $c-j$ 段须各动一步得 $D_g\le j$。若 $g$ 自 $H$ 起至此一直在外，在 $E$ 加一最小盘先跟随它，再跟随任意在外盘，省去 $d_g$，违反增量八。故 $g$ 须曾在 $Y$ 后离开，$d_g\le j-1$。它在 $H$ 时若在外，此前从未访 $Y$ 则给 $Q$ 加盘跟随它只花 $1+d_g<8$；此前访过 $Y$ 则两次往返要四步。故它在 $H$ 时位于 $Y$ 且截至所选切口只进出一次。离开时必有更大的第一组盘 $h$ 在外，否则可把它及更大的本组盘从此固定在 $Y$，半程缩短。$h$ 在 $g$ 留驻期间必一直在外。给 $Q$ 加一最小盘，先跟 $g$，它进 $Y$ 时切换到 $h$，至多增加 $1+d_g+d_h$ 步，故 $d_g+d_h\ge7$。但 $d_h\le4+12-B\le7-j$，两者之和至多六，矛盾。聚齐后用投影下界相加即得所有取等结论。

五柱 38 盘为 $(20,10,4)$ 共增加三盘，末组至多增加一盘。共有七种组长，各自任意指定三根辅助柱，故恰有 42 个带标号中点。组长 $(23,10,4)$ 时必为 1–23、24–33、34–37 三座完整塔。全程 447 步，盘 38 只在第 224 步移动。B14 的第一处缺口由此解决。

### A135. 用另一套递推复核四柱和五柱的计数

**这是我的推断，不是文献里的原话。** [审稿与替代递推](research/paths/review/count.md)及[程序](research/paths/review/check_count.py)。对四柱直接保存周期前缀每个长度的子序列重数。追加一段同字母时，因相邻目标字母不同，匹配至多选一个新字母，按选与不选相加，故加总恢复原来的 22 项统计。对五柱构造至 84 盘的带权图，按真实四柱盘面逐层正向传权，静默节点只做加法。每条带权路径有唯一的两组投影及交织位置，所以到 120 盘的最后一层仍可逐条合计。复跑结果为四柱 1 至 120 盘逐项一致，五柱 4、10、20、35、56、84、120 盘的全部六列十进制整数一致。补明了四柱“只动一次”的时间范围与五柱合并顶点前的可延伸性。有限复算依赖中点定理，不能据此证明一般中点定理。

### A136. 提前截取与下一组偏移的一个一般分支

**这是我的推断，不是文献里的原话。** 使用 [复核稿第 6、7 节](research/paths/review/chain.md)的记号。令 $d=s_{p-1}(\ell)-u_{p-1}$。在下一组最短半程的末三柱投影第 $2^{k'_3-2}+1$ 步，已有下一组最短全动子词。把该子词插入第一组此前的动作，取两条斜率为 $\mu,\lambda$ 的全动支持直线，得 $B+c(\tau)\le\mu\min(e,d)$。其中 $c(\tau)$ 为从该步到下一组柱底首动之间的第一组步数。若未聚齐，跟踪下一次动作最迟的在外盘并省去一次必有的离柱动作，得 $B\ge\lambda+2$。若 $d=3$，则 $c(\tau)\le\mu-2$，故末三柱至少有一对相邻动作间无第一组动作。此时末三柱皆无第一组盘，删去下一组截取词中的末三柱投影，末端可补回三根空柱的常数。由两端空柱下界得 $B\le\mu[d-(\ell-k'_3)]$。当 $k'_3=\ell-1$ 时矛盾。这一分支无需对 $e$ 或 $p\ge5$ 加上界。

### A137. 五柱 38 盘的全部有标号整路数

**这是我的推断，不是文献里的原话。** 固定起终柱、盘号及辅助柱名，按移动序列计数。令 $M$ 是 A134 各组长在指定辅助柱命名下的疏散数。对内部整塔转移，先按其两半共享的中点分组，乘以到达该中点的前半程数，再对后一半与大盘的每种合法交织求和。每步所属组和每个内部中点都能从路径恢复，所以没有重计。固定父中点后两侧独立，故整路数为 $6\sum M^2$，等于

~~~text
326191616933962225273241733560266058010706813753270506336987137370841379442
~~~

[推导](research/paths/high/count38.md)、[七行表](research/paths/high/counts38.txt)、[三种复算](research/paths/high/count38.py)。逐行重跑通过，整路数模 $1000000007$ 余 $675402617$。三种计数共用 A134 的结构输入，没有穷举 $5^{38}$ 个盘面。

### A138. 五柱 35 至 56 盘整段的全部中点

**这是我的推断，不是文献里的原话。** [完整证明](research/paths/high/all8.md)和[算术复核](research/paths/high/check_all8.py)。三塔为连续盘号区间，长分别在 $[20,35],[10,15],[4,5]$，总和 $N-1$。每组投影最短，允许所有合法交织。假设第一组最后仍有错位。删掉最终归位且在截取词内恰走八步的盘，第一组每减一盘其半程成本恰减八，故保留的全动路径仍最短。减到 20 盘会违反提前截取界，因此归位盘至多动七步。在下一柱底启动之后的覆盖段里，若前三段内就只剩一盘在外，则它只进出一次组柱，在它驻留期间需有一枚更大盘在外，为它让位的这枚盘必须走满八步再归位，矛盾。由覆盖段总费得 $r_7\ge11$。再按启动前各切口中已动步数、活动盘数和新增活动盘数倒推，得 $r_6,r_5,r_4,r_3,r_2,r_1$ 依次至少为 $14,18,24,32,44,58$，故第一次切口的 $B_1\ge68$。但给此前第一组动作插入三枚新大盘，沿首次使用三根新柱的柱对反向各走一步，全动下界给 $B_1\le65$。排除错位之后，投影总成本强制同时取等，四柱余组已分类。检验遍历 192 种组长组合及 36 种首用柱次序，只检查数值。

### A139. 任意柱数、任意分界点两侧三盘及更一般的局部判据

**这是我的推断，不是文献里的原话。** 解决 B16。设 $\lambda=2^{\ell-2}=2\mu$。任意 $p\ge5,\ell\ge5$，只要 $B\le3\mu$ 就能剥去第一组，特别是 $\min(e,d)\le3$ 时。逐组迭代，结合低段和四柱定理，得任何 $p\ge3,\ell\ge3$ 在分界点两侧三盘内的全部连续中点。见[完整证明](research/paths/high/three.md)与[算术核对](research/paths/high/check_three.py)。

若未聚齐，取 $E$ 第一个只有一枚外盘 $g$ 在外的段首 $t_j$，看 $g$ 自 $H$ 起最后一次离开组柱的时刻。置 $s=g-1$，$A=\alpha_p(s+1)-1$，$\xi=\Gamma_p(s+1)-1$，$v=A(s)-A(s-1)$。在 $t_j$ 用 $2A+1$ 步插回它，得 $j\ge2\mu-2A-1$。小盘在它离柱前全动、离柱后重组，合计至少 $\xi+A$ 步，另计大盘和它本身，得 $\mu\ge\xi+A+1$。对离柱后的各段首，投影到已回组柱的小盘，剩余在外的小盘数逐段累加，给出 $\sum_{y=1}^{\mu-A-2}\lfloor(y-1)/v\rfloor\le2A-\mu$。若 $\xi\ge3v+1$，左边至少 $\mu-A-2$，大于右边。其他情形由分段增量只剩三行小参数，均矛盾。两份独立人工复核未找到实质错误，脚本另核对 4500 对参数，不能代替证明。

### A140. 末三柱双射、交错和与五柱 10 至 56 盘全表

**这是我的推断，不是文献里的原话。** [证明和算法](research/paths/high/count56.md)、[程序](research/paths/high/count56.py)、[表](research/paths/high/counts56.txt)。对 $p\ge4,\ell\ge3$ 每个固定的外部中点分布，末组有 $c=\ell-1$ 枚和 $c+1$ 枚时，疏散数相同。前者交换 $T,Y_3$，把原最大盘从 $S$ 移到 $Y_3$，再把 $c$ 盘从 $T$ 转移到 $Y_3$，恰新增 $2^c$ 步。反向去掉末组投影的最后 $2^c$ 步并交换两柱，取得最短的较短疏散。按末三柱定理，短疏散的外组动作在第 $2^{c-1}+1$ 个三柱动作处已停，故长疏散被删的部分是连续尾段，构造互逆。中点按相邻盘数配对，每个指定中点的疏散数各次幂的和在全段上的交错和都为零。这个恒等式不以一般连续成塔猜想为前提。

五柱 10 至 56 盘全表含 356 个标准中点、2136 个有标号中点和 47 个盘数的汇总。独立计数后核对 179 对双射、旧断点表和 38 盘七类，另用真实盘面交织复算 10 至 35 盘共 165 行，均通过。

### A141. 五柱 56 至 60 盘的手算证明

**这是我的推断，不是文献里的原话。** [证明](research/paths/high/next16.md)和[脚本](research/paths/high/check_next16.py)。更一般地，在 56 至 84 盘段且 $u_5\le39$ 时，若有错位，删盘简化及首次独留给 $r_{15}\ge19$。逐段使用 $r_{i-1}-r_i\ge\max(h_i+n_i,2h_i-4)$，以及第一组前四个十六步增量以外每盘至多八步，先得 $r_5\ge49$，再得 $r_4,r_3,r_2,r_1$ 分别至少为 $55,63,75,89$。故 $h_1\ge10$，$B_1\ge99$。截至第一次切口加入三枚一次新大盘却给 $B_1\le\alpha_5(39)-\Gamma_5(42)+3=97$，排除错位。脚本核对 70 组整数参数及全部倒推。

### A142. 给下一组的多个内部分组同时补盘

**这是我的推断，不是文献里的原话。** [补盘与三单位加一步证明](research/paths/high/early.md)。当 $\ell\ge6$，在 $Q$ 的每个 $j\ge4$ 的分组中，若其自身最短半程的末三柱盘数为 $\ell-2$，可以在该组柱底首动前增设一枚新盘。它先沿一条更早的柱对从内部末组柱走到本组柱，随后用原来的三柱词把 $\ell-3$ 枚盘移到原位。共多花 $\mu$ 步，增加 $\lambda-\mu=\mu$ 的全动收益。新增动作的时段互不重叠，增加的盘从此都固定在更后各组不用的柱上。若共有 $b$ 个这样的组、$Q$ 自身的末三柱盘数是 $k'_3$，则 $B\le\mu(d-b-(\ell-k'_3))+1$。最后的一步来自检查末三柱的相邻动作间是否有空柱时刻。

附加一步时，若 $E$ 的所有切口都有至少两枚盘在外，所有段恰两步，另有一次从组柱离开。至少连续四段可用原来两枚在外盘的轨迹代替两盘整塔移动，节省超过衔接费用。若有唯一在外盘，则补计它离柱前一段必须从组柱移开的小盘，结合 A139 的中间切口下界得到矛盾。因此 $B\le3\mu+1$ 即可排除错位，特别是 $d-b-(\ell-k'_3)\le3$ 时。

### A143. 五柱 61、62、63 盘与步数向量的有限递推

**这是我的推断，不是文献里的原话。** [完整数学归约](research/paths/high/disk61.md)、[整数检验](research/paths/high/check_61.py)。在 56 至 84 盘段若 $u_5\le42$，在每个覆盖段末记录活动盘已走步数的升序下界及 $r_i$ 上界。两次都活动的盘累计步数至少各加一，可保留前一次最小的若干分量。新活动盘若至多动三步，必有较大的盘在其驻留期间一直在外，故能抬高前一切口最大分量下界。各批盘的单步者只能使用互异的有序柱对，由此限制 $r_i$ 的下降量。递推只放宽条件，任何反例每轮都有键覆盖。第一次 $B_1\le121$，最后一轮还须 $r_{15}\ge23$ 或 $B_{15}\ge26$。复算第 14 轮 244 个键，第 15 轮 0 个，排除反例。三种盘数分别有 66、78、84 个有标号中点。这一段含计算机辅助的有限检查。

### A144. 双盘跟踪与五柱 56 至 84 盘整段的全部中点

**这是我的推断，不是文献里的原话。** [双盘与插回下界](research/paths/high/pair65.md)、[十五段归约](research/paths/high/pairs16.md)、[直接枚举](research/paths/high/check_pairs16.py)、[前缀和复核](research/paths/high/prefix84.md)和[独立程序](research/paths/high/prefix84.py)。五柱 $56\le N\le84$ 的所有最短路，都在中点有三座连续盘号的塔，长分别在 $[35,56],[15,21],[5,6]$，总和 $N-1$，每组投影最短。以下为计算机辅助证明。

若始终至少两枚在外，取最迟回到组柱的两枚作代表，每次换代表至多三步。由覆盖段成本和离柱次数约束，若 $r_{15}\le25$，就能在 $E$ 增添两盘而总费用加 $x$ 至多 30，小于所需 32。若有时只剩一枚，则按它最后一次离开组柱前后的小盘动作及插回整塔的代价得到 $r_{15}\ge26$。再将 $Q$ 的起柱三条边及七个完整柱对排列切成十五段，每对相邻的后续段中持续在外且只走一步的盘数上限依次是 $(2,3)$ 或 $(3,2)$。推得第二切口至少八枚在外。后来若有累计至多三步的盘离开组柱，它自第二切口起就在组柱上。它离开时较小盘均已让开，较大盘在此期间不能进出，因此第二切口在外的盘全部仍在外或已重新出来，连同该盘至少九枚。两端都不活动而此时在外者各另计两步。以这些必要条件递推，直接枚举最后两轮分别为 17 和 0 个键，另一程序按有序前缀和合并后为 3 和 0 个。两份脚本连同[对 A143 的替代复核](research/paths/high/check_pairs.py)均已复跑。

### A145. 近最优端点的删步修复与精确截断距离

**这是我的推断，不是文献里的原话。** [完整证明](research/paths/high/nearby.md)和[核验](research/paths/high/check_nearby.py)。当 $p\ge4,\ell\ge4,N=s_p(\ell)$，令 $\rho=3\cdot2^{\ell-4}$。半程多走 $\delta<\rho$ 步时，从实际小盘终态到唯一对应的标准中点距离至多 $\delta$。原半程可删至多 $\delta$ 步使终态成为该中点。按原始历史最大访客截取，偏移若非零，只可能一组低一、一组高一。对相邻组重新截取并插入一枚虚拟盘，强制外组曾聚齐。此时外组分割代价、聚齐后外组步数及内组超额之和不超过总超额，故非标准分割被排除。逐组删除聚齐以后的动作，逆向在真实终态重放被删动作即得距离界。从标准中点接最短修复路径给出反向不等式。因此指定终态的最小疏散超额与到标准中点集合的距离在 $\rho$ 截断后相等。对整塔两端分别使用半程结论，移动任一标准底盘至少需 $2^{\ell-2}$ 步，故整路额外步数小于 $2\rho$ 时最大盘仅在起终柱交替。五柱 120 盘多走至多 95 步时，最大盘首末动作之间离同一标准中点至多 47 步。充分阈值是否还能提高见原稿第 7 节。

### A146. 最大在外盘号等于以后同时在外的最大盘数

**这是我的推断，不是文献里的原话。** [证明](research/paths/high/peak.md)。从 $H_p$ 以后到 $H$，任取切口 $t$，记 $G(t)$ 为当时不在第一组柱上的第一组最大盘号，$h(t)$ 为当时在外盘数。则 $G(t)=\max_{s\ge t}h(s)$，而且在未来某个时刻在外盘集恰为 $[1,G(t)]$。证明中先固定第一组已在组柱上的最大盘号末段。如果 $H$ 时最大的在外盘此后始终在外，就在全动任务中把它改为第一组最大，初态放在 $H$ 时的位置，删去它此前全部动作。先前只有更小盘动作，后来受相对大小改变影响的盘始终分别在组柱上与组柱外。该盘被 $E$ 迫动，故严格缩短了全动路，矛盾。因此任一较早切口的最大在外盘随后必入组柱，紧临入柱前所有更小盘都在外。此法还给出 $B\ge\lambda+\alpha_p(G(H)-h(H)+1)-1$，因为跟随该盘时可以省去较小的在柱盘必须为其让路的动作。

### A147. 固定疏散超额的终态数及全部最短疏散

**这是我的推断，不是文献里的原话。** [推导](research/paths/high/shells.md)、[脚本](research/paths/high/check_shells.py)。在 A145 的分界点，若最小疏散超额为 $n<\rho$，则带标号的相应终态数为 $(p-2)!A_{p,n}$。在标准柱底尚不能移动的距离内，各组投影给出的距离下界可以按组从大盘到小盘依次实际完成。所以对固定标准中点，按费用取各单塔距离生成函数乘积的第 $n$ 个系数，得与 $\ell$ 无关的 $A_{p,n}$。单塔距离 $t<j+3$ 时若离开起柱的最大盘为 $b$，非起柱中占用 $g$ 根，费用恰 $2b-g$，因为每根非起柱至多有一枚只动一次的盘，余盘可各用不同中转柱。容斥后单塔 $t$ 次系数是柱数 $j$ 的 $t$ 次多项式，最高项 $j^t$。逐次乘入新柱的因子并作离散求和，得 $p\ge\max(4,n-3)$ 时 $A_{p,n}$ 为 $2n$ 次多项式，最高项 $p^{2n}/(2^n n!)$。按每组首次聚齐拆分，任意指定终态的最短疏散均可由标准最短疏散和各组最短尾段作合法交织，无重复。复算覆盖三至八柱小图及 $n=1,\ldots,7$ 的最高阶差分。

### A148. 五柱 84 至 94 盘及任意高段的后半费用

**这是我的推断，不是文献里的原话。** [两盘跟踪的改进与一般估计](research/paths/high/shadow.md)、[三十一段归约](research/paths/high/pairs32.md)、[脚本](research/paths/high/check_pairs32.py)。五柱 84 至 120 盘段中 $u_5\le66$ 的三组必连续成塔，覆盖 84 至 94 的全部组长。在 $E$ 中若始终至少两枚在外，改换代表的困难动作向前或向后与相邻动作合并，换代表平均至多两步，故 $r_{31}\ge62$。若曾独留，记比独留盘小的盘数为 $s$，$A(s)=\alpha_5(s+1)-1$，$C(s)=\min_m(2m+A(s-m))$。从该盘最后离柱前后分别选切口，已归位的小盘投影倒放，仍在外且跨两段的小盘至少各付两步，得 $r_{31}\ge\max(32+A+C,57+2(C-A))\ge57$。一般的 $r_{\lambda-1}\ge(7/4-O(1/\ell))\lambda$ 见同稿第 4 节。

前段把十五个完整柱对排列各切为两段，另计首段。对任意 $b$ 枚活动盘，按其中继续活动的枚数 $j$ 枚举，旧最小 $j$ 项累计步数、这些盘本段的动作和新增盘的累计步数相加，取最小值，得到新的 $b$ 项和下界。只按盘数、下一段上限与得分除四的整数部分合并，得分取大，各下界取小，故不丢失可行路径。计算复跑得首段 $B_1\le369$，最后三轮键数为 1、1、0。

### A149. 四柱分界点的稳定性临界值

**这是我的推断，不是文献里的原话。** [证明](research/paths/high/sharp4.md)与[重放](research/paths/high/check_sharp4.py)。四柱 $N=s_4(\ell)$、$\ell\ge4$ 时，设 $\lambda=2^{\ell-2}$。首次可以改变中点柱底的半程超额为 $\lambda-1$，整路超额为 $2\lambda-2$。对 A145 未覆盖的异常分组，将三柱内盘词消去相邻同柱对的往返，在原时刻选出 $\lambda$ 步。相邻动作的空闲柱互异，故可在每个间隙单独置换柱名，使前 $\lambda/4+1$ 步承载最短全动子词。原外组底盘若还没访问组柱，则前缀可删步数已超额。否则重截取并计余下各间隙至少一步，给出 $\delta\ge\lambda-1$。反向构造只留一枚盘逐步跟随三柱空闲柱，恰达此值。末四柱构造适用于更高柱数，给出上界。有限重放通过 29 例，四柱十盘的 512 个终态另作广搜。

### A150. 五柱连续分类推进到 97 盘，另一端覆盖 116 至 120 盘

**这是我的推断，不是文献里的原话。** [最终归约及复算说明](research/paths/high/to97.md)、[独留距离差](research/paths/high/firstsolo.md)、[距离检查](research/paths/high/check_firstsolo.py)、[三十一段检查](research/paths/high/check_97.py)。在首次独留盘 $g$ 离开组柱后，取最后一枚大于 $g$ 的外盘入柱的时刻。此时 $1,\ldots,g$ 至多占三柱。把它们收成整塔的距离，减去删掉 $g$ 后收塔的距离，是首次独留时剩余费用的上界。五柱小图核对至 $g=9$，更大时直接用 A148 的两侧让路费用，得 $r_{31}\ge62$。在 $u_5\le69$ 时，起点预算上界 417，按整数分值合并，最后三轮为 1、1、0。另若 $u_4\ge24$，则 $B\le64$，只能有至多两枚在外，但删掉它们倒放给 $r_{31}\le60$。故这两种条件各自充分，覆盖整段 464 组中的 374 组。此为含有限核对的计算机辅助研究证明。

### A151. 对 A133–A150 的复审和带标号距离核对

**这是我的推断，不是文献里的原话。** [逐项复审、文献更新及重跑结果](research/paths/next/review.md)，[独立带标号广搜](research/paths/next/check_labeled.py)。固定目标柱后，全图按五进制枚举，每对柱至多有一个由较小柱顶移向较大柱顶或空柱的动作，得到所有无向邻接。逆向广搜逐层给出精确距离，取差时才将其余三柱固定。对 $g=1,\ldots,9$ 得最大距离差 $1,2,2,2,4,5,6,7,8$，与 A150 一致。重跑三十一段递推和两份计数表，输出一致。修订首次独留 $s=1$ 时计费的截止时刻，以及长短末组的停稳次序，原有数值与适用范围不变。

### A152. 每个全柱对区间的严格下降与五柱一般情形

**这是我的推断，不是文献里的原话。** [完整纸笔证明](research/paths/next/descent.md)。在 $Q$ 的全柱对区间内，最大在外盘号 $G$ 必下降。否则盘 $G$ 若回到同柱便可删去这段动作，若从 $X$ 到 $Z$ 便借用 $Q$ 中 $\{X,Z\}$ 腾空的时刻，在截取全动路中把至少两步改成一步。其余较大外盘固定，较小盘不被挡，A146 保证此盘以后还须入柱。两种情形都破坏最短性。

固定 $g=G(H)$，每次下降前 $1,\ldots,g$ 同时在外，故每个全柱对区间中它们都要移动，只走一步的盘不能同时有入组柱和出组柱两个方向，否则对应的一对柱始终有一根被占。因此每段至少走 $2g-(p-3)$ 步。起柱星形段至少走 $2g-\binom{p-1}2$ 步。共有 $\mu-1$ 个全柱对区间，$\lambda=2\mu=2^{\ell-2}$。删掉这 $g$ 枚再倒放，得它们的总步数加 $B$ 至多 $\lambda g$，故 $B\le\binom{p-1}2+(\mu-1)(p-3)$。五柱 $\ell\ge5$ 时这至多 $3\mu$，与三单位预算引理矛盾。结合低段，五柱所有 $N\ge10$ 盘均按连续盘号成塔。对固定任意 $p$，$s_p(\ell)\le 2^{\ell-3}$ 时仅由严格下降即可得到结论，至多余有限多层。

### A153. 同柱起点与六柱一般情形

**这是我的推断，不是文献里的原话。** [六柱证明](research/paths/next/six.md)。令 $g=G(H)$，$h$ 为 $H$ 时在外盘数。前 $g$ 盘在 $H$ 后全要动，在 $H$ 前又各已走至少 $\mu$ 步，故 $\Gamma_p(g)\le B\le\mu h$。若上个分段已经分类，比较 A152 的上界与 $\Gamma_p(s_p(\ell-2))$，得前 $g$ 枚在 $H_p$ 时同柱。最低层 $\ell=5$ 先允许至多 $p-4$ 枚在塔外，再计首段得到同样结论。首段一步盘至多 $p-2$ 枚，故 $B\le(p-3)\mu+1$。

将 $E$ 切成 $c$ 个完整覆盖段，插入一枚及两枚新盘给 $x+c\ge2\mu$、$x+3c\ge4\mu$。若首次独留发生在第 $j$ 个切口，删掉独留盘倒放，由它此前的 $\mu$ 步得 $j\ge\mu$。逐段计起点在外盘的第一步和另一步离柱，是否独留都得到 $B\ge3\mu+h-1$，于是 $h\ge4$ 且 $B\ge3\mu+3$。六柱上界为 $3\mu+1$，矛盾。按分段归纳再用 A152，六柱 $N\ge15$ 全部连续分组。

### A154. 相邻区间的一步盘约束与七柱一般情形

**这是我的推断，不是文献里的原话。** [证明](research/paths/next/neighbors.md)。对 $H$ 时在外的 $h$ 枚，记 $c=p-3$，$z_i$ 为第 $i$ 个完整柱对区间中 $2h$ 减去它们的步数。入柱一步盘不能占段首最大在外盘所在柱，故至多 $c-1$ 枚。若有 $c$ 枚出柱一步盘，前段不可能有入柱一步盘。否则固定的最大在外盘须在两段交界附近占过三根不同的柱，三柱都避开这 $c$ 枚的终柱，违反柱数。若前段也有出柱一步盘，在最大盘首次归位前，恰走两步并归位的盘须避开一步盘的落柱与归位盘的来柱，故 $z_{i-1}\le1$。将 $z_i=c$ 与左邻配对，就得 $\sum z_i\le(p-4)(\mu-1)+1$。星形段各至少一步，倒放其余盘得 $B-h\le\sum z_i$，而 A153 给 $B-h\ge3\mu-1$。七柱矛盾，故 $N\ge21$ 全部按连续组分类。

### A155. 八柱一般情形

**这是我的推断，不是文献里的原话。** [完整证明](research/paths/next/eight.md)。设 $\rho=B-h,\ \theta=(\alpha_8(g)-2g+6)_+$。A154 同时计入 $H$ 时在 $Y$ 且将离柱的盘，得 $\rho+g+\theta\le4\mu+3$。若 $g\le7$，直接收塔即违反 A153 的下界。若 $g\ge66$，在完整区间插入二十一枚一次盘，得该段至少 $\Gamma_8(g+21)-21\ge2g-1$ 步，也矛盾。

从 $H$ 起若总有两枚在外，用两盘跟踪得 $\rho\ge4\mu-2$。若曾独留，设独留盘号为 $s+1$，取最后更大盘入柱后的距离差 $\delta$。令 $C(s)=\min_z(2z+\alpha_8(s-z+1)-1)$。按独留盘最后离柱前后的动作计得 $\rho\ge4\mu-\delta+\max(-1,2C(s)-6)$。小盘数直接取差；较大时利用此刻的另一空柱，先收其中最小的 $s-4$ 枚，再用七柱收五枚，得 $\delta\le\Phi_8(s-4)+5$。结合 $s+2\le g\le65$，代入各段线性式均超过上界。按分段归纳及 A154，八柱 $N\ge28$ 全部按连续盘号成塔。

### A156. 九柱全部中点及倒推八个区间

**这是我的推断，不是文献里的原话。** [九柱证明](research/paths/next/nine.md)，[九行整数表复核](research/paths/next/check_nine.py)。对于 $\mu=4,8,16$，利用 $H$ 时组柱上的 $y=g-h$ 枚小盘此后都要离柱，若曾独留还至少有 $y-1$ 枚回柱，比较前后费用与两根非目标空柱给出的收塔上界，排除错位。对于 $\mu\ge32$，从 $H$ 的 $B\ge99$ 开始，每倒退一个完整柱对区间，最大在外盘号 $n$ 严格增大，预算至少增加 $\max(2n-6,4n-192)$。前项来自一步盘上限，后项来自插入二十八枚一次盘。以切口补塔费用作上界，倒推八次得 $n\ge109$，预算至少 1267。此前的星形段与完整段已使这 $n$ 枚盘走了足够多步，倒放其余盘得到预算至多 $63n-23(4n-192)\le1255$，矛盾。因此九柱从 36 盘起全部连续分组。

### A157. 任意柱数下从两个切口估计错位的必要代价

**这是我的推断，不是文献里的原话。** [两个引理的完整证明](research/paths/next/two-cuts.md)。若 $\ell\ge5$ 时第一组错位，删去 $1,\ldots,g$ 后倒放余盘，启动余量 $D$ 至少为 $p-1$。否则各反向柱对区间都用遍全部柱，连同起始星形段给 $\rho\le g-t$。选首次归柱最晚的一枚跟踪或同时插入始终在外的盘，扣除其余盘的归柱和让位，得 $\rho\ge\lambda-2+g-t$，矛盾。再按后段一步盘的起讫位置分类，或在盘 $g$ 归柱前跟随它搬虚拟塔，或在最终最大错位盘留在组柱期间跟随挡住它的大盘，可得 $B\ge 2g-t+\mu-1$。如果 $g\le p-1$，切口补塔只需 $2g-t$ 步，因此 $g\ge p$。

### A158. 任意柱数的连续分组、停稳时刻与柱对顺序

**这是我的推断，不是文献里的原话。** [统一证明全文](research/paths/next/all.md)。对任何 $p\ge3$，自 $N=\binom p2$ 起每条最短整塔路径的每座中点塔都按连续盘号分组，组长恰由 A122 以后的柱底区间与总和条件给出。自 $N=\binom{p+1}3$ 起，每组在下一组底盘首动前已全部停稳。低于连续性门槛时使用[短段判据](research/paths/short.md)。

证明从截取后的最短全动路径 $W$ 出发。若第二组底盘首动时最大在外盘为 $g>0$，它日后必进第一组柱，否则重排其相对大小并删去前缀可缩短 $W$。于是 $B\ge g$。在第一组底盘首动时，按上一层归纳把外盘分回若干初塔。若比某初塔底盘大的外盘来访，取最大者，把它在 $W$ 的初态改到该柱并删去到访为止的动作，仍全动，矛盾。故每座初塔有相应的柱数限制。对每塔数底盘首动前的半程、已回柱大盘从后倒读的半程和其余盘在每个完整柱对区间的强制步数，总得 $B\le g$。取等要求初塔底盘一步直达，前 $g$ 枚此后每段各动一步，必在内外之间换侧。第四段起完整段数是奇数，故到切口时它们应全在组柱上，矛盾。第三段直接逐初柱计费，取等时若中点仍错位，给内盘插一枚新最小盘只需一步，违反全动增量。最后用本层第一组最短转移的两半及各内组终柱星形构出下一层所需的柱对顺序，归纳无须一般柱对链不等式。

### A159. 停稳门槛的最优性及所有延迟向量

**这是我的推断，不是文献里的原话。** [完整证明及最小例子](research/paths/next/delay.md)、[独立回放程序](research/paths/next/check_delay.py)。设 $L=\binom p2\le N\le U=\binom{p+1}3$。第 $j$ 组在下一组底盘首动时尚未归位的盘必为该组最小的 $d_j$ 枚，各余一步且早于再下一底盘。固定组长时，所有 $d_j$ 可独立取 $0$ 至 $\min(j-3,u_j-j+1,\binom{j-1}2-u_{j-1})$。必要性来自一步、两步盘及其占用的无序柱对，充分性由逐组分块、核对临时空柱数的同时构造给出。固定盘数时等价于 $0\le d_j\le j-3,\ \sum d_j\le\min(N-L,U-N)$，因为允许的各组长度区间相加无空缺。因此 $p\ge4$ 时每个内部盘数都有延迟例，$U$ 是此后永远停稳的最小门槛。三至七柱的全部 256,975 个组长和延迟量组合均已构造并逐步回放，八至十三柱各另试 128 个样本。

### A160. 对统一归纳的逐行复核与 Lean 局部证明

**这是我的推断，不是文献里的原话。** 对 A158、A159 的[逐项复审](research/paths/next/all-review.md)未发现实质漏洞。已经把最大访客、峰值返回、严格下降、奇偶计费、真实路径中观察空柱的投影、单步插盘、第三段归位及更高分段的两端计费写为 [Lean 模块](research/paths/formal/README.md)。首批七个文件选定 26 项声明，编译、依赖公理检查和[导出内核重放](research/paths/formal/verification.txt)通过。第三段还可从 $W$ 费用恰为 $2N-\binom p2$ 直接计费。每个柱对至多承载一枚只走一步的盘，其余全动盘至少两步，取等后每盘至多两步。外盘中只走一步者至多 $p-1$，故内盘费用恰取等，若有滞留则可插入一步，矛盾。机器证明的准确前提见模块说明。

### A161. 全部最短整路数的增长率与归一化极限

**这是我的推断，不是文献里的原话。** [四柱极限和五柱证明](research/paths/next/growth-five.md)、[任意固定柱数](research/paths/next/growth.md)、[按步数归一化的全部聚点](research/paths/next/growth-rate.md)、[常数区间复算](research/paths/next/check_growth.py)。固定 $p\ge4$，$G_p(N)$ 为带标号最短路径数，$H=\Phi_p(N)$。对 $N\to\infty$，
$$
 \log_2\log_2 G_p(N)=((p-2)!N)^{1/(p-2)}+
 \frac{p-4}{p-2}\log_2 N+O_p(1).
$$
连续分组使首组整塔转移与余组疏散的交织可以单独计算。记录每个非初始时刻起柱以外的占用集合，合并被迫只能用同一柱对的相邻记录。相同柱对不能连续走两步，单柱记录另有斐波那契上界。据此证明交织对归一化对数的贡献是次级项。按组长把计数转为最大值递推，展开成有容量限制的四柱各段之和，用至多两个支撑点的分布和逐行取整控制误差。进一步 $(\log_2 G_p)(\log_2 H)/H$ 的下极限与上极限分别是 $(p-3)L_0$ 与 $(p-3)m$，其中 $L_0$ 约为 $0.948108$，$m$ 约为 $2.301503$。$p\ge5$ 的全部聚点填满该闭区间。数值区间另用四柱整数递推的向外取整验证。

### A162. 由任意最短整塔路径到连续中点的 Lean 证明

**这是我的推断，不是文献里的原话。** [形式化说明](research/paths/formal/README.md)和[整塔总定理](research/paths/formal/Main.lean)。给定 $p=i+3$、$N\ge\binom p2$、起终柱不同、合法的整塔转移和对所有同端点合法路径的长度极小性，证明最大盘恰在正中移动一次，各辅助柱恰持有非空连续盘段，组长满足 A158 的式 (1)。完整证明从 [Global.levels](research/paths/formal/Induction.lean) 追溯。关键是内盘投影先只继承截取等号。第一组归齐后，才从两个费用下界相加取等恢复投影最短性。首批完整核验共 23 个模块，Lean4Lean 逐模块检查 1029 项声明，选定 76 项通过依赖公理检查和内核重放。复现程序及最新日志见形式化说明。

### A163. 中点可达性与五柱任意分段的计数已形式化

**这是我的推断，不是文献里的原话。** [Converse.realized](research/paths/formal/Converse.lean) 对任意允许的标签与长度给出最短整路。[同码当且仅同盘面](research/paths/formal/Unique.lean)结合[编码计数](research/paths/formal/CountFive.lean)，推出[五柱实际盘面数](research/paths/formal/Positions.lean)。在 $98\le N\le112$ 为 96，在 $113\le N\le120$ 为 $6(241-2N)$。公理、Lean4Lean 逐模块复查及 98 项声明导出重放通过。本项只计算中点。

### A164. 任意柱数的中点计数、时序及交织充要条件

**这是我的推断，不是文献里的原话。** [CountAll.countBoards](research/paths/formal/CountAll.lean) 以区间卷积和阶乘给出 A158 中点数直至真实盘面的双射。[Timing.half](research/paths/formal/Timing.lean) 按原动作表证明所有组的底盘唯一首动、限制柱和费用。对 $\ell\ge4$，任一后组底盘或比它大的盘移动以后都不能再动前组盘。核心是给每个递归证书标记实际的柱底首动，核对删柱后序号与原路径的内盘动作计数。[Shuffle.characterize](research/paths/formal/Shuffle.lean) 则按合法性、各组终点与长度取等以及两侧共用中点刻画全部最短路。32 个模块逐个通过 Lean4Lean 复核，118 项选定声明通过公理检查和内核重放。

### A165. 大组能提前多少步，以及最短路计数的次项

**这是我的推断，不是文献里的原话。** 固定允许中点和相容的大组疏散。一个前缀能在前面 $u$ 盘完成之前执行，当且仅当它能分成不超过 $\ell-2+\mathbf1_{\{u>s_p(\ell-1)\}}$ 个连续块，每个块至少漏掉一根大组柱。见[充要条件与次项证明](research/paths/next/advance.md)。固定柱数时，最长提前步数为 $\Theta_p(\ell(\log(\ell+1))^{p-4})$，合法交织数的最大二进对数为 $\Theta_p(\ell^2(\log(\ell+1))^{p-4})$。由此得到 A161 的更小误差和断点处的完整多项式。

[五柱精确极值](research/paths/next/prefix.md)及[两套构图核对](research/paths/next/check_prefix.py)。98 盘按第二组长度 $21,\ldots,28$，可提前的步数上限依次为 $18,26,34,40,40,40,40,18$。120 盘上限为 18。两套图在四柱小问题的 42 个表项上一致。此项尚未形式化。

### A166. 全盘数的中点判据和实际投影的双向等价

**这是我的推断，不是文献里的原话。** [短段判据](research/paths/formal/Short.lean)由最少步数推出每个中点的柱底数和容量条件。逆向按从大到小拆各塔，证明每个符合条件的盘面均可达。因此每个 $p\ge3,N\ge1$ 的中点集合均有充要判据。[Projection.characterize](research/paths/formal/Projection.lean) 把 A164 的费用条件改写成保留每一步的真实最优分组转移。[Locks.allPairs](research/paths/formal/Locks.lean) 证明第四段起从后组底盘首次至末次移动的整个区间，前组在所有盘面上均停在规定柱。通过逐模块复查及 137 项声明导出重放。

### A167. 五柱 10 至 120 盘的最短整路精确计数

**这是我的推断，不是文献里的原话。** [带标记递推](research/paths/next/count120.md)、[四柱插入权证明](research/paths/next/inner4.md)、[程序](research/paths/next/count120.py)和[整数表](research/paths/next/counts120.txt)。每次以第一组柱底动作为界，倒序读取归位段，期间插入的动作词一定遗漏归位柱。只需枚举至多三柱的连续标记词。合并四柱实际前缀图后，转移要么推进四柱盘面，要么消费一个不碰占用柱的标记。记录图读完时按四柱剩余后缀计费。各内部中点分别配对两半，外层按带标号中点将疏散数平方求和。

共 1126 种组长、111 个盘数，98 盘最短整路数 617 位，120 盘 531 位。旧表 356 类及 84、120 断点完全吻合。带标记表中 2416 项另用真实盘面乘积验证。已从本次计算的中间整数重新合成全表，逐字相同。未在 Lean 中验证大整数表，也没有独立复算每个非断点整路数。

### A168. 中点总判据、峰值区间和提前步数上界的 Lean 复核

**这是我的推断，不是文献里的原话。** [Classification.classify](research/paths/formal/Classification.lean) 合并空盘、短段和一般段，无需指定分段号。固定相异起终柱，取 $p\ge3$，$\ell\ge3$，记 $w_j(h)=s_j(h+1)-s_j(h)$。在 $N=s_p(\ell)+x$、$0\le x\le W=w_p(\ell)$ 上，令 $D=w_p(\ell-1)$，$L=\min(\lfloor W/2\rfloor,W-D)$。中点数在 $[L,W-L]$ 达到峰值，两侧依次严格递增和严格递减。五柱第七段恰在 92 至 112 盘有 96 个带标号中点。

[Profile](research/paths/formal/Profile.lean) 对每个组长取区间内的反射得到对称性。按第一组长度求和，相邻两项之差是后面各组在滑动窗口两端的系数差。对柱数归纳比较这两端，得到严格上升的终点 $L$。[Plateau](research/paths/formal/Plateau.lean) 证明窗口同时包含两个端点时才能把后面各组的所有独立选择计入。这样的窗口存在当且仅当 $\ell\ge p-3$。

[Early](research/paths/formal/Early.lean) 和 [Advance](research/paths/formal/Advance.lean) 从任一最短半程提取第一组最后一次动作之前的所有大盘动作。每一遗漏块均无法单独容纳起柱星形或一个用遍柱对的完整区间。依次对这些区间计数，得到[显式上界](research/paths/formal/README.md)，五柱 84 至 120 盘统一为 160。A165 的精确上限和 A167 的完整路径数仍依赖书面证明及有限计算。

[核验记录](research/paths/formal/verification.txt)由 [verify.py](research/paths/formal/verify.py) 从空的本地编译目录生成。43 个本地模块编译成功，Lean4Lean 逐模块合计检查 2016 个声明。选定 160 个声明通过公理依赖检查和导出后的内核重放。

### A169. 结构论文的统一写法与两个门槛

**这是我的推断，不是文献里的原话。** 2026 年 12 月 21 日将 A158 及后续成果整理为[中文论文](output/pdf/shortest-paths-zh.pdf)，[完整 LaTeX 源稿](research/paths/paper/shortest-paths-zh.tex)含两个外部精确距离公式及其来源、主定理的取等分析、原路径与全动路径的时间对应图、小盘数的反向拆塔证明和中点峰值区间。

第四段起的严格不等式只须检查含最大在外盘的那座初塔。若两端计步重合，则其底盘直达目标，余下奇数个完整区间各迫使该在外盘换侧一次，矛盾。第 7 节将任何处于两门槛严格中间的盘数分成前面各组和剩余四柱 7 至 9 盘，构造出盘 1（在四柱投影中编号）延迟一步的例子。这是已有结论的简化证明。

[例子程序](research/paths/paper/check_examples.py)对三个四柱例子逐步回放并在带标号状态图上作广度优先搜索，得到 25、33、41 步。五柱第七段逐项比较全部组长的费用取等集，98 盘和 120 盘有 96 与 6 个中点。两次 XeLaTeX 编译、PDF 内部链接、中文提取及 13 页渲染核对均通过。

## (b) 未证完或仅为猜测 · Open questions and evidence

### B1. Main problem and the stronger set conjecture

The literature and public projects checked on 13 December 2026 did not yield a verified general proof or counterexample for $p\ge5$. The residual range after A6 is $N>\binom{p+1}3$. A generalization of Bousch's Theorem 2.9 would be

$$
V_p^{\{a,b\}}(u)\ \ge\ \Psi_p\bigl(u^{-1}(a)\bigr)
\qquad\text{for every configuration }u.
$$

Taking $u=a^n$ and using A4 and A2 would settle the problem. **This step is unproved.** A4 by itself establishes no path lower bound. Failure of this stronger conjecture away from a tower need not disprove Frame–Stewart.

Notes §4 illustrates a real obstacle. For $p=5$ and $n=7$ the tower target equals 11. Split the disk set as $\{0,1,4\},\{2,5\},\{3,6\}$. The three set potentials are 3, 2 and 2. At level zero these are the cardinalities. At level one the weights are 1 for disk 0 and 2 otherwise, with cost 2. From level two on the raw sums are at most 7 and the cost is at least 12. Thus the sum can fall to 7, the trivial one-move bound. The calculation shows a loss in the proposed summation. It gives no shorter legal path. In Bousch's actual Lemma 2.8 the two-set target is tailored to the surrounding cuts, so requiring conservation of the entire tower potential would be stronger than the original argument.

### B2. Numerical evidence and missing material

| Check | Status on 13 December |
|---|---|
| [feasibility_of_constants.py](feasibility_of_constants.py) | Rerun unchanged. Its function named V computes $T_p$, using the recurrence formula. The first loop checks $p=4,\ldots,7$, $1\le n\le30$, $0\le L\le9$ on towers. The second loop uses hard-coded bounds for $L=0,\ldots,3$ at $p=4$ and $L=0,1,2$ at $p=5$. It reproduces the reported failures at 6 and 10. C1 below supplies an independent all-level argument. |
| Notes §§3 and 11 | The report records BFS tests through $(p,n)=(4,12),(5,11),(6,10),(7,9)$. These runs were not reproduced. The earlier table reports equality for 494 of 512 subsets at $(5,9)$, so a valid bound can be strict. The claim of verification through 30 must be restricted to tower arithmetic for the surviving script. |
| Notes §§11 and 13 | The examples at $(4,6),(5,10)$ are checked below. Extrapolation to $(6,15),(7,21)$ remains unverified here. Feasible paths upper-bound $V$, hence lower-bound the correction required for a potential. A plateau of sampled lower bounds cannot establish a supremum or convergence. |
| Files | The six appendix scripts generalize_p.py, path_A_distribution_potential.py, monotonisation_distribution.py, induction_skeleton.py, closing_the_gap.py and proving_lemma_F.py are absent, as is verify_highlevel.c. No old data or missing program has been reconstructed and presented as original. |

### B3. Corrections to the earlier literature survey

- **Evacuation precedents.** [Jörgensen, Definition 1 and the bifurcation theorem](https://arxiv.org/pdf/1204.4411v2#page=3) explicitly study distribution of a tower onto $m$ other pegs. With allowed support of size $m=p-r$ this is the full-tower analogue of vacating $r$ pegs including the source. Check the convention on mandatory occupancy before identifying variants. His subsequent tower-distribution argument does not justify replacing interleaved placements by consecutive complete towers. This affects Notes §§12.3 and 14.5.
- **Conditional results.** [Žerovnik (2016), Theorem 1](https://arxiv.org/pdf/1601.04298) needs the special-vertex hypothesis for general $p$. [Bae (2020), Theorem 4.1](https://arxiv.org/pdf/2007.08131) imposes a condition on the bottom disks in a demolishing sequence. Neither is being used as an unconditional theorem. A demolishing sequence may include the move of the largest disk, whereas $V_p(n)$ stops just before that move.
- **Version matters.** [Menon v2](https://arxiv.org/abs/2505.12941v2) is an early computational version. [Version 5, §§9–10](https://arxiv.org/html/2505.12941v5) claims an analytic result through $\binom{p+1}3$. C3 explains why its interval-counting proof needs repair. A6 is a separate proof of that range.
- **Scope.** [Qi (2025)](https://arxiv.org/abs/2511.07501) provides background. [Mehiri (2026 revision)](https://arxiv.org/abs/2510.22361v2) imposes parity constraints. Results for altered move graphs or restricted pegs cannot certify the unrestricted lower bound without a reduction. The broad claim in Notes §12.2 that Bousch's ideas were never extended overlooks Grosu's use of them in A5. No priority claim is made for the specific project potential.
- **Formula checks versus graph search.** [Yang & Xu (2004)](https://xbna.pku.edu.cn/CN/Y2004/V40/I1/99) derive a four-peg formula within Frame's algorithm. [Korf & Schultze (2005)](https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/material/ai-b06-korf-schultze-aaai2005.pdf) discuss large parallel breadth-first searches. The [companion code description for Batanjac & Vučković](https://huggingface.co/dejanb/tower-of-hanoi/blob/main/README.md?code=true) explicitly distinguishes recurrence tables up to 64 disks from much smaller graph searches. Only the public description was checked for this submitted work.
- **Formal developments.** The [Google DeepMind formal conjecture](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB2505.12941%C2%BB/FrameStewart/) gives a statement. A [13 December proposed split of H2](https://github.com/lefttosolve2/open-math-agents/pull/287307) separates five pegs with $N\ge21$ from higher peg counts above their respective thresholds. The split itself supplies no further lower bound on move counts.

### B4. 新增研究的审查边界

- A21 仍需每组非空，且至末盘首动时已用过该组可用的全部非源柱。若有一根柱始终未被下一组使用，上组盘可能一直停留在那里，不能把一次跨柱移动对应到缺失柱对。去掉这一假设的证明尚未完成。
- A19 有两套算法复核同一个有限引理。原实现枚举三柱区段的端点，见 [Python](research/covers/phase_bound.py)；[独立实现](research/check/verify-phases.mjs)按盘由大到小递推，见[推导](research/check/覆盖段有限引理的独立验证.md)和[输出](research/check/verify-phases.txt)。两者所需的上界 34、44、40 吻合，已重新运行并比对记录。两种计算仍依赖共同的数学分段，不能据此认定整份证明已形式化。[一次覆盖的纸笔替代](research/weighted/一覆盖的解析替代.md)是较早的备用草稿。A23 另给出一次和两次覆盖的统一纸笔推导，仍需对照审查。
- 上游 R1、H1 与本项目的新增稿件分别存放。新增部分的首要任务是复核 A19 的三柱分段和 A20 在 $r=6$ 的等号排除，核实是否存在已发表的同范围结果。

### B5. 五柱 36 盘文献复查（2026-12-16）

- [Hinz 与 Parisse，From Lucas to Frame and Stewart](https://www.tandfonline.com/doi/full/10.1080/00150517.2026.2671204)讨论五柱 20 盘的计算结果，并保留一般猜想。[Menon v5](https://arxiv.org/abs/2505.12941v5)的最优性主张止于 $\binom{p+1}3$。该文的论证问题见 C3。
- [Left to Solve](https://lefttosolve.com/p/wpc-frame-stewart-conjecture) 仍将 H1 列为已证明，H2 列为开放。检索上游合并请求时，[H2 的进一步拆分](https://github.com/lefttosolve2/open-math-agents/pull/287307)尚未合并。项目内的 21–35 盘推导仍需审查。本轮检索未找到可核实的五柱 36 盘最优性证明，无法据此认定优先权。
- [Bousch 2014](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/) 第 901 页定理 2.9 处理四柱终点空出两柱的路径，第 908 页推论 4.1 给出四柱整塔下界。[Grosu 预印本](https://arxiv.org/pdf/1508.04272)第 3 节的引理 12、16 另给出两端各限于两柱的下界，可用于 A26。两端支撑集相交时要检查每枚盘都曾移动。
- 五柱 36 盘的目标为 $V_5(35)=191$。更大的目标为 $V_5(n)\ge16n-369$，若成立则在 $34\le n\le55$ 与递推吻合。此处尚无一般证明。

### B6. 84 盘稿的审查范围

A57 仍以先前各稿中的路径引理为前提。整数核验未验证所有合法移动路径，也未形式化最小塔高分裂、换柱或非尾块观察的计数条件。尚未证明任意盘数的五柱最优性，尚未核实优先权。

### B7. 从切点不等式到五柱一般情形

A66 的后段并盘估计对每个斜率都成立，但没有证明每条路径都能找到满足充分条件的切点。A67 的分配上界在 46 盘以外可能损失。C12 的取等例表明，只利用新盘近似整塔的代价，某些参数已经没有提高空间。对于整塔 87 盘以上，尚未覆盖所有路径。

### B8. 一般斜率下的有界覆盖数

A80 只处理充分大的斜率指数，且以前面所有斜率的下界为条件。尚未取得可核验的有限起点。从零次到常数次覆盖，仍需另一个统一论证。

### B9. 渐近最优性与精确最优性

A85 至 A88 不依赖五柱有限盘数的下界，A89 以它们得到相对误差趋于零的证明稿。A89 的平移误差尚不足以推出逐盘相等。这一步没有证明。

### B10. 120 盘以后

A112 给出了全域斜率 64 的计算机辅助候选证明。斜率 128 尚缺对一般旧盘集和所有覆盖次数的排除。五柱任意盘数的精确等式仍未解决。

### B11. 2026 年 12 月 20 日的外部证明与审查范围

[agolkjaoi 的初版存档](https://doi.org/10.5281/zenodo.25256920)标注 2026 年 12 月 16 日发布。[Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000099&version=1) 于 12 月 19 日登记，采用 [941154e](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d)。[后续提交](https://github.com/agolkjaoi/frame-stewart-lean/compare/941154e5b43051f800da2db9b5345c36c0b02c5d...b9e78a11649fbbb41541add27ec144b9d1f06642)只修订了 README。另见 [Formal Conjectures 议题 10826](https://github.com/google-deepmind/formal-conjectures/issues/10826)与 [Left to Solve 移植请求](https://github.com/lefttosolve2/open-math-agents/pull/324545)。检索时这两项仍开放。移植文件不作为本次编译对象。

本次核验只涉及普通全连通、不同大小、单步移动一个顶盘、费用为一的整塔转移及原工程的全动路径定理。本仓库此前按覆盖次数推进的证明与外部证明独立。即使最终公式相同，旧稿中每个辅助引理的有效性仍需分开审查。作者优先权与期刊同行评审情况未核实。

### B12. 最优路径的结构

A123–A124 只将组内最大盘首动前的投影认作最短疏散。删去整组后余下的半程是否最短、各连续组是否必须在中点原样成塔、何时必经某个完整暂存塔，这一步没有证明。逐盘位置须独立研究。

### B13. 已缩小的一般结构问题

B12 中的四柱情形和 A125–A128 覆盖的情形已有解答。剩余的主要问题是 $p\ge5$、$\ell\ge4$ 且相邻判据的两边同时至少为三时，最短中点是否仍只能由连续盘组组成。这一步没有证明。根据[错位盘引理](research/paths/extra-disk.md)第 5 节，第一组若在中点仍分散，则至少一枚错位盘在下一组柱底首动时或此后曾位于自己的柱上，随后又离开。还需严格核对这种往返怎样计费。

### B14. 首个未被上述分组定理覆盖的五柱例子

A132 已补上 B13 的 $\ell=4$。五柱连续中点分类现覆盖 $10\le N\le37$，以及后续每个断点两侧各两盘。在 $\ell=5,\ N=38$，各组从 $(20,10,4)$ 起总共多三盘。A128 能去掉所有 $u_5\le22$ 的情形，只剩 $(23,10,4)$。这是上述充分条件的第一个缺口。这里“缺口”指尚不能排除其他中点，最短距离和连续分组的可达性都已知。一般 $\ell\ge5$ 时，若第一组错位，A128 所用额外盘不等式只给 $x+a\ge\lambda$，而上界可以达到 $3\lambda/2$ 或更高。尚未从这些界推出矛盾。

### B15. 下一分段的多次进出

A134 已解决 B14 中第一个缺口。若 $\lambda\ge16$，A134 的 $D_g\le\lambda/2-1$ 允许盘 $g$ 多次进出组柱。用一个较大的盘替它守住从入柱到离柱的间隔，需要控制所有替换盘的合计费用。这一步没有证明。

### B16. 把唯一在外盘插回整塔

**这是我的推断，不是文献里的原话。** 设 $B\le3\mu$，在 $E$ 首次只有一枚在外的段首 $t_j$ 记该盘为 $g$。令 $s=g-1$，此刻可先从 $Y$ 上移开其上的 $s$ 盘，让 $g$ 归位，再还原 $s$ 盘，成本 $2A+1$，其中 $A=\alpha_p(s+1)-1$。故 $2\mu-j\le2A+1$。考察它最后一次离开 $Y$ 时的位置，$s$ 盘全要避开该动作两端。若此时它们已在 $H$ 之后全动，可由全动下界和逐段活动数倒推，目标是排除所有 $\min(e,d)\le3$。还需统一数值估计并排查 $s$ 小的情况。

### B17. 任意柱数与五柱的余下分组

B14、B16 已由 A134、A139 解决。五柱 84 至 120 盘中，A150 尚余 $70\le u_5\le84,\ 21\le u_4\le23,\ 6\le u_3\le7$，对应 98 至 115 盘。首例是 $(70,21,6)$。未证的是任意同柱底最短路均无错位。五柱更高分段和六柱以上的一般情况仍未证明。

### B18. 任意柱数的中间分段

A152–A156 先处理了五至九柱。A158 进一步给出全部柱数、全部高段的统一证明。本条原有的中点连续性问题在研究稿中已解决。需要对新的归纳和起点修改独立复核，第三段的延迟分类见 A159。

### B19. 统一定理的形式化范围

A160 的截取与归纳缺口已由 A162 补齐。中点实现和五柱中点计数见 A163。全部组的停稳界、任意柱数的计数和最短性充要条件见 A164。第三段的延迟向量及路径数渐近尚未形式化。

### B20. 论文范围与待复核项

中文初稿尚未署名或投稿，未核实优先权。纸面证明和 Lean 的部分论证不同，尤其是第三段的计步。两类反例的推广写了数学证明，未在本次增加 Lean 声明。完整路径数与精确提前步数的计算仍按 A165、A167 的范围单独保留。

## (c) 已排除的思路 · Excluded arguments

### C1. A direct certificate against the distribution weights

For forbidden pegs $a,b$ define the raw oriented score

$$
Q_L(u;a,b)=\sum_{u(i)=a} w_L(i)
  +2^{L-1}\#\{i:u(i)=b,\ \nu_p(i)\ge L\}
\quad(L\ge1).
$$

At level zero only the unit charge on $a$ is needed here. The proposed bound maximizes $Q_L-C_L$ over levels and both orientations. The constants may depend on $p,L$ and must be independent of the number of disks.

**Project deduction from the configurations in Notes §11.2.** For $p=4$ and for $p=5$ no such constants can give a valid lower bound for all configurations while attaining $T_p(n)$ at every tower. The following proof needs no stored BFS results.

**Proof.** Use pegs 0 and 1 as the forbidden pair. Strings give the peg of each disk, smallest first. A pair $(i,x)$ means “move disk $i$ to peg $x$ from its current peg”. The two paths below were replayed. At each step, neither the source nor the destination occurs before position $i$ in the current string, and they are distinct. Updating that position gives the displayed endpoints.

~~~text
p=4   000100 → 333322
(0,2) (3,3) (1,1) (2,3) (1,3) (4,1) (0,3) (5,2) (4,2)

p=5   0000100000 → 4444422233
(0,2) (1,3) (4,4) (2,1) (3,4) (2,4) (5,1) (1,4)
(6,3) (0,4) (7,2) (6,2) (5,2) (8,1) (9,3) (8,3)
~~~

At $L=2$, the raw scores are 15 and 29. The paths cost 9 and 16, forcing $C_2\ge6$ and $C_2\ge13$, respectively. In particular, $c_4(2)=5$ and $c_5(2)=12$ overcharge by at least one. For the seed $D(m)$ in Notes §7.5 the top level is also 2 at these sizes. The subtraction is $R_p(m)=\Phi_p(m)-T_p(m)=(\Phi_p(m)-w(m)+1)/2$, equal to 5 and 12. Thus **$D(6)$ for four pegs and $D(10)$ for five pegs are false**. The five-peg claim would require a minimum of 17 moves for a configuration just evacuated in 16.

The following table closes the untested tail of the script. Each vector is ordered by $L=0,1,2,\ge3$.

| Tower | $T_p(n)$ | Tower slack $A_L(n)-T_p(n)$ | Necessary lower bounds on $C_L$ |
|---|---:|---|---|
| $p=4,\ n=6$ | 12 | $(-6,-1,5,5)$ | $(0,1,6,9)$ |
| $p=5,\ n=10$ | 19 | $(-9,0,12,12)$ | $(0,2,13,16)$ |

For $L=0$ use a one-disk tower. For $L=1$ use a tower with $p-2$ disks and cost $p-2$. For $L=2$ use the paths just given. For every $L\ge3$ use the tower of size $n+1$ in each row. Its largest level is 3, so $A_L(n+1)=\Phi_p(n+1)$. By A2, $C_L\ge A_L(n+1)-V_p(n+1)\ge\Phi_p(n+1)-T_p(n+1)$, giving $25-16=9$ and $39-23=16$. On a tower the orientation charging its occupied peg in full maximizes the raw score. In every column the required constant strictly exceeds the permitted slack. This proves the claim.

**Limits of the exclusion.** This eliminates these particular fixed weights and the induction using $D$ as stated. It leaves the set potential, different weights and potentials incorporating path history available. Dependence on $n$ alone does not invalidate induction. One would have to prove the inequalities comparing successive sizes. Defining the constants by the unknown optimum and then invoking their validity supplies no such proof.

### C2. Three empty pegs and the old H route

- Without a size restriction, even tightness does not force an extra move. For $p=5$, put two disks on $a$. The oriented score in Notes §7.3 before subtraction is $G=3$ and $R_5(2)=1$. The tower is tight, since $V_5(2)=2$. Two moves put the disks on distinct allowed pegs and leave a third allowed peg empty. Thus $W^a=V^{\{a,b\}}=\min_{c\notin\{a,b\}}V^{\{a,b,c\}}=2$. The unrestricted versions of E, F and H demanding 3 fail. A restriction $k\ge p-2$ excludes this example. The larger tight-state question is not resolved by it.
- The reduction from vacating $r$ pegs to using $p-r+2$ pegs in Notes §14.5 fails even from a tower. With five pegs and six disks, transfer the top three disks to an allowed peg in five moves, then transfer the remaining three to the other allowed peg using four pegs in five moves. Thus the three-empty cost is at most 10. The four-peg two-empty cost is $T_4(6)=12$ by Bousch and A2.
- The claim on PDF p. 23 that the induction lacks only H conflicts with §15 and C1. Proving even a suitably restricted H would leave $D(10)$ false.

### C3. Two warnings from the literature

**A charge requires a move that actually occurs.** In [Menon v5, §10.2, Definition 7 and Lemmas 15–16](https://arxiv.org/html/2505.12941v5#S10.SS2), the proposed second layer assumes enough intermediate events between successive permanent placements on one peg. Three such placements can be consecutive. Put the two smallest disks on distinct temporary pegs, put the third on the receiving peg, then immediately put the second and first on top. The interval before the third placement is empty. This can be the last three disks of a longer evacuation with an earlier stack left untouched. See the [R1 discussion](https://github.com/lefttosolve2/open-math-agents/pull/176021). This identifies a gap in the argument, irrespective of the independent result in A6.

**A seven-move cap fails already at the intended five-peg boundary.** [Bousch, Hinz, Klavžar, Parisse, Petr & Stockmeyer (2019), Proposition 1](https://users.fmf.uni-lj.si/klavzar/preprints/letter2DMAA.pdf) refute the per-disk power-of-two assumption in Demontis. In their second four-peg sequence $S_1S'_2S_3$, stop just before disk 11 moves. This evacuates ten disks from A, leaving A and B free, with move counts $(6,6,4,2,4,2,1,4,2,1)$ and total 32.

**Project deduction.** Add a fifth peg E. First move the smallest ten of twenty disks from A to E in 31 moves. Park four on a spare in 7, move six using four pegs in $5+7+5=17$, then restore the four in 7. Each disk of the first ten moves at most four times. In the four-peg transfer of six, the top three move twice by a five-move transfer, and the bottom three use the ordinary seven-move transfer. Leave E untouched and apply the preceding 32-move evacuation to the ten larger disks. The smaller tower stays on E, and the other four pegs implement exactly the cited path. This is a legal **63-move** evacuation of 20 disks. Both parts were replayed. The resulting counts are

$$
(a_1,a_2,a_3,a_4,a_5,a_6,a_7)=(3,6,0,9,0,2,0).
$$

Every disk moves at most six times. Thus one cannot deduce $n\le\binom63-1=19$ from a seven-move cap. This witness attains the desired FS cost. It does not establish its minimality.

### C4. 逆投影中的柱底未必是原来的柱底

早期论证从反向投影里某柱 $w$ 的一步盘 $t_w$ 是柱底，推断一枚没参加投影的盘 $e$ 在 $H$ 时位于 $t_w$ 上方。删盘可以删掉更大的底盘，故这个推理无效，相关步骤已从稿件中删除。A16 改为把跨柱移动对应到下一组前段未使用的无序对。A9 的原始特例中三根柱的底盘由正向路径本身确定，故没有这一问题。

### C5. 三柱区段内的五枚动盘不一定是最小五枚

七次步数限制可以保证一个三柱区段里至多有五枚不同的盘动过，但它们的相对编号未必为 $1,\ldots,5$。例如前五盘在同一柱上不动时，第六盘仍可在另两柱间移动。探索程序 [segments.py](research/covers/segments.py) 不含这种转移，不用作证明。修订的 [phase_bound.py](research/covers/phase_bound.py) 增加了跨过静止盘的分支，三块结束后的向量数从 207142 变为 257548，尾段最多用两柱时 $8r-L$ 的枚举上界从 37 变为 40。对应的论证只需要这个上界不超过 42。

### C6. 第三个相邻盘数的常数修正与五柱复核

在 A18 非满额分支，$k_3=1$ 时的前段余量是 $1-(4-9+1)=5$，旧稿误作 4。由于另有 $B_q\ge1$，这两项已直接违反 $R\le5$。已同步修正分稿。五柱稿的反向投影限于 $C\ge H$，始终停在 $w$ 的盘要考察的是 $C_i$ 之后、$R$ 之前能否到达 $x$。两套有限计算复跑与原记录一致。

### C7. 直接扩大三柱分段枚举的限制

把 A19 的 JavaScript 递推改为单盘至多 15 步后，三次覆盖的试算触及 Map 条目上限，未得到完整表。另一个按区段端点的试算完成了前三次覆盖，在第四次覆盖达到设定的状态数上限。均未把未完成的枚举当成下界。A27 采用虚拟小盘塔，A28 只枚举有序落位失败的整数序列。

### C8. 零覆盖分支的常数

在 A29 的零覆盖分支，不能把 $V_5(i+d)\ge4(i+d)-21$ 中补盘的收益 $4d-(2^d-1)$ 直接加在较高的 $2i-3$ 基线上。前者还含有 $2i-18$ 的差额。修订后同一项从头到尾使用 $2(i+d)-3$，正反两面各只提高 $2d-(2^d-1)$。两批各四盘时另外使用一堆的静止盘阻挡另一堆的论证。

### C9. 仅靠十五步上限不能统一提高两次覆盖的插盘界

见[两次覆盖的盘数上限及紧例](research/next/two-capacity.md)第 5 节。四段三柱整塔转移依次搬动最小三枚、接着四枚、最小三枚、最大四枚，共 $7+15+7+15=44$ 步，$r=11,\ b=2$，每枚至多动八步，$\Delta_{16}=28$。因此统一把此差额改成 29 的路线不可行。仍可利用短块和旧盘的额外限制。

### C10. 块内增加观察时不能沿用完整覆盖的静止条件

在同一块的第一、三步观察，两点之间只用到三根外柱。除固定位 $x$ 外，本块未用柱 $w$ 上的盘也可能静止。把它仍当成完整覆盖，或不允许某枚盘从 $H$ 起静止在首块未用柱上，都会错误排除真实轨迹。按这个错误限制做出的三次覆盖无盘数上限估计已弃用。A43 只在覆盖边界观察，不使用这一额外限制。

### C11. 不能把同一斜率外推到 85 盘的等式

在整塔 85 盘，A57 的全局直线只给出 2879，递推构造给出 2943。旧的线性下界差了 64 步。只增加旧权重的核验范围无法消除这个差额。

### C12. 单独提高新盘下界在若干大覆盖数处受阻

这是我的推断，不是文献里的原话。详见[构造](research/next64/high-obstruction.md)。

#### 1. 可取等的下界

四柱为 $A,B,y,z$，新盘从 $A$ 的 $r$ 盘整塔疏散到 $y,z$，长度为 $L$。每盘最多移动 63 次，相邻步的无序柱对不同，最大盘只动一次，末步从 $A,B$ 之一进入允许柱。取两根允许柱中较早的末用时刻 $T$。从头累积新盘动作所用的柱，计到 $T$ 当步为止。每次四根柱都已出现就计一次覆盖，并以刚完成的这一步重新开始累积。记次数为 $b$，令
$$
\Delta=L-64r+1344 .
$$
给定 $b$ 并允许 $r$ 变化，在上述限制下有下列**精确最小值**。

| 覆盖次数 $b$ | $\min\Delta$ | 取等盘数 $r$ |
|---|---:|---:|
| $18,22,26,30$ | $182-5b$ | 26 |
| $32,34,\ldots,62$ 中的偶数 | $62-b$ | 27 |

下界由[插入虚拟盘](research/next64/五柱85盘.md)第 3 节分别取 $d=3,1$ 得到。以下给出取等路径。因此在 $b=18,30,36$ 时，单靠表前的条件最多分别保证 $\Delta\ge92,32,26$。若旧盘估计需要更大的数字，须增强旧盘下界，或再用两类盘相互制约的信息。这里没有得到五柱最优性的反例。

#### 2. 两组构造

柱号按 $A,B,y,z$ 顺序取 $0,1,2,3$，盘从小到大编号。先将最小 $r-6$ 枚由 $A$ 整塔移至 $y$。再将最大六枚在 $A,B,z$ 三柱上由 $A$ 整塔移至 $z$，费用为 63。第一部分的末步正是 $T$。

第一部分用如下递归。把 $n$ 盘从 $a$ 移到 $b'$ 时，取这两根以外编号较小的一根为暂存柱 $c$。先把最小 $n-v$ 枚递归移至 $c$，再在另外三根上转移余下的 $v$ 枚，最后递归把暂存盘移到 $b'$。所有三柱整塔转移均用标准的 $2^v-1$ 步递归。下列分支中所称第几次调用按实际执行顺序计算。

* 当 $r=26$，高度 $20,14$ 分别取 $v=6,5$。高度 9 共出现四次，前 $t$ 次取 $v=5$，余下取 $v=4$，其中 $0\le t\le3$。高度 $4,5,2$ 分别取 $v=4,3,2$。每改变一次高度 9 的选择，其费用由 $15+2(7+2\cdot3)=41$ 增到 $31+2\cdot15=61$。故 $L=352+20t$。逐步核验给出 $b=30-4t$，单盘最多移动 $32+8t$ 次。
* 当 $r=27$，高度 $21,15,10,6$ 分别取 $v=6,5,4,3$。高度 3 共出现十六次，前 $t$ 次取 $v=3$，余下取 $v=2$，其中 $0\le t\le15$。高度 1 取 $v=1$。每改变一次高度 3 的选择，其费用由 5 增到 7。故 $L=384+2t$。逐步核验给出 $b=62-2t$，单盘最多移动 $32+2t$ 次。

#### 3. 独立复核

在仓库根目录运行 [核验程序](research/next64/check_high_examples.py) 即可。程序只用 Python 标准库，依次重放每一步，检查移动盘确在起柱且两端没有更小盘，核对终点、移动次数及相邻柱对，再直接按第 1 节统计覆盖。

### C13. 八次覆盖时分别套用两种插入的限制

只按连续块节省和启动间隔检验，截断长度为 $(4,4,32,40,15,3,2,2,3,40)$ 的范围仍差 8 步。这里 40 兼指更长的块。这是下界估计的缺口，未找到对应反例路径。A108 按六盘即时位置保留多种分配，A109 才收掉这一档。

### C14. 只取前 31 个区间的局限

A120 中若对 $b\ge30$ 只取 $F_{31}$ 和 $I(0,r,0)$，则 $r=32,\ldots,38$ 仍分别缺 $33,65,97,129,94,62,30$ 步。它们是估计差额，不能视为存在可行路径。第 4 节用永久底段及未来来访的约束补足了这七项。

### C15. 不把旧版的说明顺序当作 Lean 的依赖顺序

[Palomar 审查记录](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000099-v1.json)提示初版 README 的同盘数说明与主证明顺序不同。若先假设整塔最优再反推同盘数公式，就不能用这个公式证回整塔最优。核验时沿源码的增盘构造追踪到全动路径下界，不需假定整塔最优。若另行独立证明截取不等式，同盘数比较也成立，见 A121 整塔稿第 8 节。

### C16. 不能从柱底表直接推断每组的盘都连续

四柱四盘，$S$ 去 $T$，辅助柱为 $X,Y$。依次走 $1:S\to T,\ 2:S\to X,\ 3:S\to Y,\ 1:T\to Y$，再移动盘 4 并按交换 $S,T$ 的逆序收回，共九步。柱底为 2、3，但盘 1 在盘 3 上。不存在最小两盘的完整暂存塔。非连续堆叠的现象见 [Jörgensen 的例子](https://arxiv.org/pdf/1204.4411v2#page=5)。

### C17. 一个递推键不等于一条反例路径

97 盘参数上限下，按宽度四合并时末轮还剩一个状态。它仅满足放宽后的必要条件。把合并宽度缩至一，按同一组数学不等式重新计算，末轮归零。不能把宽松合并后的存活状态当作可实现的最短路。

### C18. 倒放大盘时必须核对大小关系

只删除切口时在外的 $h$ 枚，就可能留下比它们小的盘。这些小盘可使用在外盘所在的柱，不能据其动作断言在外盘挡住了某一对柱。A157 统一删去前 $g$ 枚，再对确实较大的盘使用柱对定理。同一初柱也可能有多枚盘先后一步直达目标柱，只有把先到者以后必须让位的步数计进来，才能按初柱数限制总节省。

## (d) 下一步计划 · Next step

### D1. One target with a four-move gap (historical, settled in A11)

**Recommendation, project deduction.** Start with $V_5(20)\ge63$, equivalently $d_5(21)\ge127$. The counts $N$ and $n=N-1$ must be kept separate.

| Full transfer $N$ | Evacuation $n$ | $\Phi_5(N)$ | $T_5(n)$ | Status |
|---:|---:|---:|---:|---|
| 20 | 19 | 111 | 55 | Published computation and A6 |
| 21 | 20 | 127 | 63 | A6 alone gives 59. See A11 for the project's lower bound of 63. |
| 35 | 34 | 351 | 175 | See the computer-assisted argument in A19–A20. |

An evacuation in at most 62 moves would have **every disk moving at most seven times**. Otherwise delete one disk moving at least eight times. The remaining 19 disks need at least 55 moves by A3 and the published 20-disk transfer. The original path would have cost at least 63. This restriction does not assume the Lean result.

For a candidate path under that cap write

$$
\delta=21-(3a_1+2a_2+a_3),\qquad E=a_5+2a_6+3a_7 .
$$

By A6, $\delta=2(3-a_1)+(6-a_2)+(9-a_1-a_2-a_3)\ge0$. Counting four moves per disk and adjusting for the actual costs gives the exact identity

$$
\sum_i m_i=80-(3a_1+2a_2+a_3)+E=59+\delta+E .
$$

Hence a counterexample requires $\delta+E\le3$. The 63-move construction has $\delta=0$, $E=4$. It is a useful test of any proposed inequality.

### D2. First lemma to attempt (historical, settled in A9)

> In a five-peg evacuation of 20 disks with every $m_i\le7$, suppose $(a_1,a_2,a_3)=(3,6,0)$. Must $a_5+2a_6+3a_7\ge4$?

This is exactly the $\delta=0$ case. It permits the construction in C3. The following structure gives a starting point.

1. Keep just the nine disks moving once or twice. Their projection is a 15-move evacuation, optimal by A3. The three one-move disks become permanent bottoms on the three allowed pegs. Put those pegs in order $x,y,z$ of bottom placement and call the other forbidden peg $b$.
2. All six unordered pairs of nonsource pegs must occur once among the two-move disks, by A6. Their orientations are forced. The three pairs containing $b$ start there. Between two allowed pegs the temporary peg must receive its permanent bottom later than the final peg. Indeed, the temporary peg was empty on the disk's first move and must be vacated before its permanent bottom arrives. Its final peg already has its permanent bottom on arrival. Hence the other three directions are $y\to x$, $z\to x$, $z\to y$.
3. Analyze how the eleven deleted disks can move between these fifteen events. Retain their relative sizes, the occupied pegs and how many moves remain for each disk. The missing step is a bound showing that these eleven cost at least $11\cdot4+4=48$ in total, even when their moves interleave the projected events. A proof may not assume the eleven form a single consecutive block of sizes.

**Stopping criterion.** A proof of this lemma would remove only $\delta=0$. Record it before considering $\delta=1,2,3$, which require $E\ge3,2,1$ respectively. A counterexample under the stated cap would already give a shorter transfer via A2. Save its full path for replay.

**Longer horizon.** For $20\le n\le34$, the FS evacuation target is $8n-97$. A useful single formulation through this range is $\sum_i(8-m_i)_+\le97$, where $x_+=\max(x,0)$. It implies the linear lower bound since $8n-\sum_i m_i\le\sum_i(8-m_i)_+$. Conversely, if that lower bound holds for every smaller size through 34 as well, project onto the disks moving fewer than eight times to obtain the positive-part bound. For $n\le19$ the linear bound already follows from A6. This identifies the weighted quantity to control, while C3 rules out a simple count of disks moving at most seven times.

If the projection method loses too much information, revisit Notes §5 path B with Bousch §5 and Grosu's endpoint lemmas. First show why one peg is genuinely unavailable throughout the chosen interval for the retained disks. A peg occupied at one instant alone does not justify charging a four-peg distance for the whole interval.

### D3. 2026-12-14（UTC）推进方向

1. 令 $N_p=\binom{p+1}3$，尝试按 $p$ 归纳证明 $V_p(N_p)\ge4N_p-p^2+8$。A6 的余量分解把它分为恰有 $p-2$ 或 $p-3$ 枚一次盘两类。四柱基例由 Bousch 给出。此处 $N_p$ 是疏散盘数。
2. 五柱再增一盘的目标为 $V_5(21)=71$。在至多 70 步的反例中，A11 迫使每盘至多动七次。寻找中间时刻使得后段移动至多三次的旧小盘同时齐聚一柱，则倒放它们并用 A6，可把后段代价推至斜率 4。若不能齐聚，需单独处理移动时序，并核算额外开销。

### D4. 2026-12-14（UTC）A15 之后

- 争取对 $n\ge N_p+1$ 把 A15 再提高四步。反例只允许 A15 的全部不等式合计松弛至多 3。
- 在五柱下按 A15 的第一根柱固定时刻切开。剩下 $r$ 枚未首动大盘只能做四柱疏散。检查其动作是否迫使旧盘反向形成疏散，研究覆盖全部四柱的时间段。探索脚本 [segments.py](research/covers/segments.py) 只模拟必要条件，未把它的输出当作定理。

### D5. 2026-12-14 早期计划

1. 优先审读[五柱合并稿](research/五柱汉诺塔-至35盘的最优性证明.md)。检查第一部分第 4 节对跨过静止盘的转移是否给出所有原路径的下界，再对照第二部分第 5、6 节复算 $36=16+18+2$ 时的冲突。在 Lean 中复现前，保留“计算机辅助研究稿”的标记。
2. 对一般柱数，按 A21 取首个未触及全部柱的组。若 $j\ge4$ 且有一柱未用，A6 降一柱给该组前段至少 $2j-1$ 步的额外余量。要估计上一组静止在未用柱上的盘最多损失多少，并避免与已扣的柱对重复。先处理单个未用柱，再处理连续缺柱及空组。
3. 具体检验点为六柱整塔 $N=39$ 和五柱整塔 $N=36$。六柱 $N=38$ 已属 A18 的范围。五柱 $N=36$ 在 A20 下的下界为 367，分割算法上界为 383，差 16 步。

### D6. 六柱 39 盘之后

A22 已给出六柱 39 盘的纸笔推导。继续检查 $R\le9$，即 $n\ge N_p+4$ 时的反例。此时第 5 组也可能漏用柱，或第 3 组只有一枚且其他组余量未用尽。应将局部估计与未使用柱对的数量合并，避免把一根柱上的直达盘计费两次。独立审阅时先看 A22 第 5 节用等号迫使永久齐聚的步骤。

### D7. 六柱 41 盘与相邻组的缺失柱对（早期目标，现见 A25）

六柱 41 盘由 A24 得到 $V_6(40)\ge150$，所以 $301\le d_6(41)\le305$。上界来自 A1，对应 $V_6(40)\le152$。下一步希望对 $p\ge5,n\ge N_p+5$ 证明 $V_p(n)\ge6n-p^2-2N_p+18$。最短反例满足 A24 的 $S\ge6,\Gamma\le11$。先检查首次可能出现的空末组和第 6 组缺柱，再核对不同组共用同一缺失柱对时能否只计一次。此处记录 A25 之前的范围。

### D8. 六柱 42 盘和两处同时缺柱

先独立复核 A25 第 3.2 节对异常第 4 组的两种处理，以及第 4.3 节中 $T$ 的选取和式 (8)。若采用 A25，六柱 42 盘有 $V_6(41)\ge158$，故 $317\le d_6(42)\le321$，上界由 A1 得到。还差四步。

一般目标为在 $p\ge5,n\ge N_p+6$ 时证明 $V_p(n)\ge6n-p^2-2N_p+20$。反例预算将变为 $S\ge7,\Gamma\le13$。第 3 组只含一盘与第 4 组漏一柱可以同时出现，两项合计至少 $5+7=12$。此时不能套用 A25 第 3 节对下一组用柱齐全的假设。先单独研究这两组的后段直达盘和第 5 组能暂留的盘数，再检查第 4 组只启动一枚和第 7 组漏一柱的情形。这一步没有证明。

### D9. 回到五柱的第一个新盘数（2026-12-16）

先按 A26 划分覆盖数。对 $b\le2$ 单独利用三柱拼接和旧盘的正反向疏散。对 $b\ge3$，检查 $r=14$ 时 $64\le L\le67$ 能否迫使足够多的完整覆盖段，并研究各割点在 $x$ 上旧盘的逆向一步、两步容量。

### D10. 有序到达与继续延伸斜率 16

A27 之后，尝试在 $b$ 较大时直接证明 $Q\ge8k-97$。只保留旧盘中后段走至多七步者，按从大到小依次选择它们抵达 $x$ 的时刻。若全部选出，就能在各自选定时刻冻结它们，倒放至 $H$。困难在于较小盘可能提前到达又离开，无法按大小选出。较小的 $b$ 则用虚拟小盘塔补偿。

### D11. 五柱整塔 41 盘

A29 后，$n=40$ 的四柱拆分构造给总疏散费 $111+160=271$，即整塔 543 步。继续按 A29 的覆盖数核对。优先改进一至两次覆盖时切点外盘的费用及可节省的虚拟转移。长期目标是 $34\le n\le55$ 的整段等号，尚未证明。

### D12. 低覆盖分支的剩余范围

A31 已将斜率 16 的问题限制到 $b\le2$。对零次覆盖，比较第一批首动切点前后两组静止盘的大小。一次覆盖要判断最多能有几枚新盘，尤其是 $r=8,9$。两次覆盖中研究相邻两段能否同时存在相反方向的直达盘，并使用切点的有理权重。

### D13. 尝试排除最后的两次覆盖

按 A35，只需在 $b=2$ 时去掉 $n\le42$。在中间块与最后一块的第三次新盘动作处加入观察切点。外柱中有一根由下一步强制腾空，可限制前后直达盘。短块改用 A34。若能够对任意两次覆盖证明 $Q+L-16r+160\ge8\min(k,34)-97$，则斜率 16 下界闭合，可检验整塔 56 盘。

### D14. 五柱整塔 57 盘与斜率 32

A36 给 $V_5(n)\ge16n-369$。下一目标是 $V_5(n)\ge32n-1249$，在 $n=55$ 两条线相交，$n=56$ 的目标为 543 步，即整塔 57 盘 1087 步。若有最少盘数反例，每盘至多动 31 步。$n=56$ 时 $k=55-r$，用 $P\ge16k-368$ 后只需 $Q+L\ge31+16r$。考虑 $V_4(r)\ge32r-480$、在前缀复用 A31 权重，并检查 $k$ 接近 35 时旧盘是否能集中倒放。

### D15. 研究更长的五柱路径

A39 之后，零次和一次覆盖的稿件适用至 $n=62$，两次覆盖与三至九次覆盖适用至 $n=61$。优先加强 $b\ge10$ 情形。若固定总费用后仍有旧盘留在外柱，在前缀末端切开，每个后继切点都要另付腾空费。另一方案是在各子区间递归取最小塔高，再为每个区间选择权重。

### D16. 整塔 64 盘起的剩余条件

A44 已将候选证明写到整塔 $N=63$，下一盘对应 $V_5(63)\ge767$。零覆盖已在 A41 单独得到统一界。一次覆盖尝试用中间块的连续动作倒推。两次和三次覆盖需要继续精化 $r=14,15$ 的旧盘限制。四至九次覆盖考虑子区间塔高和多种插盘费用的加权组合。十次及以上覆盖已经处理到 $n=64$。

### D17. 整塔 66 盘和斜率 32 的统一界

A51 把五柱候选证明范围延伸到整塔 65 盘。对于 $V_5(n)\ge32n-1249$ 的最少盘数反例，零、一次和至少八次覆盖已不需要盘数上限。两次覆盖已核到 $n=66$。优先加强三至七次覆盖，特别是 $r=13$ 到 $17$ 时长度不同的块如何共享直达数与虚拟盘的节省。

### D18. 从 68 盘到 84 盘

A55 的合并核验通过。下一步针对三次覆盖、尾块仍有盘启动、$14\le r\le16$ 的六组参数，结合两端三柱长度与旧盘的观察计数。整塔 68 盘的目标是 $V_5(67)\ge895$，即至少 1791 步。

### D19. 核查合并稿与整塔 85 盘

先独立复查 A57 依赖的分支，尤其是首个永久底盘切分、观察时刻的静止条件、三柱换名和末段截断。再试证 $V_5(n)\ge64n-3905$。最少反例中每盘至多走 63 步，新目标与 A57 的下界在 $n=83$ 衔接。第一处需补足的是 $V_5(84)\ge1471$。

### D20. 整塔 86 至 120 盘

A61 从旧盘群中按虚拟盘数选取至多 $56+d$ 枚，得到整塔 85 盘的候选证明。一般地，若只考虑 $n\le m$，用 $K=\min(83,m-28+d)$。优先把零次、一次和次数多的覆盖分支分别统一，再研究中间段的外柱移动下界。

### D21. 整塔 87 盘起

对斜率 64，A63、A64 排除了盘数不限的一次、零次覆盖。A65 核到疏散 91 盘的两次覆盖。A68 用 31 步轨迹和第 30 个覆盖切点合并高覆盖数分支。继续研究旧盘的同时停留与进出顺序，争取脱离逐个最小塔高分支的枚举。

### D22. 从 90 盘继续

计算机辅助候选证明 A78 达到 89 盘。现有分支中，七、八次覆盖的上限最先到达。将 A77 的永久底段与 A74 的短块划分合并，再单独复核任意斜率的归纳。

### D23. 从 93 盘继续

A84 的共同上限受两次覆盖、三至四次和五至六次覆盖约束。逐项改进，另外用不依赖五柱最优性的全动路径下界研究一般情形。

### D24. 从最终递推回到全部盘数

A92 的候选证明只控制充分大的盘数，A93 把五柱精确问题归结为一个二进有理数是否为零。继续研究直接排除有限斜率反例的办法。

### D25. 从整塔 95 盘继续

A99 的分支中，三四次覆盖最先遇到限制。尝试将两次覆盖的逐步预算推广到更多区间，并在不限制总盘数时取不超过 83 枚旧盘。

### D26. 斜率 64 尚余的中间分支

A63–A64、A100、A102、A101 已在最少盘数反例的假设下排除 $b\le4$ 或 $b\ge16$。集中检查 $5\le b\le15$，每个分支用至多 83 枚旧盘。

### D27. 从 97 盘继续

A105 给出至 96 盘的合并稿。结合 A104，余下需要核对的是七至十五次覆盖。继续研究按入柱顺序截断路径的办法，目标为一般斜率。

### D28. 下一斜率及一般情形

A112 的最后一段是 84 至 120 盘。下一条疏散线为 $128n-11521$。继续并行研究整数覆盖计数和一般斜率的递推，特别核对如何给充分大斜率一个明确起点。

### D29. 将一般归纳和有限计算接上

A116 只需对指数 $a=6,\ldots,255$ 分别建立从 $2^a$ 到 $2^{a+1}$ 的全域下界，再用一般归纳。另一条路线是证明所有整塔至 3,101,560 盘的精确性。优先缩小第 2 节的 $M$ 与第 3 节的重排误差，并从 121 盘的最小反例继续。

### D30. 新斜率与有限归约

A120 把第一个待证盘数移到 122。先对 $V_5(121)\ge3967$ 逐项检查一次覆盖的上限和区间分拆，再考虑用同一参数递推涵盖到 165 盘。一般情形仍需缩小 A116 的充分上限或补齐其有限前提。

### D31. 本次工作止于验证

五柱任意盘数已经由 A121 所核验的外部定理覆盖。D30 是此前独立路线的历史计划。本次没有把外部证明归入本项目原创成果，也没有继续逐盘攻关。

### D32. 从精确距离转向所有最优路径

先核对哪些中点、暂存和计数结果已有文献，再研究 A123 余下全动路径的取等条件。优先判断 A124 的柱底表何时已决定全部中点盘位。[截取和稳定性](research/paths/stability.md)附[独立检查程序](research/paths/check_stability.py)。

### D33. 继续追踪较高分段的错位盘

先从五柱 38 盘组长 $(23,10,4)$ 入手。在盘 33 首动时，按是否已在第一组柱上分开计费。A132 的倒放方法对三步以内的盘有容量界；在下一段，需控制四到七步盘的总贡献及它们离开第一组柱的时间。另一条路线是用[两端空柱下界](research/paths/chain/禁用柱对与两端空柱.md)给下一组插入多枚虚拟盘，须保证这些盘相互之间也不阻挡。上述推广均未完成。最新结果与文献对照见[最优路径结构总览](research/paths/README.md)。

### D34. 从盖满全部柱的区间继续推进

在每个切口同时使用停在组柱上的盘倒放所得的下界，以及全动路径在较低一级的支持线。比较多次进出组柱与一直留在外柱的费用，检验是否能不再依赖偏移上界。

### D35. 从五柱 98 盘的唯一剩余组长开始

先取 $(70,21,6)$，把 A146 的最大在外盘与同时在外峰值约束纳入 A150 的三十一段状态，检验何种轨迹仍能满足全部条件。再研究 A150 的最后大盘归位距离差能否不用小图广搜而统一估计。

### D36. 加强全柱对区间的计费

在第一组启动时利用较小盘数的中点分类，研究前 $G(H)$ 枚是否来自同柱。再从 $H$ 逐段倒推，比较补成第一组整塔所需的步数与全柱对区间中必付的费用。

### D37. 比较首次入柱前后及倒退各切口的费用

把 A157 与盘 $g$ 首次进入 $Y$ 前一刻全体较小盘都在外这一事实结合，分别考察早于和晚于首个用遍区间的情形。较高分段则在倒推的每一层使用全动下界，寻找不依赖固定柱数的截止条件。

### D38. 从必要性转向可达性与时序

D35–D37 关于 98 盘与一般分组的数学问题已由 A152 至 A159 解决。下一步核验给定长度与柱排列后如何构造真实路径，及各组底盘首动前在原动作表中禁止哪些交织。

### D39. 复算非断点的完整路径数，形式化精确的提前步数

D38 的构造、交织判据及一般停稳时序已有 Lean 证明。优先对 98 盘 16 种组长另写一套计数程序，逐个比较指定中点的疏散数，避免两种算法共用带标记表。将遗漏块的充分性构造、四柱前缀有限图及其认证接入 Lean，使 120 盘的精确上限 18 也能由内核重放。整理可独立审读的论文稿，继续核查优先权。

### D40. 结构论文的下一轮复审

请独立读者对照第 4 至 5 节的原时刻、投影与费用计算，复审第三段的一步插入和第 7 节的构造。进一步核查文献重合，确定署名和目标期刊后再按投稿规范整理。完整路径计数沿 D39 另行推进。
