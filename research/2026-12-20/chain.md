# 从局部区间到整条链：怎样把每盘的权重翻倍

本文按 agolkjaoi 的 [HanoiIntervalBag](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L1-L298)、[HanoiIntervalChain](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L1-L213) 作中文数学还原，固定版本为 [b9e78a1](https://github.com/agolkjaoi/frame-stewart-lean/commit/b9e78a11649fbbb41541add27ec144b9d1f06642)。这里把若干 Lean 分支合并，给出可用纸笔检查的证明。有关静止盘的直接论证及文末有限核查是我的推断，不是文献里的原话。编译和公理核验需另行检查。

**问题。** 已知每枚盘都移动过的路径在权重 $v=2^t$ 下满足长度下界。删去最小盘，怎样使“减少的词长加上减少的常数”至少等于 $2v$？一枚盘可能只动一步，所以单看减少的词长不够。我们给若干连续的区间各附一个常数，拼接时扣除公共柱集的一项。每次遇到障碍，就把一个区间换成宽度更小的区间，保持总常数不增。末尾的单步引理是整条归纳所需的结论。

<a id="old"></a>

## 1. 上一层下界和两个方向的局部估计

沿用[投影与窗口](window.md)的记号。$p$ 根柱的集合为 $\mathcal P$。请求词 $W$ 是由柱集组成的有限序列，真实动作的字母为该步用到的两根柱。$W$ 在 $S$ 内指每个字母都是 $S$ 的子集。$\overleftarrow W$ 表示倒序，$\varepsilon$ 表示空词。一个全动路径指每枚盘至少移动一次的合法路径，起讫配置不限。

本章固定 $t$，在 $\mathrm{Limit},\mathrm{Bill},\mathrm{Zone}$ 等记号中省略下标 $t$。写 $K_t(s)$ 为源码的 `cap t s`。递推和本章的归纳假设分别为
$$
\begin{aligned}
 K_0(s)&=K_t(0)=0,\\
 K_{t+1}(s+1)&=K_{t+1}(s)+2K_t(s+1)+s,\\
 \mathrm{Old}(t,p):\quad vn&\le m+K_t(s)
 \quad\text{对所有 }s\text{ 柱 }n\text{ 盘的全动路径，}0\le s\le p,\quad m=\text{移动总数}.
\end{aligned}
$$
由递推，$K_t(1)=0$，且 $K_t(s)$ 非负并随 $s$ 不减。

$\mathrm{Limit}(D,W;b)$ 的意思是先任取在 $D$ 内的预备词 $P$，再取 $PW$ 的任意保序子序列。如果该子序列是一条 $n$ 盘全动路径的动作词，且路径长 $m$，则 $vn\le m+b$。预备词中被选中的动作同样计入 $m$。$b$ 取整数。以下两条界作用相反。

1. 若 $D\subseteq S\ne\varnothing$，$W$ 在 $S$ 内，且 $\mathrm{Old}(t,p)$ 成立，则有 $\mathrm{Limit}(D,W;K_t(|S|))$。因为每枚盘都移动过，它的初始柱是该盘第一次移动的出发柱，此后的每一落点也在 $S$ 中。把 $S$ 双射到 $|S|$ 个柱名便可使用旧下界。这是[局部起始界](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L393-L417)与 [limit_here](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L75-L92)。
2. 反过来，只要 $\mathrm{Limit}(D,W;b)$ 成立，就有 $b\ge K_t(|D|)$。用[供给引理](towers.md#supply)，取 $|D|$ 柱上的一条 $n$ 盘全动路径，其长度 $m$ 满足 $m+K_t(|D|)\le vn$。把柱名换到 $D$ 中，令预备词恰为其动作词，只选这个前缀，完全不用 $W$。由局部界得 $vn\le m+b$，相减即得。空集时可用零盘空路径。这里用到的见证只依赖构造，独立于待证的翻倍结论。见 [supply](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L74-L102)、[absorbed](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L419-L438) 和 [limit_full](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L94-L100)。特别地 $b\ge0$，单取零盘空路径也足够推出这一点。

## 2. 区间、接口和链

把 $S\subseteq\mathcal P$ 看作一个区间可用的柱集，称 $s=|S|$ 为宽度。$L,R\subseteq S$ 是左右接口，即拼接时约定与相邻区间共用的柱集。它们不必等于相邻两区间可用柱集的整个交集。约定
$$
 \ell(S)=K_t(s),\qquad \lambda(S)=K_{t+1}(s),\qquad
 c(S,u)=\lambda(S)-2\ell(S)+u,\qquad k(S)=3^s .
$$
对应源码的 `low`、`link`、`costOf`、`rankOf`。$u$ 与费用 $c$ 均在整数中计算，秩 $k$ 为自然数。

回顾 $\mathrm{Bill}(L,R;A,C;u)$ 表示存在 $a,b$ 使
$$
 \mathrm{Limit}(L,A;a),\qquad \mathrm{Limit}(R,\overleftarrow C;b),\qquad a+b\le u.
$$
$\mathrm{Pin}(S,L,A)$ 表示存在 $x\in S\setminus L$ 在 $A$ 中没有出现。区间条件 $\mathrm{Zone}(S,L,R;W;u)$ 要求有分解 $W=ABC$，两端满足 $\mathrm{Pin}(S,L,A)$ 和 $\mathrm{Pin}(S,R,C)$，且 $B$ 内所有切点满足下列窗口条件。

- 每当 $B=PQ$，有 $\mathrm{Bill}(L,R;AP,QC;u+1)$。
- 每当 $B=PMQ$，其中 $M$ 为单个字母，有 $\mathrm{Bill}(L,R;APM,MQC;u)$。

允许 $A,B,C$ 为空，也允许两端的见证柱相同。

**区间。** $\mathrm{Bag}(L,R,S,W;u)$ 要求 $L,R\subseteq S$，$W$ 在 $S$ 内，上述 $\mathrm{Zone}$ 成立，且 $s=1$ 时 $u\ge0$。两端的见证柱保证 $S\ne\varnothing$，$L,R$ 都是 $S$ 的真子集。附加的单柱条件在空词处必需。

**链。** 单个区间是秩 $k(S)$、费用 $c(S,u)$ 的链。若有两条链
$$
 (L,D,A;k_1,c_1),\qquad (D,R,B;k_2,c_2),
$$
则拼接得到
$$
 (L,R,AB;k_1+k_2,\ c_1+c_2-\lambda(D)).
 \tag{1}
$$
反复使用此规则定义 $\mathrm{Chain}(L,R,W;k,c)$。实际的链至少有一个区间。两端接口均空时称为闭链。总秩是各段秩的和，总费用是各段费用的和减去每个内部接口的 $\lambda$，所以括号的选取不影响两者。参见[区间定义](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L107-L142)与[链的定义](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L18-L40)。

**翻转与延伸。** 将各段倒序并互换左右接口，得到同秩同费的反向链。若右接口为 $R$，词 $P$ 在 $R$ 内，$E\subseteq R$，可以在链末追加 $P$ 并把右接口改为 $E$，秩和费用均不变。只需把 $P$ 接入最后一段的右端 $C$。原右见证柱不在 $R$，仍避开 $CP$。右侧局部界倒读时，任意在 $E$ 内的预备词接上 $\overleftarrow P$，仍是 $R$ 内的预备词，所以原来的每个窗口预算仍有效。左延伸由翻转得到。见 [Zone.absorbLeft、Zone.absorbRight](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L86-L102)。

<a id="empty"></a>

**空词引理。** 任意链 $(L,R,\varepsilon;k,c)$ 满足 $c\ge\lambda(R)$。对一个区间，空词的间隙给出两个非负的局部界且和至多为 $u+1$，故 $u\ge-1$。递推给出
$$
 c(S,u)=K_{t+1}(s-1)+(s-1)+u.
 \tag{2}
$$
若 $s\ge2$，则 $(s-1)+u\ge0$。若 $s=1$，区间定义额外保证 $u\ge0$。又 $|R|\le s-1$，故 $c(S,u)\ge\lambda(R)$。拼接成空词时，左右两词都空，费用下界相加给 $\lambda(D)+\lambda(R)-\lambda(D)=\lambda(R)$。闭链的空词费用因而非负。见 [Bag.empty](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L144-L160)、[Chain.empty](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L42-L52)。

## 3. 可拆时降低整条闭链的秩

若一个区间能写为 $W=AC$，存在**不同**的两柱
$$
 x\in S\setminus L,\qquad y\in S\setminus R
$$
分别不出现在 $A,C$ 中，并且 $\mathrm{Bill}(L,R;A,C;u+1)$ 成立，就称该区间可拆。这个新切口不必是原窗口的某个切口。记该处给出的左右局部界为 $a,b$，于是 $a+b\le u+1$。参见 [Divide](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L172-L181)。

### 3.1 两半如何接回原链

将这个区间放到任意闭链中。其左侧为从 $\varnothing$ 到 $L$ 的链，词为 $P$，秩和费用记作 $k_P,c_P$。右侧为从 $R$ 到 $\varnothing$ 的链，词为 $Q$，秩和费用记作 $k_Q,c_Q$。一侧没有区间时，对应的外接口必须为空，词为空，秩和费用均记零。这是 [Side 与 Reduce](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L54-L90) 中的边界约定。

令
$$
 E=S\setminus\{x\},\qquad F=S\setminus\{y\},\qquad I=E\cap F.
$$
则 $L\subseteq E$，$R\subseteq F$，$A$ 在 $E$ 内，$C$ 在 $F$ 内。尤其 $y\in E\setminus I$，$x\in F\setminus I$。我们先构造从 $\varnothing$ 到 $I$、词为 $PA$ 的链，保证
$$
 k_{\rm left}\le k_P+3^{|E|},\qquad
 c_{\rm left}\le c_P+\lambda(E)-\ell(E)+a-\lambda(L).
 \tag{3}
$$

- **若 $L\subsetneq E$**，用第 1 节的第一条界得到 $\mathrm{Limit}(I,\overleftarrow A;\ell(E))$。与已知的 $\mathrm{Limit}(L,A;a)$ 配对，在整个 $A$ 的左右都可给出总预算 $a+\ell(E)$。任意局部切口的两侧只会缩短，原来的界仍适用。取窗口中段为 $A$、两边为空，分别在 $E\setminus L$ 和 $E\setminus I$ 中取见证柱。于是有区间 $\mathrm{Bag}(L,I,E,A;a+\ell(E))$，单柱时预算也非负。用 (1) 接到 $P$ 之后即得 (3)。若无左侧链，则 $L=\varnothing$，直接取新段即可。
- **若 $L=E$**，不能另开这段，因为在 $E\setminus L$ 中找不到见证柱。此时左侧链一定存在，因为 $y\in E=L$。把原左链右延伸，吸收 $A$ 并将右接口改为 $I$。新增秩和费用均为零。由第 1 节的第二条界 $a\ge\ell(E)$，故 (3) 仍成立。这是供给引理发挥作用的地方。

翻转右侧链并对 $\overleftarrow C$ 用相同构造，再翻转回来，得到从 $I$ 到 $\varnothing$、词为 $CQ$ 的链，保证
$$
 k_{\rm right}\le k_Q+3^{|F|},\qquad
 c_{\rm right}\le c_Q+\lambda(F)-\ell(F)+b-\lambda(R).
 \tag{4}
$$
此处直接使用 $\mathrm{Limit}(R,\overleftarrow C;b)$，所以两侧的方向与原 $\mathrm{Bill}$ 一致。对应 [attach 与 attachRight](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L92-L130)。

### 3.2 接口恰好抵掉间隙处的一步

在 $I$ 上拼接刚才两条链，所得词仍为 $PWQ$。由于 $x\ne y$，有 $|E|=|F|=s-1$，$|I|=s-2$。新秩至多
$$
 k_P+2\cdot3^{s-1}+k_Q<k_P+3^s+k_Q.
$$
由 (2) 的同一递推，
$$
\begin{aligned}
 2\bigl(K_{t+1}(s-1)-K_t(s-1)\bigr)-K_{t+1}(s-2)
 &=K_{t+1}(s-1)+s-2\\
 &=K_{t+1}(s)-2K_t(s)-1 .
\end{aligned}
$$
将 (3)、(4) 相加并扣除 $\lambda(I)$，代入 $a+b\le u+1$，新费用至多
$$
 c_P+c_Q-\lambda(L)-\lambda(R)
 +K_{t+1}(s)-2K_t(s)-1+a+b
 \ \le\ c_P+c(S,u)+c_Q-\lambda(L)-\lambda(R).
$$
右侧恰好是旧闭链费用。由此在**任意外侧链**中完成降秩，即 [balance 与 Divide.reduce](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L132-L176)。当一个子链能在任何外侧链中降秩，把兄弟子链接入对应的外侧链即可，所以结论可逐层传到整条链。这里不要求被拆区间单独保留原来的两个外接口，吸收情形确实可能改变相邻区间。

## 4. 不可拆时投影一枚盘

给定 $\mathrm{Walk}(x,W,U,y)$。这枚盘从 $x$ 走到 $y$，它的动作在 $U$ 中删去，其余字母保序保留。记 $d=|W|-|U|\ge0$。为避免混用，以下 $\alpha,\beta$ 专指左右接口的数值，分别记为
$$
 \alpha=v\,\mathbf{1}_{x\in L},\qquad \beta=v\,\mathbf{1}_{y\in R}.
$$
定义 $\mathrm{Pays}(z)$ 为
$$
 z\ge|\alpha-\beta|,\qquad
 d>0\ \Longrightarrow\ z\ge 2v-\alpha-\beta .
 \tag{5}
$$
这个定义同时约束发生动作的区间和没有动作的区间。后一类区间也参与相邻两段的接口抵消。

**单区间投影引理。** 若 $\mathrm{Bag}(L,R,S,W;u)$ 不可拆，存在 $u'$ 使 $\mathrm{Bag}(L,R,S,U;u')$ 成立，且
$$
 \mathrm{Pays}\bigl(c(S,u)-c(S,u')+d\bigr).
 \tag{6}
$$

取一组原窗口见证 $W=ABC$。投影为 $U=XYZ$，三个子段按照原动作位置切开，故各段删去数非负，和为 $d$。

**情形一，$d=0$。** 盘始终在 $x=y$，且 $W$ 完全避开它。必有 $\alpha=\beta$。例如若 $x\notin L$ 但 $x\in R$，则 $x\in S$。从右端条件取 $z\in S\setminus R$ 不出现于 $C$ 中，必有 $z\ne x$。以 $AB\mid C$ 为切口，$AB$ 避开 $x$，$C$ 避开 $z$，且窗口末间隙给出所需的 $u+1$ 预算，构成拆分。反方向若 $x\in L$ 但 $x\notin R$，取左端见证柱，在 $A\mid BC$ 处拆分。两种均与不可拆矛盾。所以直接取 $u'=u$，有 $U=W$，(6) 成立。此论证也允许静止盘在 $S$ 外。

**情形二，$d>0$。** 盘的首次和末次动作保证 $x,y\in S$，并且宽度至少为二。取
$$
 g=v-\alpha,\qquad h=v-\beta,\qquad u'=u-g-h+d .
$$
若 $g\ne0$，则 $x\in S\setminus L$。我们证明 $AB$ 中至少删去一步。若没删，则盘经过 $AB$ 后仍在 $x$，而 $AB$ 避开 $x$。取右端见证柱 $z\in S\setminus R$，它不出现于 $C$。若 $z=x$，则这枚盘在 $C$ 内也无法首次移动，与 $d>0$ 矛盾。若 $z\ne x$，在 $AB\mid C$ 处即有拆分，同样矛盾。故 $g\ne0$ 时 $|XY|<|AB|$。反转此论证，若 $h\ne0$ 则 $y\in S\setminus R$ 且 $|YZ|<|BC|$。

上述恰是 [Window.delete](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L233-L253) 的两端使用条件。由该引理，投影词 $U$ 满足预算 $u'$ 的 $\mathrm{Zone}$。左右接口不变，$U$ 在 $S$ 内，且已知宽度至少为二，不会触发单柱条件。因此得到新区间。代入有
$$
 c(S,u)-c(S,u')+d=g+h=2v-\alpha-\beta\ge|\alpha-\beta|,
$$
最后一步用 $\alpha,\beta\le v$。这就证明了 (6)。

对应 [can_pay](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L183-L203)、[credit_exists](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L205-L242) 及 [Bag.project](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalBag.lean#L244-L295)。源码先给静止情形取 $g=(\beta-\alpha)_+$、$h=(\alpha-\beta)_+$，再用不可拆性得到非零端必须有删除。上面的第一种情形直接说明在不可拆段中这两个值只能为零。若两个端点都要使用中间段的同一步删除，不能重复计入 $d$。正是窗口的“穿过字母”条件使得 [Window.delete 的证明](window.md) 可以处理这种重合。

<a id="step"></a>

## 5. 合并两段并得到单步引理

设链由词 $A,B$ 的两段在 $D$ 上拼接，投影盘在接点位于 $w$，相应数值 $\gamma=v\,\mathbf{1}_{w\in D}$。若左、右两段分别满足 (5)，记各自支付量为 $z_1,z_2$。则
$$
 z_1+z_2\ge|\alpha-\gamma|+|\gamma-\beta|\ge|\alpha-\beta|.
$$
若左段至少有一次删除，则
$$
 z_1+z_2\ge (2v-\alpha-\gamma)+(\gamma-\beta)=2v-\alpha-\beta.
$$
若左段没有删除而整链有删除，则右段至少有一次删除，故
$$
 z_1+z_2\ge(\gamma-\alpha)+(2v-\gamma-\beta)=2v-\alpha-\beta.
$$
这证明了 [Pays.join](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L178-L188)。两段的支付量确实可以相加，因为投影前后的拼接费用都扣去同一个 $\lambda(D)$，相减时消去，而且删掉的字母数逐段相加。

**单步引理**（[Chain.step](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalChain.lean#L190-L210)）。设 $\mathrm{Old}(t,p)$ 成立，给定链 $(L,R,W;k,c)$ 及 $\mathrm{Walk}(x,W,U,y)$。以下两个结论至少有一个成立。

1. 在任意左右外侧链构成的闭链中，可以保持原词不变，严格降低总秩且不增加总费用。
2. 存在链 $(L,R,U;k,c')$，使得 $\mathrm{Pays}(c-c'+|W|-|U|)$。

证明按链的拼接结构归纳。单段可拆时用第 3 节，不可拆时用第 4 节。对于两子链，先按原词的接点切开盘的轨迹，使左右投影首尾相接。任一子链降秩，就把另一子链视作外侧链的一部分。两子链都得到投影时，在同一接口拼接它们，由本节开头的合并不等式得到第二个结论。这里并不要求每个区间的子词本身都能由某条全动路径实现。

**闭链推论。** 若 $L=R=\varnothing$，第一种情形可把两边的外侧链都取为缺省，得到同一词 $W$ 的更低秩闭链。第二种情形只要这枚盘在整条链上动过，就有
$$
 (|W|+c)-(|U|+c')\ge 2v.
$$
这正是 [chain_bound](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalUpgrade.lean#L36-L66) 使用的两个归纳方向。第一种减少秩，第二种减少盘数。此处约束全链，不要求最小盘在每一个子区间中都移动。

## 6. 一个吸收实例和独立有限核查

取三柱 $S=\{1,2,3\}$，$t=1$，接口 $L=\{1,2\}$、$R=\{2,3\}$。令 $A$ 为一个字母 $\{1,2\}$，$C$ 为一个字母 $\{2,3\}$。取中间区间词 $AC$，预算 $u=1$。在 $A\mid C$ 处取空的窗口中段。两端局部界各取 $K_1(2)=1$，和为 $u+1$。左右见证柱分别为 $3,1$，符合拆分条件。设左右相邻段均存在，原接口为 $L,R$。拆分后 $E=L,F=R,I=\{2\}$，两半都被相邻段吸收。用 $K_2(3)=11,\ K_1(3)=3,\ K_2(2)=3$，得到
$$
 c(S,1)-\lambda(L)-\lambda(R)=11-6+1-3-3=0=-\lambda(I).
$$
总费用不变，秩减少 $27$。本例说明若坚持给每一半都另设一个区间，会因缺少外侧见证柱而失败。

[独立核查脚本](check_chain.py)使用 Python 3.10 或更高版本的标准库。在仓库根目录执行

~~~sh
python -B research/2026-12-20/check_chain.py
~~~

脚本枚举三柱上长度不超过 5 的全部 364 个无向柱对词，含空词。对每个词考察所有非空柱集 $S$ 和所有满足定义的左右真子集，逐个核对以下事项。

1. 从每一种带盘号的配置出发直接生成合法动作，按精确的动作词记录能移动过全部盘的最大盘数。局部界还允许一个预备前缀。因为三柱上真接口至多有两根柱，任何非空预备前缀都只能移动该柱对上最小的一枚盘。只保留最后一步并改取这一步前的配置为起点，全动性质不变，长度只会变短。故求 $vn-m$ 的最大值时，只须加入至多一个准备动作。动作总数至多 6，盘数也至多 6，再对保序子序列取最大，得到所需的精确局部界。
2. 枚举所有窗口及其切口，独立计算允许该段的最小预算。对每种拆分检验允许该拆分的最小预算下的秩与费用，另对每个最小预算下不可拆的区间尝试所有盘起柱，直接检查投影后的区间条件和式 (5)。预算增大时，拆分一旦可行就持续可行。对固定投影，原预算和新预算一起增加相同数目，已成立的窗口界仍成立。
3. 对两段是否有删除及三个接口数值的全部组合，另行检查第 5 节的不等式。

$t=0,1,2,3,4$ 各自的输出计数相同。

| 每个 $t$ 的检查对象 | 数目 |
|---|---:|
| 词、柱集与接口的组合 | 18,001 |
| 拆分切口及两见证柱的选择 | 2,040 |
| 上一行中被吸收的半段 | 1,032 |
| 最小预算下不可拆区间的活动投影 | 48,846 |
| 最小预算下不可拆区间的静止投影 | 321 |

这项计算只核对上述小范围的数学定义、费用和投影结果。一般参数及任意外侧链依赖前面的证明。它也没有检查 Lean 编译、全部依赖的公理或最终定理与题目的对应。
