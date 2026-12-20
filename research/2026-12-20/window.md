# 投影一枚盘后，怎样保留区间两端的下界

本文按 [agolkjaoi 的 Frame–Stewart 证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642) 的固定版本 `b9e78a11649fbbb41541add27ec144b9d1f06642` 还原所需引理。原作者在 [README](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/README.md) 中说明了 AI 参与情况。本章对应 `HanoiReplayGates`、`HanoiAllPegWitness.Prepared`、`HanoiIntervalWalk` 和 `HanoiIntervalWindow`。第 5 节用两个整数同时表示左右截断，原 Lean 证明则先截左侧，再倒序处理右侧。这个改写以及第 6、7 节的复核是我的推断，不是文献里的原话。

**本章目标。** 一条路径删掉最小盘的 $d$ 次移动后，如何将一个两端费用上限 $u$ 改为 $u-g-h+d$，其中两端各能扣去 $0$ 或 $v=2^t$？困难在于，左、右两端支持扣费的移动可能是同一步。我们同时约束两种切法，因而在这一步消失后仍能给出恰好的上限。第 5 节的窗口投影引理是下一章使用的结论。这里不预设整塔最优性。

## 1. 请求词和盘组的拼接

原始定义见 [Gates 第 13–49 行](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplayGates.lean#L13-L49)，合并和拆分见 [第 51–147 行](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiReplayGates.lean#L51-L147)。

在 $p$ 根柱组成的集合 $\mathcal P$ 上，将 $n$ 枚盘按从小到大编号为 $0,\ldots,n-1$。局面 $c$ 给每枚盘指定一根柱。把盘 $i$ 从 $a=c(i)$ 移至 $b$ 的充要条件是 $a\ne b$，且每枚编号小于 $i$ 的盘都不在 $a,b$ 上。所谓**全动路径**只要求每枚盘至少移动一次，允许任意起终局面，允许某枚盘回到原柱。

字母是任意柱集 $M\subseteq\mathcal P$，请求词为字母的有限有序列。空词写作 $\varepsilon$，连接写作 $AB$，倒序写作 $\overleftarrow A$。$U\preceq W$ 表示 $U$ 可从 $W$ 删除若干位置得到，剩余字母相对顺序不变，无须连续。即使两个位置的字母相同也要区分位置。

$\operatorname{Reads}(c,\sigma,W,U)$ 表示从局面 $c$ 出发，可以依次读完输入词 $W$ 并执行移动列表 $\sigma$，产生输出词 $U$。两列事件可以交错，分别保持原有次序。

* 读入一个字母 $M$ 要求本盘组此刻不占用 $M$ 中任何柱。原样输出 $M$，盘组不动。
* 执行下一步合法移动 $a\to b$ 时，不读输入字母，输出 $\{a,b\}$，并更新局面。

因此 $|U|=|W|+|\sigma|$。注意第二条只把两个端点记录下来，供更小的盘组避让。在正在移动的这个盘组中，出发柱上必有盘。输入为空时，每条合法路径都有上述记录，输出就是按时间排列的无向柱对。反过来，任何这样的读写过程去掉读入事件都给出合法路径。

记 $\operatorname{Emits}(n,W,U,\ell)$ 表示某个 $n$ 盘组能从某局面完成上述过程，且每枚盘都移动过，移动总数为 $\ell$。特别地，$\operatorname{Emits}(n,\varepsilon,U,\ell)$ 必有 $\ell=|U|$。

**合并引理。** 设一组 $n$ 枚小盘和一组 $m$ 枚大盘满足
$$
 \operatorname{Reads}(c,\sigma,U,V),\qquad
 \operatorname{Reads}(d,\tau,W,U).
$$
这里每枚小盘都小于每枚大盘。则可以把两个过程合成 $n+m$ 枚盘的一个过程，输入 $W$、输出 $V$，初局面和末局面分别为两组相应局面的叠合。移动总数为 $|\sigma|+|\tau|$，每枚盘是否移动过也保持。

**证明。** 按小盘过程的事件次序执行。遇到小盘本身的移动就执行，大盘不会妨碍它。每当小盘过程读入 $U$ 的下一字母时，大盘过程恰可执行产生这一个字母的下一事件，因为大盘的每个事件恰输出一个字母。

1. 若该事件是大盘移动，其两端就是小盘组正在避开的柱。大盘过程保证其余大盘不妨碍这一步，故整组移动合法。
2. 若该事件是对 $W$ 的读入，两组此刻均避开该字母，合组可以读入它。

这两种情况下合组恰输出一次小盘过程此时输出的字母。小盘读完 $U$ 时，大盘的事件已全部执行。每步实际移动只执行一次，相应盘号只须按大小平移，因而长度、移动过的盘和终局面全部符合要求。$\square$

**拆分引理。** 反过来，任给合组从叠合局面出发、输入 $W$、输出 $V$ 的过程，沿盘号分成最小的 $n$ 枚和最大的 $m$ 枚后，存在中间词 $U$ 及上面两个过程，满足同样的长度、移动过的盘和局面条件。

**证明。** 小盘移动只记入小盘过程。大盘移动记入大盘过程，并令小盘过程读入该移动的柱对，合组的合法性保证它们已避开这两根柱。外来请求由两组同时读入，因合组避开的柱也被每个子组避开。依次处理完全部事件，$U$ 恰由外来请求和大盘移动柱对交错而成，长度与局面条件逐步保持。两组中有一组为空也适用。$\square$

## 2. 允许预备移动的单侧限额

见 [Prepared 中的定义和子序列操作](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L303-L349)、[合并后的不等式及局部起始界](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiAllPegWitness.lean#L351-L417)。固定 $t\ge0$，$v=2^t$。记 $\operatorname{Within}(D,A)$ 为 $A$ 中每个字母均包含于 $D$。对于整数 $b$，用
$$
 \operatorname{Limit}_t(D,W;b)
$$
表示以下命题。对每个满足 $\operatorname{Within}(D,A)$ 的预备词 $A$、每个 $U\preceq AW$、任意 $n,\ell$，都有
$$
 \operatorname{Emits}(n,\varepsilon,U,\ell)
 \quad\Longrightarrow\quad vn\le\ell+b. \tag{1}
$$
预备词任意长，但被选中的预备移动计入 $\ell$。$A$ 和 $W$ 中可以有并非柱对的字母，只有真正成为全动路径输出的子序列才须接受 (1) 的检验。取空子序列和零盘路径立即得到 $b\ge0$，因此写成整数运算不会把负数自动截为零。

**两条单调性。** 若 $X\preceq W$，原限额对 $X$ 也成立，因为 $AX\preceq AW$。若 $E\subseteq D$ 且 $\operatorname{Within}(D,P)$，则
$$
 \operatorname{Limit}_t(D,W;b)
 \ \Longrightarrow\ \operatorname{Limit}_t(E,PW;b).
$$
事实上，每个仅用 $E$ 的预备词 $A$ 都使 $AP$ 仅用 $D$，故对 $A(PW)$ 的检验已包括在对 $(AP)W$ 的检验中。后者称为吸收前段。

**局部起始界。** 设已知 $a$ 柱上任意全动路径满足 $vn\le\ell+K_t(a)$，这里 $K_t(a)$ 为原稿中的 $\operatorname{cap}(t,a)$。若 $D\subseteq S$，$\operatorname{Within}(S,W)$，且 $S$ 可以单射到 $a$ 根柱，则
$$
 \operatorname{Limit}_t(D,W;K_t(a)).
$$
任取 (1) 中的对象，$U$ 的每个移动柱对都在 $S$ 内。每枚盘至少动过一次，其起柱就是它第一次移动的出发柱，因此起柱和以后的所有柱位都在 $S$ 内。按此单射重新编号，柱位的相等与不同都保持，所有移动仍合法，盘数、移动数及每盘至少动过一次的性质不变。套用已知下界即可。若 $S$ 为空，只有零盘情形。这里给出的是条件引理，实际调用只用上一权重的下界。

**分离引理。** 假设
$$
 \operatorname{Limit}_t(D,R;b),\qquad
 \operatorname{Reads}(c,\sigma,W,V),\qquad V\preceq R.
$$
又设该过程的 $n$ 枚盘起初都不在 $D$ 中，且每枚都移动过。则
$$
 \operatorname{Limit}_t(D,W;b-vn+|\sigma|). \tag{2}
$$

**证明。** 为检验新限额，任取仅用 $D$ 的词 $A$、$U\preceq AW$ 以及实现 $\operatorname{Emits}(m,\varepsilon,U,\ell)$ 的大盘过程。将原来的 $n$ 枚盘视为小盘。

先让小盘原地读完 $A$，这由其初局面避开 $D$ 保证。随后照原过程读 $W$ 并执行 $\sigma$，整体输入为 $AW$、输出为 $AV$。固定 $U$ 在 $AW$ 中的一组选中位置。删去未选中的**读入事件**，保留 $\sigma$ 的所有移动。读入事件不改变盘位，故保留的每步移动仍合法，保留的每个读入条件也仍成立。得到输入 $U$、输出某个 $Z\preceq AV\preceq AR$ 的小盘过程。

由合并引理，合组输入为空，输出 $Z$，且所有 $n+m$ 枚盘都动过。原限额给
$$
 v(n+m)\le|\sigma|+\ell+b.
$$
移项得到 $vm\le\ell+(b-vn+|\sigma|)$，对上述任取对象均成立。$\square$

若原记录本就没有输入，$V\preceq R$ 且每枚都移动过，则直接取空预备词就得到 $vn\le|\sigma|+b$。这里不要求起局面避开 $D$。

## 3. 单盘投影与切口

见 [Walk 的定义、分割和倒放](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWalk.lean#L14-L125)、[与读写过程的互换及单盘计费](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWalk.lean#L127-L167) 和 [投影后间隙的原像](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L138-L146)。

$\operatorname{Walk}(x,W,U,y)$ 表示一枚盘从柱 $x$ 出发，按顺序处理 $W$，最后停在 $y$，所得剩余词为 $U$。若当前柱位为 $a$，每个字母只可按以下方式处理。

* 字母 $M$ 不含 $a$，则盘不动，保留该字母。
* 字母恰为 $\{a,b\}$ 且 $a\ne b$，则盘移到 $b$，删除该字母。

其他情况无法继续。此盘做读写过程时，保留的字母是它读入的请求，删除的字母是它本身的移动所产生的输出。因此单盘读写的**输入为 $U$，输出为 $W$**。反过来把单盘读写的每个事件依次换成上述两条规则，就得到一个投影。第 1 节的拆分引理取 $n=1$，正好给出了从真实路径中删去最小盘的这种投影。

定义 $\operatorname{Free}(x,A)$ 为 $A$ 中没有一个字母含 $x$。沿投影逐步观察，可得以下事实。

1. $U\preceq W$，删去的字母数 $d=|W|-|U|$ 就是这枚盘的移动数。若 $d=0$，则 $x=y$、$U=W$ 且 $\operatorname{Free}(x,W)$。反之若 $\operatorname{Free}(x,W)$，盘就不能第一次离开 $x$，每个字母均保留。若 $d>0$，第一次删除之前所有字母均不含 $x$，最后一次删除之后所有字母均不含 $y$。
2. 相邻投影若前者的终柱等于后者的起柱，则可连接，反向看每一步，保留的字母仍避开盘位，被删柱对仍允许反向移动。因此 $\operatorname{Walk}(y,\overleftarrow W,\overleftarrow U,x)$ 成立。
3. 在 $W$ 的任意间隙分割处理过程，得到两段投影，中间柱位一致。反过来，若 $U=PQ$，则 $W$ 有一个间隙产生这一分割。若 $Q$ 非空，取其首个保留位置之前的间隙，若 $Q$ 为空，取 $W$ 末端。
4. 若 $U=PMQ$，取保留字母 $M$ 在原词中的相应位置，则 $W=AMB$，$A,B$ 分别投影成 $P,Q$。$M$ 前后盘位为同一根柱，且该柱不在 $M$ 内。因此即使切口两边都带上 $M$，各自的投影仍成立。

**单侧扣费。** 设 $\operatorname{Limit}_t(L,W;b)$、$\operatorname{Walk}(x,W,U,y)$。取 $g=0$，或者当 $x\notin L$ 且 $d>0$ 时取 $g=v$。则
$$
 \operatorname{Limit}_t(L,U;b-g+d). \tag{3}
$$
当 $g=0$，用子序列单调性及 $d\ge0$。当 $g=v$，用 (2)，其中 $n=1$，$\sigma$ 为被删去的 $d$ 次移动，原记录的输入、输出分别为 $U,W$。这证明了两种选择。右侧使用 (3) 时要倒放，起柱取 $y$。见 [单侧与双侧扣费](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L104-L135)。

## 4. 同时约束两种切口

见 [Window 第 15–102 行](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L15-L102)。固定 $L,R,S\subseteq\mathcal P$。后文通常有 $L,R\subseteq S$。令
$$
 \operatorname{Bill}_t(L,R;A,C;u)
$$
表示存在整数 $l,r$ 使得
$$
 \operatorname{Limit}_t(L,A;l),\qquad
 \operatorname{Limit}_t(R,\overleftarrow C;r),\qquad l+r\le u.
$$
左侧按原方向，右侧按反方向。再令
$$
 \operatorname{Pin}(S,L,A)
 \quad\Longleftrightarrow\quad
 \exists x\in S\setminus L,\ \operatorname{Free}(x,A).
$$
可选的这根柱称为左侧的见证柱。右侧见证柱按 $R,C$ 定义。此时不要求两根见证柱不同。

对 $W=ABC$，定义 $\operatorname{Window}_t(L,R;A,B,C;u)$，要求以下两类条件**逐切口**成立。见证 $l,r$ 可以随切口而变。

|切法|中段的分解|要求|
|---|---|---|
|在字母之间切开，含两端|$B=PQ$|$\operatorname{Bill}_t(L,R;AP,QC;u+1)$|
|穿过一个字母，两边都保留该字母|$B=PMQ$|$\operatorname{Bill}_t(L,R;APM,MQC;u)$|

中段为空时只有一个间隙，条件恰是 $\operatorname{Bill}_t(L,R;A,C;u+1)$。若存在某个分解 $W=ABC$ 使窗口条件成立，且有 $\operatorname{Pin}(S,L,A)$ 和 $\operatorname{Pin}(S,R,C)$，就写
$$
 \operatorname{Zone}_t(S,L,R;W;u).
$$
窗口参数 $u$ 可取负值。例如空窗口取 $u=-1$，要求两侧限额总和至多零。它并没有要求任何单侧限额为负。

**倒序和截短。** 将 $W$ 倒序并互换 $L,R$，每个旧间隙对应一个新间隙，每个穿过字母的切口对应同一字母的新切口，两侧限额交换。见证柱的条件不受倒序影响，故窗口和 $\operatorname{Zone}$ 均保留。把中段开头的若干字母并入前段，或把中段末尾的若干字母并入后段，只会减少要检查的切口，故仍为窗口。加长前后段时，原见证柱未必可用，必须另行检查。只将某一段替换为它的子序列时，原来避开这一段的见证柱仍避开新段。

**起始窗口。** 若 $\operatorname{Bill}_t(L,R;W,W;u)$ 成立，任取 $W=ABC$，每个切口两侧分别是 $W$ 的前缀和后缀，倒序后子序列关系仍成立。用第 2 节的单调性，原有的 $l,r$ 同时满足所有切口，包括要求较严的穿字母切口。因此，只要 $S\setminus L$ 与 $S\setminus R$ 各有元素，取 $A=C=\varepsilon$、$B=W$ 即得 $\operatorname{Zone}_t(S,L,R;W;u)$。

**从两端吸收。** 若 $\operatorname{Zone}_t(S,L,R;W;u)$、$E\subseteq L$ 且 $\operatorname{Within}(L,P)$，则
$$
 \operatorname{Zone}_t(S,E,R;PW;u).
$$
把 $P$ 并入前段。原左见证柱在 $S\setminus L$ 内，既不属于 $E$ 也不在 $P$ 的任何字母中。对每个切口的左限额用第 2 节的吸收性质，右限额不变。若改成 $E\subseteq R$、$\operatorname{Within}(R,P)$，则先倒序，吸收 $\overleftarrow P$，再倒序，得到 $\operatorname{Zone}_t(S,L,E;WP;u)$。

## 5. 窗口投影引理

[原稿第 148–177 行](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L148-L177) 处理两端已经有可扣费用的情况，[第 179–253 行](https://github.com/agolkjaoi/frame-stewart-lean/blob/b9e78a11649fbbb41541add27ec144b9d1f06642/Hanoi/HanoiIntervalWindow.lean#L179-L253) 用截断去掉这一额外要求。

**命题。** 设 $W=ABC$ 满足
$$
 \operatorname{Pin}(S,L,A),\qquad
 \operatorname{Pin}(S,R,C),\qquad
 \operatorname{Window}_t(L,R;A,B,C;u).
$$
取一个 $\operatorname{Walk}(x,W,U,y)$。在原来两处分界切开这个过程，$A,B,C$ 分别投影为 $X,Y,Z$，故 $U=XYZ$。取两数 $g,h$，要求
$$
\begin{aligned}
 &g=0\quad\text{或}\quad
   \bigl(g=v,\ x\in S\setminus L,\ |XY|<|AB|\bigr),\\
 &h=0\quad\text{或}\quad
   \bigl(h=v,\ y\in S\setminus R,\ |YZ|<|BC|\bigr).
\end{aligned} \tag{4}
$$
则
$$
 \boxed{\operatorname{Zone}_t(S,L,R;U;u')},\qquad
 u'=u-g-h+|W|-|U|. \tag{5}
$$
结论只断言存在一个合适的分解，不要求仍用 $X,Y,Z$。条件 (4) 也只要求扣费所需的删除发生在 $AB$ 和 $BC$，无须分别发生在 $A$ 和 $C$。

**证明。** 对 $W$ 从 $1$ 到 $N=|W|$ 编号，删除位置的集合为 $J$，$d=|J|$。记从原词中保留前 $i$ 个位置内未删字母数为
$$
 \pi(i)=i-\bigl|J\cap\{1,\ldots,i\}\bigr|.
$$
原窗口的间隙为 $a\le i\le b$，其中 $a=|A|$、$b=|AB|$。原窗口穿过的字母位置为 $a<j\le b$。

对任何可用的切口，若左侧含有足以扣 $g$ 的删除，右侧含有足以扣 $h$ 的删除，则可对两侧分别用 (3)。取左、右部分所含的删除数为 $d_L,d_R$，此切口的费用上限由 $c$ 变为
$$
 c-g-h+d_L+d_R. \tag{6}
$$
这里 $g=0$ 时左边不要求有删除，$h=0$ 时右边不要求有删除。右边读倒序，用的是 $y$。接下来只需保证每个所选切口都能如此处理，并重建两根见证柱。

令
$$
 \alpha=\begin{cases}
 a,&g=0,\\
 \max(a,\min J),&g=v,
 \end{cases}
 \qquad
 \beta=\begin{cases}
 b,&h=0,\\
 \min(b,\max J-1),&h=v.
 \end{cases} \tag{7}
$$
仅在相应扣费非零时才取 $J$ 的极值。这时 (4) 保证 $J$ 非空，且要求左扣费时 $\min J\le b$，要求右扣费时 $\max J>a$。所以 $\alpha,\beta\in[a,b]$。原词前 $\alpha$ 个字母可支持左扣费，间隙 $\beta$ 之后的字母可支持右扣费。

在 $U$ 上先看间隙 $\pi(\alpha)$ 左侧的前缀及间隙 $\pi(\beta)$ 右侧的后缀。

* 若 $\alpha=a$，前缀是 $A$ 的子序列，原左见证柱仍可用。若 $\alpha>a$，则 $g=v$ 且 $\alpha=\min J$。在第一次删除前，盘未离开 $x$，所有保留字母都避开 $x$，而第 $\alpha$ 个字母本身被删。由 $x\in S\setminus L$，可改用 $x$ 作见证柱。
* 若 $\beta=b$，后缀是 $C$ 的子序列。若 $\beta<b$，则 $h=v$ 且 $\beta+1=\max J$。删去最后一次移动后，保留的后缀避开盘的终柱 $y\in S\setminus R$，故可改用 $y$ 作见证柱。

**第一种情形，$\alpha\le\beta$。** 以 $\pi(\alpha),\pi(\beta)$ 为新窗口的两个端点。

对于新窗口的任意间隙 $k$，有 $\pi(\alpha)\le k\le\pi(\beta)$。由于 $\pi$ 每步增加零或一，必有 $\alpha\le i\le\beta$ 满足 $\pi(i)=k$。原间隙 $i$ 的两边都满足扣费要求，且每个被删字母恰处于一侧。取 $c=u+1$，由 (6) 得到
$$
 u+1-g-h+d=u'+1.
$$
这就是新窗口在该间隙要求的上限。

对于新窗口内任意一个被穿过的字母，其原位置 $j$ 满足 $\alpha<j\le\beta$，且 $j\notin J$。用原窗口穿过 $j$ 的切口。该字母属于两侧，投影后仍属于两侧，它没有被删，故 $d_L+d_R=d$。取 $c=u$，由 (6) 得 $u-g-h+d=u'$。至此两类切口都满足要求。

**第二种情形，$\alpha>\beta$。** 因 $\alpha,\beta\in[a,b]$，此时必有 $\alpha>a$、$\beta<b$。所以 $g=h=v$，且 $\min J=\alpha>\beta=\max J-1$。$J$ 非空，由整数性只能有
$$
 J=\{j\},\qquad a<j=\alpha=\beta+1\le b .
$$
此时 $\pi(\alpha)=\pi(\beta)$，前后段刚好相接，新窗口中段为空，只有一个间隙需要验证。选原窗口穿过 $j$ 的切口。两边各自包含那唯一的删除，投影后得到的两段正是上述前后段。这里 $d_L=d_R=1$，$d=1$，由 (6) 所得上限为
$$
 u-g-h+2=(u-g-h+1)+1=u'+1.
$$
两边都用到同一次移动，多出的一单位恰由间隙条件容纳。新窗口不再有穿过字母的切口，证明完毕。$\square$

**与原引理的对应。** 公式 (3) 的两项前提在源码中分别叫 `Credit` 和 `Paid`。(4) 对两侧使用 `Earn`，即非零扣费还要求相应端点在 $S$ 中，并在较长的两段上要求 `Paid`。若 $A,C$ 本身已经分别满足扣费要求，(7) 给出 $\alpha=a,\beta=b$，第一种情形就是 `Window.project`。若左侧需要右移，源码的 `trimLeft` 用第一次删除后的间隙替换左界。余下部分若已不能提供右扣费，就进入第二种情形，否则再倒序处理另一端。`Window.delete` 汇总这些情形。这里没有借用区间不可分割的假设，那项假设只在随后证明 (4) 时才需要。

## 6. 一个不能保留原分解的例子

令 $S=\{0,1,2\}$，$L=R=\varnothing$，$v=1$。取 $A=C=\varepsilon$ 及
$$
 B=W=(\{1,2\},\{0,1\},\{0,2\}).
$$
每枚盘都动过便有 $n\le\ell$，所以任何词的单侧限额都可以取零，原窗口可取 $u=0$。单盘从 $0$ 出发，保留第一字母，在第二字母移动到 $1$，保留第三字母。取 $g=h=1$，则 (4) 成立，且
$$
 U=(\{1,2\},\{0,2\}),\qquad u'=0-1-1+1=-1.
$$

如果照原分解把整个 $U$ 都作为中段，穿过任意一个字母都要求两侧限额之和至多 $-1$，与限额非负矛盾。改在两个字母之间取空中段，左见证柱为 $0$，右见证柱为 $1$，唯一间隙要求的总限额为 $u'+1=0$，恰好满足。这个例子同时说明了要保留分解的选择权，也要把两种切口分开处理。

## 7. 小规模独立核查

[核查程序](check_window.py) 仅用 Python 标准库，在仓库根目录运行下列命令。

~~~sh
python -B research/2026-12-20/check_window.py
~~~

程序固定三根柱，$S$ 是全部三柱，权重取 $1,2,4,8$。枚举长度 $0$ 至 $4$ 的所有请求词，每个字母可为三柱的任一子集。边界 $L,R$ 各取任意真子集。若某一边界等于 $S$，其见证柱不存在，故不可能满足命题的前提。

对每个真子集 $D$ 和待检词 $W$，程序从原始合法移动直接计算 (1) 的最小限额
$$
 \lambda_t(D,W)=\max\bigl\{vn-\ell\mid
 \operatorname{Within}(D,A),\ U\preceq AW,\quad
 \operatorname{Emits}(n,\varepsilon,U,\ell)\bigr\}.
$$
这里仅在所列小范围内取最大。下述约化保证不用截断任意长度的预备词。

* 预备部分被选入移动记录的字母必须是柱对。$|D|\le1$ 时没有这样的字母。$|D|=2$ 时只有一个可能的柱对。只在这两柱间移动，能动的始终是两柱上最小的一枚盘，因为这枚盘每次移动后仍在这两柱之一。两柱均空时一步也做不了。
* 因此，非空的预备移动若为奇数步可减为一步，偶数步可减为两步，盘位和动过的盘都不变，$vn-\ell$ 不减。剩下至多四步，故最多五枚盘、六步便足够。零盘和零步也参加比较。
* 从每个初局面出发，逐步枚举可动柱对及相应移动，记录动过的盘。在每个请求词的每个柱对子序列之前加上允许的零至两步预备移动，查询整个移动词能使哪些盘数全动。全程使用同一条路径，从而保持两段接合处的真实局面。

每个原窗口的最小 $u$ 是所有间隙两侧的 $\lambda_t$ 之和减一、以及所有穿字母切口两侧的 $\lambda_t$ 之和中的最大值。右侧在算 $\lambda_t$ 之前倒序。逐一计算所有满足 (4) 及见证柱要求的方案，按 (7) 选新窗口，检验其见证柱及最小费用是否满足 (5)。由于 (5) 的右侧随原 $u$ 等量增加，只检验最小 $u$ 即可。

|项目|数量|
|---|---:|
|请求词|4,681|
|请求词与合法单盘起点的组合|4,665|
|可扣非零费用的单侧检验|14,568|
|两侧窗口检验|2,592,273|
|其中 $\alpha>\beta$ 的共同删除情形|139,872|

每一项都检查四个权重，表内按权重合并计数。未发现违反 (3) 或 (5) 的实例。程序只复核此处的有限数据，不核验整个 Lean 工程。一般情形的论证在第 1 至 5 节。
