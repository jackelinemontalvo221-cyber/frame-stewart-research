# Frame–Stewart 猜想的 Lean 证明（有限盘数范围）

**来源**　[Left to Solve 项目页面](https://lefttosolve.com/p/wpc-frame-stewart-conjecture) · [Open Math Agents 在 GitHub 上的合并版本](https://github.com/lefttosolve2/open-math-agents/tree/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3)

**证明范围**　设 $p\ge5$ 为柱数，$N$ 为整塔搬运的盘数。两份 Lean 代码合在一起，得到 $N\le\binom{p+1}{3}$ 时 Frame–Stewart 算法最优。五柱对应 $N\le20$，六柱对应 $N\le35$。这里的 $N$ 与项目笔记中疏散问题的盘数 $n$ 相差一，即 $N=n+1$。

**中文阅读版**　[多柱汉诺塔的前三段最优性](Frame-Stewart-H1-完整中文证明.md) 将 R1 与 H1 展开为中文数学证明，附有源码行号对照。超出上游范围的推导单独放在[项目研究记录](../progress.md)中。

## 阅读顺序

1. [原问题的定义](statements/wpc-frame-stewart-conjecture.lean) 由 [mgv27 提交](https://github.com/lefttosolve2/open-math-agents/pull/4247)。Move、ReachIn、optMoves 和 fs 分别定义合法移动、路径、最少步数和算法步数。文件末尾的 sorry 对应所有盘数的总猜想。
2. [R1 归约](reductions/wpc-frame-stewart-conjecture.R1.lean) 由 [Air-crypto 提交](https://github.com/lefttosolve2/open-math-agents/pull/176021)，2026 年 12 月 5 日合并。它给出整塔距离与疏散代价的关系、算法上界，并处理 $N\le\binom p2$ 的范围。其余部分分成 H1 和 H2。
3. [H1 主证明](proofs/wpc-frame-stewart-conjecture.R1.H1.lean) 由 [longvvy 提交](https://github.com/lefttosolve2/open-math-agents/pull/224338)，2026 年 12 月 7 日提交，12 月 8 日合并。H1 处理 $\binom p2<N\le\binom{p+1}3$，该区间最少步数为 $8N-2p^2+1$。H2 讨论更大的盘数，本存档没有这部分证明。

## H1 代码导读

| 行号 | 内容 |
|---|---|
| [19–35](https://github.com/lefttosolve2/open-math-agents/blob/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L19-L35) | 作者写的证明概要 |
| [568–743](https://github.com/lefttosolve2/open-math-agents/blob/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L568-L743) | 记录位置、已移动次数与势函数 |
| [2402–2436](https://github.com/lefttosolve2/open-math-agents/blob/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2402-L2436) | 逐步单调性与初值 |
| [2530–2565](https://github.com/lefttosolve2/open-math-agents/blob/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2530-L2565) | 每盘至多移动三次时，清空起始柱的盘数上界 |
| [2657–2858](https://github.com/lefttosolve2/open-math-agents/blob/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3/proofs/wpc-frame-stewart-conjecture.R1.H1.lean#L2657-L2858) | 疏散下界、整塔下界及 H1 的最终证明 |

## 发布与验证

该成果以 Lean 源代码形式在 GitHub 公开。2026 年 12 月 8 日是 H1 合入主分支的日期（UTC）。截至 2026 年 12 月 13 日，未查到这份 Lean 提交另有期刊论文或 arXiv 预印本。引用时可使用 [H1 提交记录](https://github.com/lefttosolve2/open-math-agents/pull/224338) 和 [R1 提交记录](https://github.com/lefttosolve2/open-math-agents/pull/176021)。

[GitHub Actions 检查记录](https://github.com/lefttosolve2/open-math-agents/actions/runs/47898039896/job/146905811891) 显示编译和公理审计通过。此处为原始源码存档，保留了仓库的目录结构。独立编译还需要上游项目的模块生成流程、Lean 和 Mathlib。此次未在本地重新编译。

## 版本与许可

统一取自合并提交 [7cd14dc11bf5fb9db32bf916c9e23b3434781cf3](https://github.com/lefttosolve2/open-math-agents/commit/7cd14dc11bf5fb9db32bf916c9e23b3434781cf3)。下载后已按 Git 的 blob SHA-1 核对以下五个文件，均与该版本一致。原作者署名、[Apache 2.0 许可证](LICENSE) 和 [版权说明](NOTICE) 随附。

| 文件 | Git blob SHA-1 |
|---|---|
| [proofs/wpc-frame-stewart-conjecture.R1.H1.lean](proofs/wpc-frame-stewart-conjecture.R1.H1.lean) | f05809260748cba8081587f781fa47497e175d24 |
| [reductions/wpc-frame-stewart-conjecture.R1.lean](reductions/wpc-frame-stewart-conjecture.R1.lean) | 2c9d6bd2cae2ccc3a055395ec2edc22f911edf28 |
| [statements/wpc-frame-stewart-conjecture.lean](statements/wpc-frame-stewart-conjecture.lean) | 69cd5513086441286a1cba8388141415e5eb89fc |
| [LICENSE](LICENSE) | d645695673349e3947e8e5ae42332d0ac3164cd7 |
| [NOTICE](NOTICE) | beec8fdffac2c6d8cf70589cb7cd1011a4a9fe2a |
