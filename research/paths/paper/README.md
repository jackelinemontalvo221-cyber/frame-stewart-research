# 多柱汉诺塔整塔最短路径的中点结构与停稳时刻

[13 页中文研究稿](../../../output/pdf/shortest-paths-zh.pdf) · [可编辑 LaTeX 源稿](shortest-paths-zh.tex) · [形式化证明索引](../formal/README.md)

2026 年 12 月 21 日。未署名初稿，未经同行评审，未核实学术优先权。关于本文的取等分析与结构结论，**这是我的推断，不是文献里的原话。** 本稿引用 [agolkjaoi 的整塔与全动距离证明](https://github.com/agolkjaoi/frame-stewart-lean/tree/b9e78a11649fbbb41541add27ec144b9d1f06642)。结构部分采用[本项目的固定版本](https://github.com/jackelinemontalvo221-cyber/frame-stewart-research/tree/d44c07bb12cc81420d8632cb6a88923d5a1a49a6/research/paths/formal)。

## 阅读顺序

| 章节 | 问题 |
|---|---|
| 第 1、2 节 | 哪些中点和哪些合法交织恰好给出全部最短整塔转移？ |
| 第 3 节 | 截取为什么保留最短全动性？支撑线如何确定各组大小？ |
| 第 4、5 节 | 怎样利用原路径中观察到的空柱缩短截取路径？奇偶性如何强制停稳？ |
| 第 6 节 | 较少盘数时怎样对指定盘面作充要判定？ |
| 第 7 节 | 为什么两个门槛都不能降低？ |
| 第 8、9 节 | 带标号中点数何时达到峰值？为什么还需要另算整路数？ |
| 附录 | 如何查阅 Lean 声明、七盘半程和有限核对？ |

与[旧版统一证明](../next/all.md)相较，本稿用支撑线一次证明组长范围和费用恒等式，第四段起只在含最大在外盘的初塔上证明严格不等式。第 7 节以四柱 7 至 9 盘为起点，给出覆盖所有中间盘数的延迟例。更细的[延迟向量分类](../next/delay.md)、[精确提前步数](../next/prefix.md)、[完整路径数](../next/count120.md)与[渐近研究](../next/growth.md)单独保留。

## 复核和编译

以下命令在本目录执行。例子程序使用 Python 3.10 以上的标准库。四柱部分在完整的带标号状态图上搜索。五柱部分比较组长的取等条件和递推费用，未枚举五柱全部路径。

~~~sh
python -B check_examples.py
xelatex -no-shell-escape -halt-on-error shortest-paths-zh.tex
xelatex -no-shell-escape -halt-on-error shortest-paths-zh.tex
~~~

[例子程序](check_examples.py)的四柱距离为 25、33、41，五柱 98 与 120 盘各有 96 与 6 个中点。论文使用 TeX Live 2025 中的 ctex、Fandol、TeX Gyre Termes、TikZ 等，插图与参考文献均包含在单个源文件中。两次运行使交叉引用和书签生效。

XeLaTeX 输出的中文在支持 Adobe-GB1 的阅读器中可正常提取。仓库里的 PDF 另用[可选脚本](embed_text.py)补入显式 Unicode 映射，兼容其他提取工具。此步骤使用 pypdf 6 和 pdfminer.six，输入、输出须分开。已检查转换前后各页渲染和 Poppler 提取的文本一致。

~~~sh
python -B embed_text.py shortest-paths-zh.pdf searchable.pdf
~~~

数学证明的依赖和验证范围见[核验说明](../formal/README.md)与[记录](../formal/verification.txt)。核验针对其中列出的声明，不对自然语言文本和全部计算表作形式化保证。
