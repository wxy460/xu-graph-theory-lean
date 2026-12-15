# 《图论及其应用》Lean 4 对照

[在线对照页](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html) · [下载单文件离线版](https://raw.githubusercontent.com/wxy460/xu-graph-theory-lean/site/targets.html) · [条目清单](catalog/targets.tsv) · [构建记录](https://github.com/wxy460/xu-graph-theory-lean/actions)

本项目按徐俊明编著《图论及其应用》第 4 版（中国科学技术大学出版社，2019 年）整理术语、定理、推论、例题和习题。全书共 7 章，形式化工作仍在进行。打开“收录与核验”可查看当前版本的条目数和证明状态。目录依据扫描件和书末索引整理，仍需逐页核对。

## 怎样对照阅读

在线版由 HTML Preview 从 GitHub 的 `site` 分支读取，首次加载可能需要一些时间。若网页打不开，也可以把离线版另存为 `targets.html` 后用浏览器打开。

- [定理 1.3.2（握手定理）](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#thm-1.3.2)适用于含环和重边的有限无向图。一个环对所在顶点的度贡献 2。
- [推论 1.3.2](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#cor-1.3.2)证明奇度点的个数为偶数。同一编号可能对应多种条目，可按类型筛选。
- [习题 1.1.1](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-1.1.1)的五幅图由 Lean 导出的顶点和端点表生成。
- [习题 1.1.4](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-1.1.4)给出含环时的反例和一般定向计数公式。

点击页码，选择自己的 PDF 文件，可将教材与代码并排阅读。本站按 380 页扫描本换算页码，纸书第 1 页对应 PDF 第 18 页。PDF 只在当前浏览器中打开，仓库不收录教材扫描件。网页上的题名和释义由项目整理。

每个声明都可以展开查看完整类型和公理依赖。源码链接定位到生成网页时的提交和行号。单独复制的片段可能依赖所在文件的导入、变量和命名空间。

## 第 1.9 节的最大 (Δ,k) 图

[第 67 页列出的五个最大阶数](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-1.9-max)均已证明。图 1.64 的两个例子按教材逐边录入。24 阶的最大 (5,2) 图取自 Francesc Comellas 整理的[邻接表](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/adjacencies/adjD2/K3xX8.adj)，构造见 [Bermond、Delorme 和 Farhi 的论文](https://doi.org/10.1016/S0304-0208(08)73544-8)。Lean 逐点核对度数，逐对核对距离上界。对照页可以任选两个顶点，查看一条最短路和按距离划分的各层。

第 67 页关于 (2,2)、(3,2)、(7,2) 三种 [Moore 无向图的唯一性](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-1.9-unique7)也已证明。证明参考 [Noam D. Elkies 的提纲](https://people.math.harvard.edu/~elkies/Misc/hsgraph.pdf)。项目先按一个 5 圈将顶点分为两组，再用组内一条长为 3 的路证明组内每个连通分支都是 5 圈，并由两个圈之间的完备匹配确定顶点编号。对照页可从 Hoffman–Singleton 图的 1260 个 5 圈中任选一个，查看各圈之间的匹配，比较重新编号前后的表格。

## 第 2.4、2.6 和 5.5 节的 NP 完备性

项目给出 [Cook–Levin 定理](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.4-sat)的证明。从有限字母表的多栈图灵机出发，用合取范式记录证书和有界步数内的运行过程。再由合取范式可满足性问题分别归约到 [Hamilton 圈](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.4-hamilton)和 [Steiner 树](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.6-steiner)判定问题。前一个归约先构造有向图，再沿用[习题 1.8.14](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-1.8.14) 的构造，得到[简单 2 部图](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.4-restricted)。

由 Hamilton 圈问题归约到[货郎担问题](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-5.5-np)时，对原图已有的边赋权 1，补上的边赋权 2，所得完全图满足三角不等式。三个判定问题的 NP 完备性均已在 Lean 中证明。用两个三变元公式，可分别查看赋值如何确定[有向圈](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.4-tourcases)和[连接指定顶点的子树](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-2.6-truth)。

## 第 4.7 节的方化矩形

[表 4.2](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-table42) 的前八项均已用 Lean 证明。9 至 16 阶简单完美矩形依次有 2、6、22、67、213、744、2609、9016 个相似类。把各个高度看作图的顶点，按小正方形的上边和下边连弧。流量守恒方程给出纵坐标和边长，交换坐标后再求横坐标。对 [13 阶的情形](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-level213)，先在 176 382 组整数解中筛出 2350 张候选纵坐标表，再逐一核对 1736 种相容配对。得到的 217 个代表中，有 4 个包含与图 4.29 所示剖分相似的部分。运行 `python3 scripts/order13.py` 可重新生成候选图的整数解和各个代表，并与 Lean 文件及对照页数据比对。

对 11 阶和 12 阶剖分，按前几行的出弧分组，分批核验各组整数解。对照页可以[逐一查看](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-leveljoin)各组坐标和相应的剖分。12 阶有两个[外框同为 162×142 的剖分](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-levelsame)，最小边长分别为 3 和 1。还可查看[只核对四个角为何不足以判定剖分是否简单](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-levelcut)。

第 204 页写的是“较小的方化正方形”。若只排除这一情形，10 阶完美矩形仍有 [14 个相似类](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-levelfourteen)。在其中 8 个代表中，各可选出 9 个小正方形拼成一个较小的方化矩形。按简单完美矩形的定义排除这 8 个，恰好余下表 4.2 中所列的 6 个。

[图 4.30](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-figure430) 给出了 21 阶完美正方形。现已用 Lean 证明[完美正方形的阶至少为 17](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-levelseventeen)。对含 m 个小正方形的剖分，先证明横边与竖边所在的不同坐标数之和至多为 m+3，再选择不同坐标较少的方向，按顶点的度和邻接关系逐次分组。对 14、15、16 阶的 225 139 张候选图，运行 `python3 scripts/height_graphs.py` 可重新计算每张图的高度，并逐批与 Lean 核验的数据比对。最低阶为 21 以及该阶剖分在相似意义下的唯一性仍待证明。

对 [14、15 阶的情形](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-axisseven)，分别核对 16 463 张和 69 700 张候选图。按外框的宽高与各小正方形边长的比例给坐标表分组，逐组核对横纵坐标表的配对。排除复合剖分后，余下的数目分别与已证下界相等。运行 `python3 scripts/rectangle_slots.py` 可独立重算坐标表，检查每个候选剖分，并与给出下界的剖分逐一比对。

在 [16 阶的情形](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-axissixteen)下，先用反射调整外框方向，再核对 198 394 张候选图。所得 10 275 对横纵坐标表中，[三对](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-axisoverlap)给出的小正方形互相重叠，另有 1256 对给出复合剖分。余下的 9016 个简单完美矩形中，有[两个](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-axistwins)外框同为 694×657，横坐标表相同，但纵坐标数相差 1。

[表 4.2 的后六项](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-framelower)还可与 Stuart E. Anderson 维护的 [Squaring.net 目录](https://www.squaring.net/sq/sr/spsr/spsr.html)对照。项目用 Lean 独立核验了目录中 13 至 18 阶的 154 389 个简单完美矩形。其中 13 至 16 阶已另证为精确数目，17 阶原书所列数目已证为下界。18 阶原书列出 110 384，目录注明剔除了 3 个复合剖分，已证下界为 110 381。要确定最后两阶的精确数目，还须证明没有遗漏。解压上述目录中的六个 tablecode 文件后，可用 `python3 scripts/square_tables.py --rectangles --source 目录` 重新生成各批数据，逐个文件与仓库中的版本比较。

[表 4.3](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-table43) 中 21 至 31 阶的数目均已证为下界。边长数据取自 Stuart E. Anderson 维护的 [Squaring.net](https://squaring.net/downloads/downloads.html)。项目由边长还原各个小正方形的坐标，并用 Lean 核验 87 809 个剖分的覆盖、边长互异和简单性。以边长为权，计算各小正方形中心到外框中心的距离平方的加权和，乘以 4 后再除以外框边长的三次方，所得比值在相似变换下不变。各阶内所列剖分的比值两两不同。可对照[边长相同但位置不同的两个剖分](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-squarepair)。

用 `python3 scripts/square_tables.py --catalog _site/catalog.json` 可从 Lean 源文件逐项核对网页中的边长及据此还原的坐标。若已从 Squaring.net 下载并解压 21 至 31 阶的边长表，将 `spsso21.txt` 至 `spsso31.txt` 放在同一目录，运行 `python3 scripts/square_tables.py --source 目录` 可核对原文件的 SHA-256 校验值，重新生成全部 122 批数据并与库中的 Lean 文件逐字节比较。

[习题 4.7.3](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-4.7.3) 给出了 Dehn 定理的证明。习题后的括注还提到 Sprague 定理。点击[完美方化的充要条件](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-4.7-sprague)，可以逐步查看证明中用到的拼接。图中每个小正方形都可点选，也可以按边长从小到大依次查看。

图 4.29 至图 4.31 的坐标按教材重建。另三个历史例子的边长取自 Stuart E. Anderson [论文的图 4 和图 5](https://squaring.net/downloads/cpss.pdf#page=7)及[25 阶简单完美正方形数据表](https://squaring.net/sq/ss/spss/o25/spsso25.txt)中的 503A。数据表采用整数边长。为得到第 205 页所写的尺寸，项目将 Wilson 的例子按 112/503 缩放。

项目借鉴了 [Sprague 的拼接方法](https://djm.cc/sprague.pdf)，另选了四个起始剖分。两种矩形取自 [David Moews 的数据表](https://djm.cc/simple-perfect-rects-to-16.txt)，将 14 阶的 205×126 矩形放大 4 倍，使它与 16 阶的 820×504 矩形同样大。另两种正方形分别取自 [22 阶表](https://squaring.net/sq/ss/spss/o22/spsso22.txt)中边长为 154、首行边长为 61、52、41 的剖分和 [24 阶表](https://squaring.net/sq/ss/spss/o24/spsso24.txt)中边长为 253、首行边长为 104、77、72 的剖分。

按表中次序，每次把下一个正方形放在尚未覆盖部分的最上方，若有多个位置就取最左边的一个。[坐标表](XuGraph/Chapter04/SpragueData.lean)直接存入项目。Lean 检查每个小正方形的位置、边长和整个剖分的覆盖关系。[拼接证明](XuGraph/Chapter04/SpragueSquares.lean)适用于任意步数，网页只演示前几步。构建不需要下载上述数据。

[习题 4.7.6](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-4.7.6) 的递降证明参考 [Timothy Chu 的极小反例法](https://arxiv.org/pdf/1412.5431#page=2)。两道题均先证明各小块的方向受到原图形的限制。[习题 4.7.7](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-4.7.7) 以图 4.30 为底面，演示为什么最小块的顶面上还需要更小的立方体。

## 第 6.1 节的 Grötzsch 定理

[习题 6.1.9](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-6.1.9) 要求证明不含三角形的平面图可以用 3 种颜色染色。证明参考 Kostochka 和 Yancey 的论文 [Ore’s Conjecture for k = 4 and Grötzsch Theorem](https://arxiv.org/pdf/1209.1173)。项目先证明[临界 4 色图的边数下界](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.1-ky)，再从边数估计和 Euler 公式得到四边形面。为说明哪一对对角顶点可以合并，另给出一幅可逐一查看 [42 种染色](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.1-diagonals)的图。

## 第 6.3 节的四色定理

第 267 页所述最大度为 7 的情形用到比 Vizing 邻接引理更强的限制。关于[长为 3 的路末端顶点的度](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.2-tightpath)和三角形的结论参考 Yan Cao、Rong Luo、Zhengke Miao 和 Yue Zhao 的论文 [The average degree of edge chromatic critical graphs with maximum degree seven](https://arxiv.org/abs/2301.02140) 中的引理 2.4 和 2.6。项目直接从换色出发证明所用的结论，另用三个九阶图逐边演示删边后的边染色。对 4 度点和 5 度点，项目进一步用双色换色证明了所需的邻点度数限制。这部分参考上述论文引理 2.11 和 2.12 中处理两条路的方法。[第 267 页关于最大度为 7 的结论](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.2-seven)现已证明。证明将至多属于一个三角形的边与面度联系起来，再根据相邻顶点的度转移权。对最大度至少为 7 的简单平面图，得到 χ′=Δ 和 χₜ≤Δ+2。

[最大度为 6 的情形](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.2-sixquestion)单列为问题。已证明，若存在这样的第二类简单平面图，它至少有 24 条边各自属于两个或更多三角形。另给出一个有 24 条这样的边的第一类简单平图，可在[十阶图](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.2-sixdrawing)上逐边查看三角形和边染色。

对[习题 6.2.10(d)](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-6.2.10)，已证明点色数或最大度至多为 4 的有限无环图满足 χₜ≤χ′+2。对于任意有限简单图，另有[χₜ≤χ′+3 的证明](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.2-threetotal)。后一结论采用 [Ali Uyar 的预印本](https://doi.org/10.5281/zenodo.25112355)所附的部分 Lean 代码，见[来源与改动](XuGraph/Chapter06/Uyar/README.md)。习题要求的上界在一般情形下仍待证明。

[四色定理](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.3-four)采用 [FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446) 的证明。项目将教材中的面和公共边分别对应到该证明使用的平面区域和相邻关系。上游版本、署名、许可证和适配说明见[证明来源](vendor/README.md)。首次构建需要核验 633 个构形，可能用时较长。若已有上游指定版本的源码，可将环境变量 `XUGRAPH_FOURCOLOR_SOURCE` 指向该源码目录，再运行 `python3 tests/test_four_color.py`，逐一核对 814 个 Lean 文件的校验值。

## 第 6.4 节的 3 流与 6 流

第 284 页的[6 边连通图有全非零 3 流](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.4-sixedge)采用 L. M. Lovász、Carsten Thomassen、Yezhou Wu 和 Cun-Quan Zhang 的论文 [Nowhere-zero 3-flows and modulo k-orientations](https://doi.org/10.1016/j.jctb.2013.06.003) 中定理 3.1 在 k=3 时的证明。项目用模 6 的剩余类记录边割的奇偶性和各点的模 3 净流出量。另给出两个三顶点重图，逐组核对模 3 流及其整数流提升。猜想 6.4.3 中一般的 4 边连通情形仍只列陈述。

第 284 页引述的 [Kochol 定理](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.4-kochol)说明，3 流猜想与只考虑 5 边连通图的命题等价。原论文为 Martin Kochol 的 [An Equivalent Version of the 3-Flow Conjecture](https://doi.org/10.1006/jctb.2001.2054)。这里用五个副本和中心组成的图证明五条边的定向延拓结论，再用三个边割确定四度点处可以采用的配对。对照页可查看[一个 6 阶重图的全部 100 个全非零模 3 流](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-6.4-ktable)。

[习题 6.4.7](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#problem-6.4.7) 在第 284 页印为 6.3.7。证明参考 Matt DeVos、Jessica McDonald 和 Kathryn Nurse 的论文 [Another proof of Seymour’s 6-flow theorem](https://arxiv.org/pdf/2302.08625) 中的定理 2。项目按边数归纳，允许图不连通。在每个连通分支中，若仅有一个指定顶点，则要求该点模 3 的净流出量为 0。证明用到第 4.2 节的边形式 Menger 定理和第 6.4 节的模 k 流提升定理。

## 第 7.2 节中 Gray 图的最小阶

[第 298 页的最小阶结论](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.2-least)适用于有限 3 正则半对称简单图，无需假定图连通。取一个连通分支，在它的自同构群中选取奇数阶子群。若该分支的阶小于 54，则只需考虑[顶点轨道间的十四种关联矩阵](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.2-leastframes)。为每个边轨道选取代表边后，可用轨道编号和群元素给每条边编号。Lean 核验了 [5298 组取值](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.2-leastcensus)。其中 5250 组可用换边后回到起始边的走法数排除。余下 48 组中，10 组不连通，38 组有交换两部的自同构。图 7.12(b) 的 Gray 图达到下界。

若要求图连通，仍然有[阶任意大的 3 正则半对称简单图](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.2-manycover)。对每个大于 3 的素数 p，从 Gray 图出发，沿链逐边记录净经过次数，模 p 取余，所得连通图的阶为 54p²⁸。证明用 Sylow 定理排除交换两部的自同构。[沿一个 8 圈走一周](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.2-manylaps)后，原图中的位置与起点相同，新图中对应的顶点却不同。

## 第 7.3 节的点可迁非 Cayley 图

第 308 页指出 Petersen 图是阶最小的点可迁非 Cayley 图。按第 304 页要求 S 非空的定义，还须排除无边图。[最小阶证明](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.3-minimum) 适用于简单有向图和简单无向图。素数阶、素数平方阶和素数立方阶情形的证明参考 Ming-Yao Xu 的论文 [A Note on Permutation Groups and Their Regular Subgroups](https://doi.org/10.1017/S1446788708000967) 中的命题 1 和 5。项目先选取极小传递子群，再用 Frattini 子群和点稳定子给顶点编号。对 6 阶图，证明利用两个 3 点轨道，将问题化为检查 1024 张邻接表。

## 第 330 页的 Higman–Sims 图与单群

[Higman–Sims 图](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.4-hsgraph)的构造可对照 [A. E. Brouwer 的说明](https://aeb.win.tue.nl/graphs/Higman-Sims.html)。项目给出完整邻接表，用 Lean 核验 22 个点和 77 个六元集组成的 Steiner 系统 S(3,6,22)。借助 pynauty 搜索自同构后，将十个顶点置换写入 Lean。Lean 逐对检查邻接关系，再用轨道和稳定子群[确定自同构群的阶并证明其偶置换子群为单群](https://htmlpreview.github.io/?https://github.com/wxy460/xu-graph-theory-lean/blob/site/targets.html#text-7.4-hsgroup)。本地构建无需安装 pynauty。

## 怎样理解进度

| 标记 | 含义 |
| --- | --- |
| 仅索引 | 已登记位置，尚无对应代码。 |
| 已定义或构造 | 已给出定义、数据或具体构造。 |
| 仅陈述 | 已将命题形式化为 `Prop`，尚未给出证明。 |
| 部分完成 | 只证明了部分结论，或仍需补充假设、转换模型。 |
| 已证修正版 | 按项目采用的定义，原题需要修正。条目列出具体差异和已证版本。 |
| 已证明 | 所列命题已有 Lean 证明。 |

Lean 检查形式化陈述及其证明。陈述是否忠实表达了教材原意，仍需对照教材核实。一个条目可以关联多个声明，同一声明也能用于多个条目。

## 在本地核验

安装 Git、Python 3.10 或更高版本及 [elan](https://github.com/leanprover/elan)，然后运行以下命令。

```sh
git clone https://github.com/wxy460/xu-graph-theory-lean.git
cd xu-graph-theory-lean
lake exe cache get
python3 -m unittest discover -s tests -v
python3 scripts/build.py
python3 tests/check_site.py -v
```

[工具链](lean-toolchain)固定为 Lean 4.29.0，[依赖清单](lake-manifest.json)记录 mathlib 等依赖的提交。只检查 Lean 库时运行 `lake build`。完整构建还会从 Lean 环境导出声明及其源码位置，核对条目标识、页码和证明状态，生成 `_site/targets.html` 和 `_site/catalog.json`。

项目禁止用 `sorry` 或 `admit` 跳过证明。核验程序调用 Lean 的 `CollectAxioms.collect`，在内核环境中遍历关联声明的依赖，沿依赖关系反向求出每个声明使用的公理。只允许使用 `propext`、`Quot.sound` 和 `Classical.choice`。设置 `XUGRAPH_CROSSCHECK=1` 可再逐条调用 `collectAxioms` 核对结果。推送到 `main` 后，[GitHub Actions](.github/workflows/) 在核验成功后更新 `site` 分支。

针对第 4.7 节的枚举证明，GitHub Actions 先用 Lake 检查需要重新编译的模块。各批共用的模块只编译一次，再将互不依赖的证明分配给至多 16 台 Linux 运行器。[分批构建脚本](scripts/lean_batches.py) 按文件大小分配各批任务。合并各批结果后，仍运行全书的 `lake build`，并逐条核对公理依赖和对照页。在本地运行 `python3 scripts/build.py` 即可完成全书构建，无需手动分批。

### 在浏览器中检验对照页

完成本地构建后，可在 Python 虚拟环境中安装 Playwright，并运行与 GitHub Actions 相同的浏览器测试。已安装 Google Chrome 时，最后两条命令可换成 `python3 tests/check_browser.py --channel chrome`。

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r tests/browser/requirements.txt
python3 -m playwright install chromium --only-shell
python3 tests/check_browser.py
```

默认在 320 和 1340 像素两种宽度下逐条核对题名、页码、证明状态、Lean 源码、类型、公理依赖和源码行号，检查图示宽度，并验证检索和翻页功能。测试程序在内存中生成空白 PDF，用于核对纸书与 PDF 的页码换算，无需教材文件。随后在 1340 像素宽度下运行七章的交互测试。

可用 `--chapter 7 --width 390` 在 390 像素宽度下运行第七章的交互测试，但逐条核对仍覆盖全书。加上 `--url` 和对照页网址即可复测线上版本，用 `--revision` 指定预期的源码提交号前缀。线上测试跳过 PDF 文件选择。

## 怎样增加条目

1. 在 [章节目录](catalog/sections.tsv)和[条目清单](catalog/targets.tsv)中核对纸书页码、类型和编号。无统一编号的定义按术语定位。保留已有的 `id`，以免旧链接失效。
2. 在 [XuGraph](XuGraph/) 相应章节编写声明，由 [XuGraph.lean](XuGraph.lean) 直接或间接导入。图的顶点集非空。用独立的边类型区分重边，用有序对或无序对表示端点。转用 mathlib 的 `SimpleGraph` 时需说明简化条件。
3. 在 `declarations` 列填写以空格分隔的完整声明名，在 `note` 中写明假设、结论及与原书的差异，按进度填写 `state`。依次运行单元测试和完整构建，检查对照页。

对照页的组织方式参考 [Algebraic Combinatorics](https://faabian.github.io/algebraic-combinatorics/targets.html) 和 [Terence Tao 的 Analysis I 形式化项目](https://github.com/teorth/analysis)。
