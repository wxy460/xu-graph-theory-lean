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

## 怎样增加条目

1. 在 [章节目录](catalog/sections.tsv)和[条目清单](catalog/targets.tsv)中核对纸书页码、类型和编号。无统一编号的定义按术语定位。保留已有的 `id`，以免旧链接失效。
2. 在 [XuGraph](XuGraph/) 相应章节编写声明，由 [XuGraph.lean](XuGraph.lean) 直接或间接导入。图的顶点集非空。用独立的边类型区分重边，用有序对或无序对表示端点。转用 mathlib 的 `SimpleGraph` 时需说明简化条件。
3. 在 `declarations` 列填写以空格分隔的完整声明名，在 `note` 中写明假设、结论及与原书的差异，按进度填写 `state`。依次运行单元测试和完整构建，检查对照页。

对照页的组织方式参考 [Algebraic Combinatorics](https://faabian.github.io/algebraic-combinatorics/targets.html) 和 [Terence Tao 的 Analysis I 形式化项目](https://github.com/teorth/analysis)。
