# 四色定理证明的来源与本项目改动

本目录收录 Robert D. Barish 主持的 [FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446) 项目在提交 `20fa34599f5189dd569d96dd22f306c94ab1c446` 中的证明。该项目将 Georges Gonthier 等人的 Coq 证明移植到 Lean 4，上游[署名](NOTICE)与许可证（[Apache-2.0](LICENSE)、[CeCILL-B](LICENSES/CeCILL-B.txt)）随代码保留。组合证明采用 Robertson、Sanders、Seymour 和 Thomas 的 633 个构形与放电规则。

上游使用 Lean 4.35.0-rc2，本项目使用 Lean 4.29.0。为保持教材各章依赖一致，调整了部分模块的导入路径、定理名称、改写步骤和类型标注，改动文件均在文件头标明。将 `Solution.lean` 移至 [FourColor/MapTheorem.lean](FourColor/MapTheorem.lean)，[FourColor.lean](FourColor.lean) 仅导入该模块。633 个构形的核验证明文件均与上游一致。[源码路径和 SHA-256 校验值](source.tsv)列出每个文件的上游版本和本地版本。

本项目以 `FourColor.RealPlane.four_color_finite` 为起点，将平图的每个面视为实平面中的[连通开区域](../XuGraph/Chapter06/FourRegions.lean)，证明有公共边的两个不同面[相邻](../XuGraph/Chapter06/FourAdjacency.lean)，再将区域染色限制到各面的代表点。由此得到[面四色定理](../XuGraph/Chapter06/FourColorTheorem.lean)，进而推得无环平面图的点四色定理与 Tait 猜想的结论。

证明中生成有限计算证书的元程序与教材代码分开编译，所生成的证明项由 Lean 内核检验。项目导出对照页时逐条收集各声明所依赖的公理，同时核对四色定理及其推论的公理依赖。
