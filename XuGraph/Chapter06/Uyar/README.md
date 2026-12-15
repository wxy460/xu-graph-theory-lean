# 将习题 6.2.10(d) 中的常数 2 放宽到 3

本目录的 6 个 Lean 文件取自 Ali Uyar 的预印本 Total Coloring with Δ + 4 Colors: An Elementary Deterministic Proof in Lean 4 随附的代码。原始归档见 [Zenodo](https://doi.org/10.5281/zenodo.25112355)。文稿采用 CC BY 4.0 许可，Lean 代码采用 Apache 2.0 许可。本目录保留了原始代码的[许可证](LICENSE)。

原项目使用 Lean 和 Mathlib 4.35.0。这里按本项目的 4.29.0 版本调整了导入、命名空间、类型标注、重写引理以及关系的传递性与反自反性实例。各文件保留原有英文注释。原项目还给出了 Vizing 定理的证明，而本项目沿用第 6.2 节已完成的证明。

[TotalExtension.lean](../TotalExtension.lean) 将教材中由边编号给出的颜色写成关于两个端点的对称函数，依次处理原边染色的各颜色类，给暂时擦去颜色的边指定方向，再用三种新颜色补全边染色。最后将结果按边编号写回，并证明用到新颜色的边可一一对应到部分原有冲突顶点，且每条边都与所对应的顶点关联。

[TotalCapacity.lean](../TotalCapacity.lean) 中的例子取自 Uyar 预印本第 6 节。前五条边各与一个端点同色，依次擦去颜色并从同色端点向另一端定向。另四条边的颜色均为 6。处理颜色 6 后，按哪些边染成 6 和未染色边的方向区分，共有 6 种满足条件的选法。每种选法各给出一个用颜色 7、8、9 补全的全染色。

[source.tsv](source.tsv) 各列依次为文件名、原文件的 SHA-256 和适配后文件的 SHA-256。下载 [Zenodo 归档](https://zenodo.org/records/25112355/files/total-coloring-delta-plus-four-lean4-artifacts.zip?download=1) 后，在仓库根目录运行以下命令即可核对原文件。

```sh
XUGRAPH_UYAR_ARCHIVE=total-coloring-delta-plus-four-lean4-artifacts.zip python3 tests/test_uyar.py
```
