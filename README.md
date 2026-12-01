# 稳定性文章定理 1 · Lean 4

[哪些几何结果作为公理，哪些结论已有 Lean 证明](ASSUMPTIONS_AND_PROOFS.md) · [中文版 PDF](AF_Stability_Lean_Guide.pdf)（[LaTeX](AF_Stability_Lean_Guide.tex)） · [English PDF](AF_Stability_Lean_Guide_English.pdf) ([LaTeX](AF_Stability_Lean_Guide_English.tex)) · [证明依赖索引](docs/proof-dependencies.tsv)

入口是 `AFStability/TheoremOne.lean` 中的 `AFStability.theoremOne : AFStability.TheoremOne`。定理的量词见 `AFStability/Statement.lean`。证明适用于每个临界凸体组，包含二维、低维参考凸体，以及多个最大临界块含有非多面体的情形。

给定参考凸体组 C，先选择一个非负常数 K。给定满足 V(f,B,C) = 0 的虚凸体 f，再选一个平移向量和每个最大临界块上的一个退化函数。这组修正对所有包含于闭单位球的测试凸体 X 同时成立。混合体积由欧氏体积的极化定义，混合面积测度由支撑函数积分恒等式刻画。虚凸体采用支撑函数的有限实系数线性组合表示。

## 复核

需要 Lean `v4.30.0-rc2` 和 mathlib 提交 `0e1cdf652df62e1905844004bdfcf0e9477cf216`，版本已写入工程配置。在工程根目录运行

```sh
lake build
lake env lean CheckStability.lean
lake env lean AuditTheoremOne.lean
```

`CheckStability.lean` 单独展开最终定理的量词，检查主要声明均为 theorem，并对其传递公理依赖逐名检查。Lean 的标准基础公理为 `propext`、`Classical.choice`、`Quot.sound`。工程引用的几何结果来自等号文章 Part I（第 2–5 节），其余证明都在随附源码中。

`AuditTheoremOne.lean` 从 `theoremOne` 的证明项直接递归遍历项目声明，并检查外部 mathlib 声明的公理依赖。此次核对实际到达了 2,400 个项目定理的证明体，19 条 Part I 几何输入逐项匹配。

## 证明入口

以下文件名均相对于 `AFStability/`。有些原文引理由多个 Lean 定理共同实现。

| 文章中的步骤 | Lean 声明或文件 | 证明的内容 |
| --- | --- | --- |
| 内在对偶，引理 1.2 | `Duality.lean` 中的 `intrinsic_duality` | 内在支撑函数到线性函数空间的加权距离估计 |
| 共同的原始空间，引理 1.3 | `Normalization.lean`、`OneBlockInner.lean` | 变动一个临界块时同时消去所需的混合矩 |
| 有限求积，引理 1.4–1.6 | `Quadrature.lean`、`QuadratureMeasure.lean`、`OneBlockSamples.lean` | 有限原子替换匹配指定的连续函数矩，保留重心及迹估计 |
| 球面图与能量，引理 1.7 | `GraphAllDirections.lean`、`GraphCanonicalEnergy.lean`、`GraphPolytopalFormula.lean` | 每个单位方向的非空连通图、统一有限正边权集、顶点和边数界、射线方向；用于选样的有限支撑多面体替换的精确积分恒等式与赤道估计 |
| 单块统一选样，引理 1.8 | `TheoremOne.lean` 中的 `lemmaOneEight` | 对块外多面体的替换取得统一的稳定性常数 |
| 替换估计，命题 1.9；等号文章命题 7.1 | `FixedBlocks.lean` 中的 `propositionOneNine`、`equalitySevenOne` | 显式控制放大块外凸体时稳定性常数的变化，允许块外凸体取极限 |
| 单异常块，命题 1.1 | `TheoremOne.lean` 中的 `propositionOneOne` | 至多一个最大临界块含有非多面体时的完整结论 |
| 两块比较、拼接及选样，第 2 节 | `GluingComparison.lean`、`GluingCorners.lean`、`GluingFromPartI.lean` | 从三个实际替换出发构造共同修正，完成按异常块数的归纳 |
| 定理 1 | `TheoremOne.lean` 中的 `theoremOne` | 一般临界凸体组的稳定性估计 |

图能量恒等式在 `OneBlock.canonical_graph_energy` 中使用原文的边权。纤维能量积分前的系数是 `1 / ((n − 1) · choose(n − 2, |α|))`。对每个单位方向构造连通图的独立定理是 `Graph.PolytopeVertices.all_direction_graphs`。主定理调用的接口 `oneBlockCharts` 只提取引理 1.8 用到的估计。

## 直接引用的 Part I 结果

| 出处 | 工程中的几何输入 |
| --- | --- |
| 第 2 节，特别是 (2.2)–(2.5) 和 Fact 2.1 | 混合面积测度的积分表示、弱连续性、混合体积的单调性及维数判据、§2.2 式 (2.3) 之前的局部性、§2.3 式 (2.4) 的支撑包含以及投影乘积公式 |
| 第 3 节，特别是定理 3.3 | 平移及退化函数生成核元素，多面体组的等号刻画 |
| 第 4 节，特别是引理 4.1 | 内在面积测度，Minkowski 存在定理及有限支撑时的多面体实现，混合体积对内在测度的密度表示 |
| 第 5 节，特别是 (5.2) | 相容法扇上的支撑、暴露面给出的原子质量，以及暴露面所在超平面里的 Alexandrov–Fenchel 不等式与 Minkowski 线性 |

精确的几何声明名单在 `CheckStability.lean` 的 `partI` 列表中，等号文章命题 7.1 的证明在 `FixedBlocks.lean`。随附的 `AFPart2/` 存放本工程复用的凸几何定义和已证引理。
