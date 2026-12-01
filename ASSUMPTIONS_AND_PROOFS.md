# Alexandrov–Fenchel 稳定性定理的 Lean 证明

## 定理 1 与它的假设

在 *Stability in the Alexandrov–Fenchel inequality* 中，定理 1 是一个对所有测试凸体同时成立的 $L^1$ 估计。Lean 从等号文章 *Equality cases of the Alexandrov–Fenchel inequality* 的 Part I（第 2–5 节）直接引用 19 条几何结果，并证明从这 19 条结果到稳定性定理 1 的推导。下文的论文编号采用本工程所对应的稿本。

**定理 1。** 设 $n\ge2$，$B$ 为欧氏单位球，$\mathcal C=(C_1,\ldots,C_{n-2})$ 为临界凸体组。记 $\mathcal A$ 为它的最大临界块族。存在 $K_{\mathcal C}\ge0$，使得对每个满足 $V_n(f,B,\mathcal C)=0$ 的虚体 $f$（两个支撑函数之差），都存在 $s\in\mathbb R^n$ 和各块上的退化函数 $\chi_\alpha$，使每个凸体 $X\subseteq B$ 都满足

$$
\int_{S^{n-1}}\!\left| f(u)-\langle s,u\rangle-\sum_{\alpha\in\mathcal A}\chi_\alpha(u)\right|\,dS_{X,\mathcal C}(u)
\le K_{\mathcal C}\sqrt{-V_n(f,f,\mathcal C)}.
$$

常数在选择 $f$ 之前确定。平移和全部退化函数在选择 $X$ 之前确定。主声明为 `AFStability.theoremOne : AFStability.TheoremOne`。[`TheoremOne`](AFStability/Statement.lean#L22) 给出命题，[`theoremOne`](AFStability/TheoremOne.lean#L39) 给出证明。

**“临界”和“退化”的具体含义。** 对指标集 $I$，令 $E_I$ 为各 $C_i-C_i$（$i\in I$）生成的线性空间。临界性要求每个非空 $I$ 都满足 $\dim E_I\ge |I|+1$。取等且按包含关系极大的 $I$ 就是最大临界块。对这样的块 $\alpha$，$\chi_\alpha=h_M-h_N$，其中 $M,N\subseteq E_\alpha$ 且 $V_{E_\alpha}(M,\mathcal C_\alpha)=V_{E_\alpha}(N,\mathcal C_\alpha)$。参见 [`Critical`](AFPart2/Geometry.lean#L75) 和 [`Degenerate`](AFPart2/Geometry.lean#L121)。

**如何读这份清单。** 接下来的三节穷尽工程中主定理实际使用的几何公理。之后按稳定性论文的证明顺序列出已证结果。在工程内的 Markdown 版中可点击声明名跳到源码。完整证明依赖见随工程提供的 [逐定理索引](docs/proof-dependencies.tsv)。Lean 同时使用 mathlib 中已有的定理及其标准逻辑基础。


## 直接引用 · 混合体积与面积测度

下列 19 个声明在源码中均为 `axiom`，完整名称均以 `AFStability.PartI.` 开头。记 $Q_{\mathcal C}(f,g)=V_n(f,g,\mathcal C)$。下列编号只用于查阅本清单。

**01　混合面积测度的存在。** 对每个参考组 $\mathcal C$ 和凸体 $X$，存在有限正测度 $S_{X,\mathcal C}$，使每个凸体 $K$ 都满足 $\int h_K\,dS_{X,\mathcal C}=nV_n(K,X,\mathcal C)$。等号文 §2.1，式 (2.2)。[`exists_area`](AFStability/PartI.lean#L14)

**02　弱连续性。** 固定 $X$。若参考组的每个槽按 Hausdorff 距离收敛，则相应的 $S_{X,\mathcal C_j}$ 弱收敛于 $S_{X,\mathcal C}$。等号文 §2.1，式 (2.2) 后。[`weak_area`](AFStability/ApproximationLimit.lean#L16)

**03　非负性及严格正的维数判据。** 凸体的混合体积非负，严格正当且仅当每个非空子组的 Minkowski 和的仿射维数至少是该子组的大小。这里的子组允许包含两个测试槽中的任意槽。等号文 §2.1、§2.3 的 Fact 2.1。[`dimension_criterion`](AFStability/PartI.lean#L24)

**04　单调性。** 若 $X\subseteq Y$，则对每个凸体 $T$，有 $Q_{\mathcal C}(X,T)\le Q_{\mathcal C}(Y,T)$。等号文 §2.1，式 (2.1) 后。[`monotone`](AFStability/PartI.lean#L30)

**05　凸体的 Alexandrov–Fenchel 不等式。** $Q_{\mathcal C}(X,X)Q_{\mathcal C}(Y,Y)\le Q_{\mathcal C}(X,Y)^2$，其中 $X,Y$ 为凸体。等号文式 (1.1)，Part I 的 §5.2 使用这一经典不等式。[`body_AF`](AFStability/PartI.lean#L34)

**06　局部性。** 若虚体 $p,m$ 对应的函数均非负，且在球面的每一点至少有一者为零，则 $Q_{\mathcal C}(p,m)=0$。等号文 §2.2，推导式 (2.3) 时所用的局部性。[`locality`](AFStability/PartI.lean#L38)

**07　球给出最大的支撑。** 每个凸体 $X$ 均满足 $\operatorname{supp} S_{X,\mathcal C}\subseteq\operatorname{supp}S_{B,\mathcal C}$。等号文 §2.3，式 (2.4)。[`maximal_support`](AFStability/PartI.lean#L41)

由这些输入，Lean 证明了混合面积测度的唯一性 [`isArea_unique`](AFPart2/AreaUniqueness.lean#L71)，并由 06 推出了式 (2.3) 的虚体恒等式 $Q_{\mathcal C}(|f|,|f|)=Q_{\mathcal C}(f,f)$。[`virtual_abs_self`](AFPart2/VirtualLattice.lean#L95)


## 直接引用 · 投影与内在测度

**08　投影乘积公式。** 若 $d=|I|+1=\dim E$，$Y\subseteq E$，并且 $i\in I$ 时 $C_i$ 的方向空间包含于 $E$，则有

$$
V_n(Y,Z,\mathcal C)=\binom nd^{-1}
V_E(Y,\mathcal C_I)\,V_{E^\perp}(P_{E^\perp}Z,P_{E^\perp}\mathcal C_{I^c}).
$$

内在因子中的凸体可先平移到 $E$，块外凸体逐个投影。等号文 §2.3，式 (2.5)。[`saturated_projection`](AFStability/BlockProjection.lean#L19)

**09　内在混合面积测度的存在。** 给定最大临界块 $\alpha$，在 $E=E_\alpha$（$d=\dim E$）的单位球面上存在 $\xi$，对所有 $K\subseteq E$ 满足 $\int h_K\,d\xi=d\,V_E(K,\mathcal C_\alpha)$。等号文 §2.1 的式 (2.2) 应用于 $E$，§4 采用这一测度。[`intrinsic_area_exists`](AFStability/IntrinsicPartI.lean#L25)

**10　多面体块的内在测度有有限支撑。** 若 $\alpha$ 中的每个参考体都是多面体，则由 09 刻画的内在测度有有限支撑。等号文 §§2.1、5.1 的多面体面面积公式及其极化。[`intrinsic_area_finite_of_polytopes`](AFStability/IntrinsicPartI.lean#L30)

**11　Minkowski 存在定理。** 在 $d\ge2$ 维欧氏空间，球面上的有限正测度若一阶矩为零，且支撑张成整个空间，则它是一个满维凸体的表面积测度。等号文 §4 开头。[`minkowski_intrinsic`](AFStability/IntrinsicPartI.lean#L35)

**12　有限支撑的 Minkowski 解为多面体。** 若满维凸体 $A$ 的表面积测度有有限支撑，则 $A$ 是多面体。等号文 §4 开头的离散 Minkowski 定理及平移意义下的唯一性。[`finite_surface_polytope`](AFStability/GluingCoordinate.lean#L16)

**13　更换临界块时的固定密度。** 固定块外的参考体以及测试凸体 $K,X$。存在同一个 $E_\alpha$ 上的虚体 $r$，满足 $V_n(K,X,\mathcal T)=\int r\,d\xi_{\mathcal T_\alpha}$。量词包括原来的块，以及将全块替换成同一满维内在凸体的 $|\alpha|$ 个副本。等号文**引理 4.1 的第一项**。[`critical_volume_density_4_1`](AFStability/IntrinsicPartI.lean#L102)

由 08 和内在积分表示，Lean 推出式 (2.6) 所需的配对公式。内在测度的一阶矩为零也有单独证明。[`volume_projection_2_6`](AFStability/IntrinsicPartI.lean#L59)、[`intrinsic_area_centered`](AFStability/IntrinsicPartI.lean#L171)


## 直接引用 · 等号与多面体的暴露面

**14　平移与退化函数给出核元素。** 对临界组 $\mathcal C$，若虚体 $r$ 在整个球面上等于一个线性函数加上各最大临界块的退化函数之和，则对每个虚体 $g$ 有 $Q_{\mathcal C}(r,g)=0$。等号文 §3.3。[`expression_kernel`](AFStability/PatchGeometry.lean#L14)

**15　多面体组的核刻画。** 若临界参考组 $\mathcal P$ 全由多面体组成，且对每个虚体 $g$ 有 $Q_{\mathcal P}(f,g)=0$，则 $f$ 在 $\operatorname{supp}S_{B,\mathcal P}$ 上等于一个线性函数加上各块的退化函数。等号文定理 3.3（Shenfeld–van Handel 的多面体等号定理）。[`polytopal_equality`](AFStability/PolytopalBase.lean#L14)

**16　相容法扇上的支撑。** 若满维多面体 $R$ 的法扇细分每个参考体的法扇，则 $S_{R,\mathcal C}$ 的支撑包含于 $R$ 的各刻面外单位法向量构成的集合。等号文 §5.1。[`support_of_compatible`](AFStability/PolytopalBase.lean#L20)

**17　多面体混合面积测度的原子质量。** 在任意 $m\ge2$ 维欧氏空间中，$m-1$ 个多面体的混合面积测度满足支撑函数积分表示，有有限支撑，且方向 $u$ 处的质量为

$$
S_{P_1,\ldots,P_{m-1}}(\{u\})
=V_{u^\perp}\big(F(P_1,u),\ldots,F(P_{m-1},u)\big).
$$

暴露面平移到 $u^\perp$ 计算。等号文 §2.1 式 (2.2)、§5.1 式 (5.2)。[`polyhedral_area`](AFStability/GraphPartIFaceLaws.lean#L23)

**18　共同法扇上的面求和公式。** 对任意测试凸体 $X$，将 $h_X$ 乘以各法向处的面混合体积并求和，得到 $nV_n(X,K,L,\mathcal D_{\setminus b})$。这里 $K,L$ 为共同法扇上的多面体，保留的参考槽也与该法扇相容。这是 (2.2) 和 (5.2) 的积分形式，在工程中另列为输入。[`convex_face_law`](AFStability/PatchGeometry.lean#L19)

**19　面混合体积的基本性质。** 在 $u^\perp$ 固定其余暴露面，对两个真实凸体的暴露面所作的混合体积配对满足非负性、AF 不等式，以及第一槽的 Minkowski 可加性和正齐次性。等号文 §§2.1、5.1–5.2。[`face_volume_laws`](AFStability/PatchGeometry.lean#L26)

这里的 19 是 Lean 实际引用的声明数。例如，17 和 18 都用到 (5.2)。第 15 项给出多面体组的等号刻画。工程另外证明了多面体组的定量稳定性。[`polytopal_stability`](AFStability/RegularRefinement.lean#L54)


## 已证明 · 一个最大临界块与多面体替换

称含有至少一个非多面体参考体的最大临界块为异常块。下列编号属于稳定性文章，个别条目标明等号文章编号。链接指向论文论证在工程中的主要入口。

**引理 1.2–1.3　内在对偶与共同归一化。** 1.2 由所有块替换上的配对消失，推出内在函数到线性函数的加权 $L^1$ 距离估计，相应几何数据也在工程中构造。1.3 从 $f$ 中扣除块上的修正，使所需混合矩对所有替换同时为零，并控制能量损失。[`intrinsic_duality`](AFStability/Duality.lean#L35)、[`mixed_area_duality_family`](AFStability/IntrinsicPartI.lean#L254)、[`normalize_one_block`](AFStability/Normalization.lean#L130)、[`actual_normal_family`](AFStability/OneBlockNormal.lean#L20)

**引理 1.4–1.6　有限求积与迹。** 1.4 将可积的有限维随机向量的期望写成有限凸组合。1.5 构造随机有限原子测度，每个样本保留总质量、一阶矩和二阶矩，其期望恢复原测度。1.6 选出还能匹配事先指定的有限组连续函数积分的样本，并取得在有限集 $U$ 上的迹估计。[`finiteExpectation`](AFStability/QuadratureExpectation.lean#L44)、[`sphereBarycentricQuadrature`](AFStability/QuadratureSphere.lean#L92)、[`finiteCriticalTraces`](AFStability/QuadratureFinite.lean#L48)、[`criticalTraceSampleInputs`](AFStability/OneBlockSamples.lean#L31)

**引理 1.7　纤维图与能量。** 设块外参考体都是多面体，记 $B_{E_\alpha}=B\cap E_\alpha$。对 $E_\alpha$ 中每个单位向量 $v$ 构造非空连通图。顶点半径、边数和顶点数有统一界，正边权取自固定有限集，射线方向属于 $U=\operatorname{supp}S_{B_{E_\alpha},\mathcal C}$。对内在测度 $\lambda$ 有限支撑的多面体替换，若 $z|_U=0$，则

$$
-nV_n(z,z,\mathcal C_\lambda)=q_{0,\lambda}(z)+
\frac{\int q_v\big(z(v+\cdot)\big)\,d\lambda(v)}
{(n-1)\binom{n-2}{|\alpha|}}.
$$

左端的负号以及右端的二项式均保留了原文的归一化。赤道边权与固定参考替换一致时，还得到赤道部分的 $L^1$ 估计。[`all_direction_graphs`](AFStability/GraphAllDirections.lean#L60)、[`canonical_graph_energy`](AFStability/GraphCanonicalEnergy.lean#L62)、[`canonical_equatorial_bound_of_weights`](AFStability/GraphCanonicalEnergy.lean#L107)

**引理 1.8 与命题 1.1。** 设块外参考体都是多面体。先固定仅依赖于参考组的稳定性常数 $K$，再对任意指定的有限组连续函数，选出一个匹配全部积分并满足该常数估计的替换。再放宽块外参考体并取极限，得到至多有一个异常块的完整结论。[`lemmaOneEight`](AFStability/TheoremOne.lean#L22)、[`selected_of_polytopal_outside`](AFStability/OneBlockLift.lean#L42)、[`propositionOneOne`](AFStability/TheoremOne.lean#L27)

**命题 1.9 与等号文命题 7.1。** 从临界多面体组出发，固定最大临界块，放大其余参考体，仍可控制稳定性常数。命题 1.9 将该常数控制为 $O_{M,\mathcal P}(1+K)$，其中对 $\mathcal P$ 的依赖由原文指定的混合体积正下界控制。这两条定量结果均有证明。[`propositionOneNine`](AFStability/FixedBlocks.lean#L20)、[`equalitySevenOne`](AFStability/FixedBlocks.lean#L30)


## 已证明 · 多个异常块与一般定理

**引理 2.1　同时归一化两个块。** 对两个不同的最大临界块 $\alpha,\beta$，构造共同的修正，使所需混合矩在各替换下同时消失，并以原始亏量控制修正前后的误差和能量。[`normalize_two_blocks`](AFStability/Normalization.lean#L167)

**引理 2.2　比较两个迹测度。** 设 $w$ 是一个线性函数加上未替换块的退化函数之和。扣除由 $s_\beta\in E_\beta$ 给出的线性函数后，用一个块对应的测度上的 $L^1$ 范数控制另一个块上的误差。Lean 分别证明具体测度之间的比较以及线性部分在弱收敛邻域的统一控制，选样时通过可数覆盖取得归纳所需的统一常数。[`ComparisonGeometry.compare`](AFStability/GluingComparison.lean#L54)、[`linearControl`](AFStability/Gluing.lean#L79)、[`selectOnCountableCover`](AFStability/GluingSelection.lean#L16)

**引理 2.3　拼接三个修正。** 分别在只换 $\alpha$、只换 $\beta$、同时更换两块的三个凸体组上取得修正，然后在原组上构造一个共同修正并估计其误差。[`threeCornerGluing`](AFStability/GluingCorners.lean#L75)、[`SampleGeometry.glue`](AFStability/GluingSample.lean#L150)

**引理 2.4 与定理 1。** 从相互独立的随机多面体替换中同时选出三个估计成立的组合。对异常块数作归纳，命题 1.1 给出起点，两个块的替换给出归纳步。当原组有任意多个异常块时，仍得到第一页中的同一个定理。[`selectThree`](AFStability/GluingSelection.lean#L54)、[`PairLaw.estimate`](AFStability/GluingFamily.lean#L49)、[`twoBlockStep_from_partI`](AFStability/GluingFromPartI.lean#L15)、[`theoremOne`](AFStability/TheoremOne.lean#L39)

### 如何核对

在解压后的工程根目录运行

```sh
lake build
lake env lean CheckStability.lean
lake env lean AuditTheoremOne.lean
```

`CheckStability.lean` 展开主定理的量词，并逐名检查主要结论允许使用的公理。`AuditTheoremOne.lean` 从主定理的证明项递归追踪实际依赖。本版的结果为 19 个工程公理和 2,400 个工程定理证明体。mathlib 一侧的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。

[完整证明依赖清单](docs/proof-dependencies.tsv) 按 Lean 模块和完整声明名排序，含私有及自动生成的辅助定理。上面按论文列出的少数配套定理另有独立证明。例如引理 1.7 的所有方向版本可单独调用，主定理只需正质量原子上的图估计。
