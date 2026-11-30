# 满维参照体的 Alexandrov–Fenchel 取等定理

对每个维数 $n≥2$，固定任意 $n-2$ 个内部非空的欧氏紧凸体。若 $V(K,L,\mathbf C)>0$，则 AF 取等当且仅当 $h_K-a h_L$ 在 $S(B,\mathbf C)$ 的整个支撑上等于同一个线性函数，其中 $a>0$。$B$ 为欧氏单位球。

- `AFEquality.paper_unconditional : AFEquality.PaperTheorem` 是封闭主入口。
- `AFEquality.loritz_positive_actual` 直接使用实际的单位球和混合面积测度。`euclideanMixedArea_spec` 与 `euclideanMixedArea_unique` 以所有紧凸测试体的积分公式刻画该测度。
- `AFEquality.proportional_areas_common_translation` 在已知两测度之比时，证明同一比例给出整个支撑上的共同平移。单独导入模块 `AFEquality.ProportionalAreas`。
- `AFEquality.ball_point_zero_branch` 验证球与单点导致的零混合体积反例。满维参照体的假设只约束参照组，测试体允许退化。
- 证明所用的高维面积公式由 `finite_area_next` 从低一维推出，二维基例及几何取等归约均在工程中。

## 复核

使用 elan，解压后进入 AFLean。工程锁定 Lean 4.19.0 和 mathlib v4.19.0。首次运行需取得依赖。

```sh
lake exe cache get
sh verify.sh --full
lake env lean -DwarningAsError=true checks/ClosedEuclideanTarget.lean
lake env lean -DwarningAsError=true checks/PolarizedVolumeTarget.lean
lake build AFEquality.ProportionalAreas
lake env lean -DwarningAsError=true checks/ProportionalAreasTarget.lean
lake env lean -DwarningAsError=true checks/ManuscriptTarget.lean
lake env lean --run checks/ReplayClosed.lean
```

英文稿定理 1.1 的所有测试体版本、比例唯一性及推论 6.1 的指定比例版本见 `checks/ManuscriptTarget.lean`。

完整验收脚本检查声明的精确类型和传递公理依赖。附加检查分别展开任意维主定理、从 Lebesgue 体积写出的混合体积极化公式，以及指定比例的四维结论。最后一条命令从外部依赖重新构建内核环境，逐模块重新检查主结果所用的证明项。实际运行记录见 `verification.txt`。

## 论文与 Lean 声明

以下分模块记录早期证明入口及各自的前提。任意维数的最终入口和适用条件见上文。


| 位置 | 核心声明 | 具体覆盖范围 |
|---|---|---|
| 引理 2，式 (4)、(5) | `primitiveGram`、`formSchwarz`、`changeDirection`、`radical_of_normalized` | 对实向量空间上的对称双线性型，由原始子空间上半负定推出 Gram 界、配对估计及零向量消灭全型。正指标条件本身须在混合体积型上验证。 |
| 引理 4，式 (7)、(8) | `absDirichletEnergy` | 用梯度的几乎处处链式法则得到能量不变。球面 Sobolev 链式法则和混合体积的一阶积分表示在论文中证明或引用。 |
| 式 (10)、(14)，附录 B | `bochner3`、`disc3_reference_pos`、`bochner4_integral` | 从三阶行列式极化出发，证明同时合同标准形、平方和公式及正分母。对可积矩阵场用该结果得到带符号密度的积分界。适用环境维数为四。 |
| 引理 5，式 (11)–(14) | `spectralTruncation`、`oneReplacement` | 对可求和的谱权重证明截断估计。对同一实向量空间的两个型，从原始正方向、配对、能量和绝对值恒等式导出正、反向估计及可用于迭代的 `StepData`。 |
| 第 5 节及附录 A | `commonFit`、`WeakData.translatedLimit`、`estimateFromApproximation` | 从固定连续测试函数的弱收敛和一致逼近出发，推出平移随序列变化的积分极限。由有限次替换、终点界、强制性和紧性得到带显式迭代常数的定量结论。 |
| 第 6 节 | `mixedQ_point`、`centroid_of_representation`、`pairFromFit`、`zeroOnSupport` | 从 Lebesgue 体积平移不变性证明单点混合体积为零，由积分表示推导重心为零。从真实球面紧性推出可积性，并把残差的零积分提升到整个支撑上的逐点等式。 |
| 具体算例 | `rect_equality_iff`、`fourDimensional_equality_iff` | 二维矩形和四维盒族直接使用与全文同一个 `mixedQ`，无需几何实现前提。四维盒族为 $[0,t]\times[0,1]^3$；在比较参数 $a,b$ 和参照参数 $c,d$ 均非负时，差值为 $(a-b)^2/16$。 |
| 附录 C 的测度极限 | `ae_on_support`、`closedSupport_of_weak`、`TestMeasure.of_smooth_summands` | 对光滑测试体给出正测度相加等于球测度的正倍数，以及测度弱收敛和混合体积连续性，即可构造非光滑测试体的 `TestMeasure`。支撑包含和积分表示都是结论，倍数可以无界。 |
| 式 (16) 与附录 C 的平移界 | `segment_support`、`integral_abs_dot`、`WeakData.coercive_of_segment_lower` | 构造实际线段凸体，证明支撑函数等于点积绝对值。从线段混合体积下界与弱收敛推出所有逼近体共用的平移强制性估计。精确系数的投影公式仍是纸笔证明。 |

## 四维微分算子与实际凸体

在 `EuclideanModel.lean` 中，`euclideanBall` 是与 `mixedQ` 使用同一坐标模型的真实单位球。`sphereArea` 将 mathlib 极坐标分解中的球面面积测度搬到单位法向集合 `Dir`，其总质量为单位开球体积的 $n$ 倍。`SphereOperator4.lean` 在 $S^3$ 上给出三个正交单位切向量，证明它们与法向一起能恢复任意向量。以这些向量分别代入环境支撑函数的二阶 Fréchet 导数得到矩阵 $M_F$。这与 Shenfeld–van Handel 论文第 2 节对齐次延拓的限制 Hessian 定义相同。参见 [Mixed volumes and the Bochner method](https://arxiv.org/abs/1811.08710)。

`SmoothPair4` 的输入是两个实际凸体。其环境支撑函数须在球面各点为 $C^2$，切向 Hessian 正定，第一参照体包含单位球。令 $r=h_R$、$D_0=D(M_r,M_r,M_h)$。程序用下式构造微分表达式和权测度，其中 $d\omega$ 可取 `sphereArea 4`。

$$
 \mathcal A F = r\,D(M_F,M_r,M_h)/D_0,\qquad d\mu = D_0\,d\omega/(4r).
$$

| Lean 声明 | 已证明的内容 |
|---|---|
| `tangentHessian_unitBall`、`ballOperator_trace` | 实际单位球的环境支撑函数等于欧氏模，切向 Hessian 为单位矩阵。两个参照体均为单位球时，算子等于切向 Hessian 迹的三分之一。 |
| `sphereOperator_reference`、`sphereOperator_linear`、`SmoothPair4.operator_linear_combination` | 参照函数满足 $\mathcal A r=r$，线性函数满足 $\mathcal A\ell=0$；微分表达式对所有 $C^2$ 测试函数线性。 |
| `symbol_from_quadratic`、`SmoothPair4.uniform_ellipticity` | 在给定点用一个值与一阶导数为零的二次函数计算主符号。对每一对固定光滑参照体，主符号在所有单位切余向量上有严格正下界和有限上界。常数依赖该对参照体。 |
| `SmoothPair4.weighted_pairing`、`SmoothPair4.operatorL2`、`SmoothPair4.canonical_energy` | 构造 $L^2(\mu)$ 中的像，验证 $\int f\mathcal A G\,d\mu=\tfrac14\int f D(M_G,M_r,M_h)\,d\omega$ 及论文 (14) 的曲率密度积分不等式。可积性由球面紧性从 $C^2$ 推出。 |

## 四维体积与曲率积分

对四维非空紧凸集 $K$，用 $h_K$ 表示环境支撑函数，$H_K$ 表示其切向 Hessian。只要求 $h_K$ 在单位方向为 $C^2$。工程已验证
$$
4\operatorname{vol}_4(K)=\int_{S^3}h_K\det H_K\,d\omega.
$$

| Lean 声明 | 已核验的内容 |
|---|---|
| `tangentHessian_support_posSemidef`、`supportGradient_range` | 在每个 $C^2$ 单位方向，支撑函数的切向 Hessian 半正定。对有内点、在所有单位方向可微的凸体，支撑函数的梯度像覆盖整个边界。 |
| `supportCone_jacobian_ray`、`integrate_rays4` | $F_K(ru)=r\nabla h_K(u)$ 的实际雅可比为 $h_K(u)\det H_K(u)$。四维单位球的径向积分给出 $1/4$。 |
| `parallel_volume_arbitrary_origin`、`realVolume_support_det` | 先在有正半径球作为 Minkowski 加数时使用换元，借助平移消除原点位置限制，再令半径趋零。最终单体公式允许曲率退化，也允许凸体无内点。 |
| `C2Body4.actual_mixedQ_symmetrized` | 令 $T(A,B,C,D)=\int h_A D_3(H_B,H_C,H_D)\,d\omega$，四个循环选择支撑函数所在位置所得的四项之和等于 $16V_4(A,B,C,D)$。 |
| `C2Body4.curvature_centroid`、`C2Body4.mixedQ_add_smooth` | 三个 $C^2$ 支撑函数的混合曲率密度具有零重心。由同一公式得到实际混合体积对光滑测试体的 Minkowski 可加性。 |
| `C2Body4.volume_ray_derivative`、`C2Body4.curvature_iff_geometric_first_variation` | 由单体公式和极化得出 $\frac{d}{dt}\big\vert_{0+}\operatorname{vol}_4(K+tX)=4V_4(X,K,K,K)$。工程证明，在 $C^2$ 支撑函数范围内，把这个右导数识别为 $\int h_X\det H_K\,d\omega$，与对所有四体证明 $4V_4(A,B,C,D)=T(A,B,C,D)$ 等价。这两个命题现已分别由 geometric_first_variation 和 actual_mixedQ_curvature 证明。 |

文件 `SmoothSupport4.lean`、`OrdinaryVolume4.lean`、`MixedCurvature4.lean`、`VolumeVariation4.lean` 含上述精确命题。四体单项公式与配对的最终证明见 `FirstVariation4.lean`、`ActualPairing4.lean` 和 `SmoothDensity4.lean`。

## 非光滑极限

`realVolume_continuous` 用分离定理证明内点在 Hausdorff 微扰下仍属逼近体。外部点也有稳定性，凸集边界的 Lebesgue 测度为零。由局部统一有界和控制收敛得到体积连续性，包括极限体无内点的情形。`mixedQ_continuous` 随后由 Minkowski 加法的 Hausdorff 估计及体积的有限差分给出联合连续性。

`virtualSupports_dense` 用闭凸包的支撑函数取最大值，应用格版本的 Stone–Weierstrass 定理证明支撑函数差在球面连续函数中一致稠密。从而 `representsArea_unique` 证明积分表示的唯一性。给定逼近体的有限正表示测度，`existsUnique_area_of_hausdorff` 从 Riesz 表示定理构造极限体唯一的表示测度，`mixedArea_weak_of_hausdorff` 给出原序列的弱收敛。`WeakData.of_hausdorff_bodies` 从各凸体的 Hausdorff 收敛推出支撑函数差的一致收敛，构造原极限引理需要的 `WeakData`。

## 四维混合面积和预解方程

| 声明 | 核验范围 |
|---|---|
| `relative_radial_volume4`、`C2Body4.firstVariation_upper` | 以 Minkowski 泛函确定各方向的积分上限，得到体积第一变分的单侧估计。 |
| `C2Body4.actual_mixedQ_curvature`、`C2Body4.geometric_first_variation`、`SmoothPair4.actual_smooth_pairing` | 用 Minkowski 加数及三次差分消去变分差，证明 $4V(A,B,C,D)=\int h_A D_3(H_B,H_C,H_D)$ 和算子配对。 |
| `outer_approximation4` | 构造 $K\subset T_j\subset K+\epsilon_j B$，其中 $\epsilon_j\to0$。逼近体的支撑函数在单位方向各阶光滑，切向 Hessian 正定。 |
| `existsUnique_mixedArea4`、`mixedArea_on_ball_support4`、`equality_of_fit4` | 对任意四维紧凸体构造唯一混合面积测度，证明集中于球参照测度的支撑，从支撑上的共同平移推出 A–F 取等。 |
| `ground_state_integrand`、`smooth_shift_surjective` | 核验乘积法则消项，并用 Lax–Milgram 从有界强制型、光滑测试配对及弱解正则性导出光滑空间上的满射。 |
| `resolvent_decomposition`、`resolventReplacement`、`normalized_axis_bounds` | 预解方程的精确能量分解给出式 (13)。在所列型与绝对值输入下，对同一函数和所有平移获得式 (11)、(12) 的估计。 |
| `loritz4_of_approximation` | 将真实测度接入双向判据。必要方向保留零初始能量的逼近数据输入。 |

## 光滑绝对值逼近

对光滑球面函数 $w$ 取 $p=(w^2+\varepsilon^2)^{1/2}$。四维命题 `roundedAbs4_hessian` 从齐次延拓的两次 Fréchet 导数给出 $pH_p-wH_w=\varepsilon^2I+(\varepsilon^2/p^2)\nabla w\otimes\nabla w$。`SmoothPair4.rounded_abs_energy` 据此对实际算子证明 $q(p,p)\ge q(w,w)$。`SmoothPair4.absolute_moment_from_homogeneous` 以光滑且正一次齐次测试函数上的 Schwarz 不等式为前提，对实际混合面积测度取极限，得到附录 E 的 (E1)。`SmoothPair4.virtual_signed_bochner` 对任意两个光滑支撑函数之差，将带符号的 Bochner 不等式写成替换前后真实算子配对的比较。`replacement_from_smooth_moments` 由预解方程可解和两个光滑矩界等输入导出同一个 $g$ 的正、反向估计。采用这条路线时可只在光滑函数上使用二次型。

## 四维非光滑极限与至多五个球面帽

任意固定正半径上界均可使用。取连续权 $w_{p,r}(u)=\max(0,r-d(u,p))$，每个中心在实际混合面积测度的支撑中。以下命题可直接从主模块导入。

| Lean 声明 | 核验内容 |
|---|---|
| `nearby_translation_bound4`、`common_fit_limit4`、`fit_unique4` | 极限参照体分别满维时，任意 Hausdorff 逼近的积分误差趋零，就得到整列平移收敛及极限支撑上的唯一平移。 |
| `no_fit_iff_five4`、`no_fit_iff_five_caps4` | 点值与球面帽加权积分都能用至多五项的线性关系检测共同平移是否存在。 |
| `five_caps_error_bound4`、`proportional_obstruction4` | 归一化的不相容关系给出所有平移的误差下界；测度成比例的反例将迫使每条逼近序列的缺陷趋零，而拟合误差最终有同一正下界。 |
| `fit_of_local_smooth_modulus4` | 从四个光滑正曲率凸体上的局部一致误差估计推出比例测度的共同平移结论。该估计作为定理参数明列。 |

## 用重复参照体结束四维替换

附录 G 将旧型 $V(\cdot,\cdot,C,D)$ 的一次修正接到 $V(\cdot,\cdot,D,D)$。`repeated_endpoint_moment` 验证以 Shenfeld–van Handel 引理 6.7 的加权谱隙、加权 Cauchy–Schwarz 界及式 (E1) 推出 (G1) 的标量估计。公开文献中重复参照体的谱隙尚未在本工程中实例化。旧算子的有限谱修正见下节。

## 四维第一次替换与联合能量

`AFEquality.SmoothPair4.first_filtered_replacement` 使用球面上实际的权测度、曲率算子以及光滑凸体的支撑函数差。给定该算子的完整正交特征基、特征值符号、有限谱窗的光滑代表及其对角配对，程序构造同一个修正函数并证明论文 (H1) 与 (H2)。参照体从 $(C,D)$ 换至 $(D,D)$，余项系数为 $1/M$。这些椭圆谱前提明列于声明中。附录 H 的 (H3) 还调用 (E1) 与 (G1)。

旧接口 `absolute_moment_from_smooth` 对所有环境光滑函数要求 Schwarz。`ambient_schwarz_counterexample` 用单位球与 $F(x)=2\|x\|_2-1$ 证实此前提无法满足。球面测试使用正一次齐次延拓。新接口 `absolute_moment_from_homogeneous` 验证正则化保持齐次性，`absolute_moment_from_rounded` 只要求对正则化轨道验证 Schwarz。`absolute_moment_of_spectral_basis` 在正一次齐次域上从完整谱基的对角化与符号推出任意正轴的 Schwarz 及 (E1)。`diagonal_on_virtual` 将同一组对角配对限制到 (H1) 的空间。

## 固定单纯形的有限维替换

附录 I 给出所有满维参照组的一份多面体逼近证明稿。`hull_orthogonality` 从 Lebesgue 体积容斥证明任意维数下正负部正交。`areaFamily.absolute_moment_of_AF` 在真实支撑函数差上由普通 A–F 与标准积分表示推出非光滑绝对矩界；其四维版本 `nonsmooth_abs_moment4` 已有测度存在性。`areaFamily.zero_of_full_axis` 证明满维测试轴的对角质量为零时整个局部型消失。`facet_rows_descend`、`facet_signed_comparison`、`finite_replacement_resolvent` 和 `simplex_facet_fit` 分别处理零行零列、面估计求和、有限方程的联合能量与单纯形面坐标。实际多面体的面算子、共同法扇与这些局部定理的衔接尚未组成无条件几何声明。

## 零权面与真实暴露面

`fan_support_realization` 根据简单完整法扇的顶点及入射法向构造从任意面坐标到真实支撑函数差的线性映射。`fan_realizes_compatible_bodies` 在球面上恢复平移和法扇较粗的多面体。`virtual_face_map` 给出任意维数、任意凸体取暴露面并作线性投影后的唯一线性延拓，唯一性见 `faceRestriction_unique`。`exposed_facet_step` 以两条面求和公式、普通 A–F 及混合面积表示为输入，给出同一个修正函数在全部面上的有符号估计与误差界，零权处精确等于原函数。`facet_iteration_common_translation` 由一步正反向估计和终点给出一个共同的平移，系数显式依赖替换次数。`classical_face_formula_step` 进一步由真实多面体上的一条经典面公式，推出虚支撑函数的两条面恒等式及一步替换。程序从显式顶点数据构造真实多面体生成元，并从 Lebesgue 体积的有限差分证明交换测试位置与参照位置。研究笔记第 39 节列出完整假设。

## 四个连续混合体积与统一常数

`polytope_forward_reverse` 将真实多面体的有符号修正、换轴与绝对矩误差接到同一个修正函数上。`intrinsic_geometric_step` 对归一化能量给出常数 9，以旧、新两种 $T$-质量之比控制反向误差。`telescoping_facet_fit` 将各步比值约消，只留下首次与末次的质量之比。研究笔记第 40 节给出四维两步系数及其适用的测试测度。

## 四维共同法扇与单纯形终点

从 `loritz4_of_recentered_fan` 可以反向检查这一条四维证明链。它从正混合体积、满维参照、普通 A–F、一个固定终点及收敛的共同面数据推出取等的双向刻画。`commonFacetData4_of_vertices` 从顶点、面法向量及真实面公式构造两步所用的同一插值映射。`facetTerminal4_of_face_formula` 从单纯形五个面的经典公式构造终点。`generic_facet_perturbation` 验证有限半空间组微扰时的独立性和面关联。`two_facet_steps4`、`fixed_axis_radical_limit4` 分别给出 476 倍的质量比估计和实际球测试测度的极限。普通 A–F、经典面公式和对每个输入构造整列共同面数据仍作为前提。研究笔记第 41、42 节列出几何实现细节和原文出处。第 43 节的 `fixed_simplex_all_supports` 在任意维数从固定单纯形的面公式、包含关系和该测试体下的逼近误差推出全部极限支撑共用一个平移。`referencewise_mono` 和 `common_simplex_segment_lower` 在代码中推出所需的线段下界。

## 四维正混合体积的相对证明

核验入口为 `AFEquality.loritz4_of_AF_area_and_face_sum`（`AFEquality/FacetDirections4.lean`）。对于任意两个有内点的参照体和正混合体积，该声明给出 A–F 取等与混合面积测度支撑上相差同一平移的充要条件。它有四个显式的经典前提：三、四维普通 A–F，三维混合面积积分表示，四维多面体面求和公式。共同法扇、保留固定单纯形的逼近列、五面终点和法向量覆盖均由程序构造。研究笔记第 44、45 节给出了证明及原文对应位置。正常运行 `sh verify.sh` 会检查此定理及其公理依赖。`sh verify.sh --full` 的目标是任意维数的无条件声明，该目标尚未实现。

## 任意维数的主入口

研究笔记第 50 节和 `AFEquality/FiniteEuclideanInputs.lean` 给出新的两项输入入口。两个参数的原始定义可在该文件中逐项检查。面公式的全部测试体也是有限凸包，程序用连续性处理任意测试体。

| 已由工程推出的事实 | Lean 声明 |
|---|---|
| 任意维数的正混合面积测度表示 | `all_area_of_polytope_faces` |
| 平面多边形的面积测度支撑于边法向量 | `polygonNormals_of_area` |
| 任意测试体的测度支撑包含于球测试的支撑 | `area_support_subset_ball` |
| 用垂直单位线段从三维得到二维普通 AF | `planar_AF_of_spatial` |

以下是第 48 节的五项输入版本，供核对原归约。

`AFEquality.paper_of_AF_and_area_formulas` 的最终结论正是 `PaperTheorem`。它把普通 A–F、混合面积积分表示、多面体面公式、二维边法向支撑和球测试的支撑包含作为显式输入。`AFEquality.loritz_necessity_of_AF_area_facets` 给出 $n≥3$ 时的必要方向，仅用前三类经典事实。任意满维体在本维及相邻低维所需的自混合体积正性由题设 $Q(K,L)>0$ 推导。声明与证明在 `AFEquality/DiagonalPropagation.lean`，研究笔记第 48 节给出证明。

`AFEquality.paper_of_classical_inputs : ClassicalEuclideanInputs → PaperTheorem` 在同一声明中覆盖 $n≥2$、任意具有内点的参照组以及正混合体积分支。查看 `AFEquality/ClassicalReduction.lean` 可以逐项检查六个前提：混合面积表示、普通 A–F、自混合体积正性、多面体面公式、平面多边形的边法向支撑、球测试的支撑包含。前提的量词和文献对应见研究笔记第 47 节。`PolytopeEquality.lean` 的 `loritz_of_classical_formulas` 是 $n≥3$ 的双向结果。`EuclideanEquality.lean` 的 `loritz_all_test_supports` 给出所有测试体共用同一个平移。

`TupleFanApproximation.lean` 构造共同法扇逼近。`CoordinateSimplex.lean` 从坐标半空间给出任意小的终点。`AllFacetSteps.lean` 中的误差常数只依赖参照体个数，`AllFacetLimits.lean` 完成同一个平移的极限。运行 `sh verify.sh` 核验相对定理和审计声明。`sh verify.sh --full` 额外要求一个独立构造 `ClassicalEuclideanInputs` 或其他证明路线给出的无前提全维主定理；此版本尚缺该声明。

## 早期光滑路线的验证边界

光滑正曲率参照组的预解方程已归结为实际球面 $H^1$ 空间上的型表示及光滑椭圆正则性。对于附录 E 的路线，还需实现实际光滑算子的解或谱投影，将光滑 Schwarz、一步替换与球谐终点组合成对逼近体一致的实际估计，再应用已证的非光滑极限定理。这段描述适用于早期光滑证明路线。无条件四维充分方向可直接使用 `equality_of_fit4`，双向归约见 `loritz4_of_approximation`。

程序使用坐标空间 $\mathbb R^{\mathrm{Fin}\,n}$ 的乘积拓扑和由点积给出的欧氏单位球面。在这一坐标模型里，平移误差可用 $n\|v-w\|_\infty$ 控制，论文用等价的欧氏范数。$Q$ 在程序中定义为 Lebesgue 体积的 Minkowski 有限差分除以 $n!$。混合体积积分表示所需的测度存在性没有内置于这个定义。
