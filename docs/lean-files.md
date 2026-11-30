# Lean 源文件与定理索引 · Lean source and theorem index

本索引逐一说明仓库中 192 个原始 `.lean` 文件的作用。点开文件名可阅读完整源码，展开“源码中的声明”可按名称直达定理、定义或检查所在的行。

This index describes the purpose of each of the 192 original `.lean` files in Chinese and English. Open a file link to read its source, or expand “Declarations” to jump to the line defining a theorem, definition, or check.

- **论文主定理 · Main theorem** [`paper_unconditional`](../AFLean/AFEquality/AllFiniteAreas.lean#L83)。
- **实际欧氏单位球版本 · Euclidean unit ball** [`loritz_positive_actual`](../AFLean/AFEquality/EuclideanLoritz.lean#L23)。
- **论文定理 1.1 与推论 6.1 对照 · Theorem 1.1 and Corollary 6.1** [`ManuscriptTarget.lean`](../AFLean/checks/ManuscriptTarget.lean)。
- **复核命令 · Verification commands** [中文](lean-run.md) · [English](lean-run.en.md)

一个文件可以包含多个定理，也可以只提供定义或验证。`theorem`、`lemma` 是有名字的证明，`example` 是由 Lean 检查的匿名命题。`def`、`abbrev`、`structure` 等声明用于定义对象、组织假设或提供计算。索引沿用源码里的短名称，包含各文件中的辅助声明。带前提的归约与维数专用结果以链接处的完整 Lean 命题为准。

A file may contain several theorems, definitions only, or verification checks. A `theorem` or `lemma` is named, and an `example` is a checked anonymous statement. Declarations such as `def`, `abbrev`, and `structure` define objects, organize hypotheses, or supply computations. These links use the short names written in the source and include auxiliary declarations. Follow the links to read the precise hypotheses of conditional and dimension-specific results.

## 目录 · Contents

- [项目入口 · Project entry point](#project-entry-point)
- [证明模块 A-F · Proof modules A-F](#proof-modules-a-f)
- [证明模块 G-P · Proof modules G-P](#proof-modules-g-p)
- [证明模块 Q-Z · Proof modules Q-Z](#proof-modules-q-z)
- [验证文件 · Verification files](#verification-files)

<a name="project-entry-point"></a>

## 项目入口 · Project entry point

### AFEquality.lean

[AFLean/AFEquality.lean](../AFLean/AFEquality.lean)

项目总入口，导入各证明模块并打印多个声明的传递公理依赖，供验证脚本审计。

Main project entry point. Imports the proof modules and prints transitive axiom dependencies for the verification audit.

[公理审计列表 · Axiom audit](../AFLean/AFEquality.lean#L36)


<a name="proof-modules-a-f"></a>

## 证明模块 A-F · Proof modules A-F

### AbsoluteMoment4.lean

[AFLean/AFEquality/AbsoluteMoment4.lean](../AFLean/AFEquality/AbsoluteMoment4.lean)

四维光滑情形的绝对值矩估计。正则化绝对值后取极限，覆盖齐次测试函数和光滑支撑函数。

Absolute-moment estimates in the smooth four-dimensional setting. Regularize the absolute value and pass to the limit for homogeneous test functions and smooth support functions.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`smooth_test_pair`](../AFLean/AFEquality/AbsoluteMoment4.lean#L17) · [`rounded_pair_limit`](../AFLean/AFEquality/AbsoluteMoment4.lean#L28) · [`absolute_moment_from_rounded`](../AFLean/AFEquality/AbsoluteMoment4.lean#L38) · [`rounded_homogeneous`](../AFLean/AFEquality/AbsoluteMoment4.lean#L63) · [`absolute_moment_from_homogeneous`](../AFLean/AFEquality/AbsoluteMoment4.lean#L78) · [`absolute_moment_from_smooth`](../AFLean/AFEquality/AbsoluteMoment4.lean#L88)

**定义与结构 · Definitions and structures**

[`smoothQ`](../AFLean/AFEquality/AbsoluteMoment4.lean#L10) · [`absMoment`](../AFLean/AFEquality/AbsoluteMoment4.lean#L14) · [`homogeneousTest`](../AFLean/AFEquality/AbsoluteMoment4.lean#L60)

</details>

### ActualPairing4.lean

[AFLean/AFEquality/ActualPairing4.lean](../AFLean/AFEquality/ActualPairing4.lean)

把四维光滑算子的实际配对写成混合体积，并在 Hausdorff 逼近下辨认曲率测度。

Expresses the actual smooth operator pairing in dimension four as a mixed volume and identifies the curvature measure under Hausdorff approximation.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`smooth_density_formula`](../AFLean/AFEquality/ActualPairing4.lean#L8) · [`actual_smooth_pairing`](../AFLean/AFEquality/ActualPairing4.lean#L15) · [`density_formula_of_hausdorff`](../AFLean/AFEquality/ActualPairing4.lean#L25) · [`curvatureMeasure_of_smooth_dense`](../AFLean/AFEquality/ActualPairing4.lean#L51)

</details>

### AllFacetLimits.lean

[AFLean/AFEquality/AllFacetLimits.lean](../AFLean/AFEquality/AllFacetLimits.lean)

把共同法扇上的有限维估计传到极限。从正混合体积下的 AF 取等得到根空间结论，再连接支撑判据。

Passes common-fan estimates to the limit. Derives a radical condition from AF equality at positive mixed volume and links it to the criterion on measure supports.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`mixed_limit`](../AFLean/AFEquality/AllFacetLimits.lean#L11) · [`signed_diag`](../AFLean/AFEquality/AllFacetLimits.lean#L23) · [`axis_energy_expand`](../AFLean/AFEquality/AllFacetLimits.lean#L32) · [`terminal_energy_radical_limit`](../AFLean/AFEquality/AllFacetLimits.lean#L45) · [`all_dimensions_radical_of_fan_sequence`](../AFLean/AFEquality/AllFacetLimits.lean#L70) · [`positive_equality_radical`](../AFLean/AFEquality/AllFacetLimits.lean#L114) · [`equality_of_two_test_supports`](../AFLean/AFEquality/AllFacetLimits.lean#L140)

</details>

### AllFacetSteps.lean

[AFLean/AFEquality/AllFacetSteps.lean](../AFLean/AFEquality/AllFacetSteps.lean)

定义逐个参照体替换所需的坐标数据，迭代面上的估计，控制同一个平移的总误差。

Defines the coordinate data for replacing references one at a time and iterates the facet estimates to bound the total error for a single translation.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`ReplacementChart.head_step`](../AFLean/AFEquality/AllFacetSteps.lean#L41) · [`all_references_facet_estimate`](../AFLean/AFEquality/AllFacetSteps.lean#L71)

**定义与结构 · Definitions and structures**

[`OrdinaryAF`](../AFLean/AFEquality/AllFacetSteps.lean#L10) · [`terminalEnergy`](../AFLean/AFEquality/AllFacetSteps.lean#L13) · [`terminalError`](../AFLean/AFEquality/AllFacetSteps.lean#L17) · [`ReplacementChart`](../AFLean/AFEquality/AllFacetSteps.lean#L23)

</details>

### AllFiniteAreas.lean

[AFLean/AFEquality/AllFiniteAreas.lean](../AFLean/AFEquality/AllFiniteAreas.lean)

由低维推导高一维的有限面积公式，构造任意维混合面积表示，并证明闭合入口 paper_unconditional。

Derives the finite area formula one dimension at a time, constructs mixed area representations in all dimensions, and proves the closed theorem paper_unconditional.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`finite_area_next`](../AFLean/AFEquality/AllFiniteAreas.lean#L12) · [`all_euclidean_area_families`](../AFLean/AFEquality/AllFiniteAreas.lean#L76) · [`paper_unconditional`](../AFLean/AFEquality/AllFiniteAreas.lean#L83)

</details>

### AmbientTest4.lean

[AFLean/AFEquality/AmbientTest4.lean](../AFLean/AFEquality/AmbientTest4.lean)

构造四维反例，说明在所述环境测试空间上不能直接套用相应的 Schwarz 界。

Gives a four-dimensional counterexample to the proposed Schwarz bound on the full ambient test space.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`ambient_schwarz_counterexample`](../AFLean/AFEquality/AmbientTest4.lean#L12)

</details>

### Analysis.lean

[AFLean/AFEquality/Analysis.lean](../AFLean/AFEquality/Analysis.lean)

积分版 Bochner 估计、取绝对值的 Dirichlet 能量恒等式，以及移动被积函数的积分收敛。

Provides the integrated Bochner estimate, the Dirichlet energy identity for absolute values, and convergence of integrals with varying integrands.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`integratedBochner`](../AFLean/AFEquality/Analysis.lean#L10) · [`absDirichletEnergy`](../AFLean/AFEquality/Analysis.lean#L24) · [`movingIntegral`](../AFLean/AFEquality/Analysis.lean#L36)

</details>

### AnchoredPolarization.lean

[AFLean/AFEquality/AnchoredPolarization.lean](../AFLean/AFEquality/AnchoredPolarization.lean)

从以给定凸体为基点的体积高阶差分得到混合体积，并给出与基点无关的顶阶极化式。

Recovers mixed volume from higher finite differences of volume based at a given body, and proves that the top-order polarization is independent of the base body.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`top_difference_mixedQ`](../AFLean/AFEquality/AnchoredPolarization.lean#L8) · [`bodyDifference_sub`](../AFLean/AFEquality/AnchoredPolarization.lean#L18) · [`anchored_top_difference`](../AFLean/AFEquality/AnchoredPolarization.lean#L26) · [`anchored_top_nonnegative`](../AFLean/AFEquality/AnchoredPolarization.lean#L48)

</details>

### AreaContinuity.lean

[AFLean/AFEquality/AreaContinuity.lean](../AFLean/AFEquality/AreaContinuity.lean)

由支撑函数积分推出测度弱收敛，证明混合面积表示的唯一性及 Hausdorff 连续性。

Derives weak convergence from integrals against support functions and proves uniqueness and Hausdorff continuity of the mixed area representation.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`integral_distance`](../AFLean/AFEquality/AreaContinuity.lean#L10) · [`continuous_sphere_integral`](../AFLean/AFEquality/AreaContinuity.lean#L19) · [`weak_of_support_integrals`](../AFLean/AFEquality/AreaContinuity.lean#L30) · [`representsArea_unique`](../AFLean/AFEquality/AreaContinuity.lean#L74) · [`mixedArea_weak_of_hausdorff`](../AFLean/AFEquality/AreaContinuity.lean#L90)

**定义与结构 · Definitions and structures**

[`TestMeasure.from_represented_summands`](../AFLean/AFEquality/AreaContinuity.lean#L105)

</details>

### AreaDomination4.lean

[AFLean/AFEquality/AreaDomination4.lean](../AFLean/AFEquality/AreaDomination4.lean)

给出四维光滑支撑 Hessian 的矩阵上界，从而控制混合面积密度。

Bounds the smooth support-function Hessians in dimension four and hence the mixed area densities.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`matrix_upper`](../AFLean/AFEquality/AreaDomination4.lean#L8) · [`C2Body4.density_dominated`](../AFLean/AFEquality/AreaDomination4.lean#L31)

**定义与结构 · Definitions and structures**

[`standardBall4`](../AFLean/AFEquality/AreaDomination4.lean#L27)

</details>

### AreaExistence.lean

[AFLean/AFEquality/AreaExistence.lean](../AFLean/AFEquality/AreaExistence.lean)

通过 Hausdorff 逼近构造唯一的面积表示，并由逼近的可加数构造测试测度。

Constructs a unique area representation by Hausdorff approximation and obtains a test measure from approximating summands.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`existsUnique_area_of_hausdorff`](../AFLean/AFEquality/AreaExistence.lean#L12) · [`testMeasure_of_approximating_summands`](../AFLean/AFEquality/AreaExistence.lean#L74)

</details>

### AreaFaceFormula.lean

[AFLean/AFEquality/AreaFaceFormula.lean](../AFLean/AFEquality/AreaFaceFormula.lean)

将多面体混合面积测度的原子质量识别为混合面体积，并推出面求和公式。

Identifies the atoms of polytopal mixed area measures with mixed face volumes and deduces the facet sum formula.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`local_integrals`](../AFLean/AFEquality/AreaFaceFormula.lean#L9) · [`polytope_support_atom_ne_zero`](../AFLean/AFEquality/AreaFaceFormula.lean#L23) · [`polytope_mixed_face_atom`](../AFLean/AFEquality/AreaFaceFormula.lean#L59) · [`interior_of_nonzero_polarization`](../AFLean/AFEquality/AreaFaceFormula.lean#L86) · [`polytopeFaceSum_of_ambient_area`](../AFLean/AFEquality/AreaFaceFormula.lean#L116) · [`polytopeFaceSum_three_unconditional`](../AFLean/AFEquality/AreaFaceFormula.lean#L168)

</details>

### AreaFromFacets.lean

[AFLean/AFEquality/AreaFromFacets.lean](../AFLean/AFEquality/AreaFromFacets.lean)

用有限个面法向和权重构造面积测度，将低维输入推广到高维，并由多面体逼近推广普通 AF 不等式。

Constructs area measures from weighted facet normals, lifts lower-dimensional inputs to higher dimensions, and extends ordinary AF by polytope approximation.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`area_of_weighted_normals`](../AFLean/AFEquality/AreaFromFacets.lean#L10) · [`areaFamily_of_lower_nonnegative_and_fan`](../AFLean/AFEquality/AreaFromFacets.lean#L28) · [`higher_area_of_facets`](../AFLean/AFEquality/AreaFromFacets.lean#L68) · [`finiteHull_sequence`](../AFLean/AFEquality/AreaFromFacets.lean#L80) · [`ordinaryAF_of_finite_hulls`](../AFLean/AFEquality/AreaFromFacets.lean#L91)

</details>

### BallHessian4.lean

[AFLean/AFEquality/BallHessian4.lean](../AFLean/AFEquality/BallHessian4.lean)

计算四维单位球环境支撑函数的二阶导数，证明切向 Hessian 为单位矩阵。

Computes the second derivative of the ambient support function of the four-dimensional unit ball, whose tangential Hessian is the identity.

<details>
<summary>源码中的声明 · Declarations (11)</summary>

**定理与验证 · Theorems and checks**

[`dp_apply`](../AFLean/AFEquality/BallHessian4.lean#L12) · [`dp_comm`](../AFLean/AFEquality/BallHessian4.lean#L15) · [`radC2`](../AFLean/AFEquality/BallHessian4.lean#L21) · [`radius_first`](../AFLean/AFEquality/BallHessian4.lean#L26) · [`tangentHessian_radius`](../AFLean/AFEquality/BallHessian4.lean#L44) · [`ambient_radial`](../AFLean/AFEquality/BallHessian4.lean#L75) · [`ambientSupport_ball`](../AFLean/AFEquality/BallHessian4.lean#L90) · [`ballSupport_C2`](../AFLean/AFEquality/BallHessian4.lean#L120) · [`tangentHessian_unitBall`](../AFLean/AFEquality/BallHessian4.lean#L126)

**定义与结构 · Definitions and structures**

[`dp`](../AFLean/AFEquality/BallHessian4.lean#L9) · [`euclideanRadius`](../AFLean/AFEquality/BallHessian4.lean#L19)

</details>

### BallOperator4.lean

[AFLean/AFEquality/BallOperator4.lean](../AFLean/AFEquality/BallOperator4.lean)

把单位球参照时的算子化为切 Hessian 的迹，并用二次函数计算主符号。

Reduces the unit-ball operator to a multiple of the tangential Hessian trace and computes its principal symbol on a quadratic function.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`disc3_two_id`](../AFLean/AFEquality/BallOperator4.lean#L7) · [`ballOperator_trace`](../AFLean/AFEquality/BallOperator4.lean#L14) · [`tangentHessian_halfSquare`](../AFLean/AFEquality/BallOperator4.lean#L27) · [`covector_pair`](../AFLean/AFEquality/BallOperator4.lean#L46) · [`covector_frame`](../AFLean/AFEquality/BallOperator4.lean#L50) · [`covector_normal`](../AFLean/AFEquality/BallOperator4.lean#L56) · [`symbol_from_quadratic`](../AFLean/AFEquality/BallOperator4.lean#L64)

**定义与结构 · Definitions and structures**

[`tangentCovector`](../AFLean/AFEquality/BallOperator4.lean#L43)

</details>

### BallSupportInclusion.lean

[AFLean/AFEquality/BallSupportInclusion.lean](../AFLean/AFEquality/BallSupportInclusion.lean)

用球面上的分离函数证明任意凸测试体的混合面积测度支撑包含于单位球对应的支撑。

Uses separation functions on the sphere to prove that the mixed area measure of any test body is supported in the support for the unit ball.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`dot_lt_one_of_ne`](../AFLean/AFEquality/BallSupportInclusion.lean#L9) · [`point_cap_separates`](../AFLean/AFEquality/BallSupportInclusion.lean#L26) · [`area_support_subset_ball`](../AFLean/AFEquality/BallSupportInclusion.lean#L46)

</details>

### Bilinear.lean

[AFLean/AFEquality/Bilinear.lean](../AFLean/AFEquality/Bilinear.lean)

对对称双线性型建立原始子空间的 Gram 界、Schwarz 估计及归一化零能量的根空间判据。

Proves Gram and Schwarz bounds on primitive subspaces of symmetric bilinear forms and a radical criterion for zero normalized energy.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`quadratic_gram`](../AFLean/AFEquality/Bilinear.lean#L8) · [`primitiveGram`](../AFLean/AFEquality/Bilinear.lean#L31) · [`formSchwarz`](../AFLean/AFEquality/Bilinear.lean#L42) · [`radical_of_normalized`](../AFLean/AFEquality/Bilinear.lean#L65)

**定义与结构 · Definitions and structures**

[`Form`](../AFLean/AFEquality/Bilinear.lean#L25) · [`energySq`](../AFLean/AFEquality/Bilinear.lean#L27)

</details>

### BochnerFanInduction.lean

[AFLean/AFEquality/BochnerFanInduction.lean](../AFLean/AFEquality/BochnerFanInduction.lean)

在共同简单法扇上建立跨维数的局部平方和与归纳公式，推出有限模型的普通 AF。

Establishes local sums of squares and dimension induction on a common simple normal fan, yielding ordinary AF in the finite model.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`dimFactor_pos`](../AFLean/AFEquality/BochnerFanInduction.lean#L20) · [`zero_reference`](../AFLean/AFEquality/BochnerFanInduction.lean#L26) · [`origin_on_fan`](../AFLean/AFEquality/BochnerFanInduction.lean#L35) · [`local_square`](../AFLean/AFEquality/BochnerFanInduction.lean#L49) · [`nested_faces`](../AFLean/AFEquality/BochnerFanInduction.lean#L70) · [`fan_square`](../AFLean/AFEquality/BochnerFanInduction.lean#L95) · [`fan_modes`](../AFLean/AFEquality/BochnerFanInduction.lean#L186) · [`ordinary_on_fan`](../AFLean/AFEquality/BochnerFanInduction.lean#L242)

**定义与结构 · Definitions and structures**

[`Step`](../AFLean/AFEquality/BochnerFanInduction.lean#L11) · [`dimFactor`](../AFLean/AFEquality/BochnerFanInduction.lean#L18) · [`face`](../AFLean/AFEquality/BochnerFanInduction.lean#L22) · [`axisMass`](../AFLean/AFEquality/BochnerFanInduction.lean#L44) · [`edgeIncrease`](../AFLean/AFEquality/BochnerFanInduction.lean#L232)

</details>

### BodyApproximation.lean

[AFLean/AFEquality/BodyApproximation.lean](../AFLean/AFEquality/BodyApproximation.lean)

定义凸体间的逼近误差，估计对应支撑函数之差。

Defines the approximation error between convex bodies and bounds the difference of their support functions.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`support_dist_bound`](../AFLean/AFEquality/BodyApproximation.lean#L9)

**定义与结构 · Definitions and structures**

[`WeakData.of_hausdorff_bodies`](../AFLean/AFEquality/BodyApproximation.lean#L28)

</details>

### CapObstruction4.lean

[AFLean/AFEquality/CapObstruction4.lean](../AFLean/AFEquality/CapObstruction4.lean)

将比例测度且缺少共同平移导出的障碍写成逼近误差，并证明四维拟合平移的唯一性。

Expresses the obstruction from proportional measures without a common translation in terms of approximation error and proves uniqueness of a four-dimensional fit.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`proportional_obstruction4`](../AFLean/AFEquality/CapObstruction4.lean#L12) · [`fit_unique4`](../AFLean/AFEquality/CapObstruction4.lean#L44)

</details>

### CapSeparation4.lean

[AFLean/AFEquality/CapSeparation4.lean](../AFLean/AFEquality/CapSeparation4.lean)

由五个球面帽的线性关系给出四维平移拟合误差的正下界。

Uses a linear relation among five spherical caps to give a positive lower bound on the four-dimensional translation-fit error.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`fitError_floor4`](../AFLean/AFEquality/CapSeparation4.lean#L12) · [`five_caps_error_bound4`](../AFLean/AFEquality/CapSeparation4.lean#L44)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/CapSeparation4.lean#L8)

</details>

### CapTests4.lean

[AFLean/AFEquality/CapTests4.lean](../AFLean/AFEquality/CapTests4.lean)

定义球面帽权和积分测试，用有限个帽检测四维共同平移是否存在。

Defines weighted spherical-cap integrals and uses finitely many caps to detect whether a common translation exists in dimension four.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`capWeight4_continuous`](../AFLean/AFEquality/CapTests4.lean#L12) · [`cap_integrals_detect4`](../AFLean/AFEquality/CapTests4.lean#L17) · [`capValue4_linear`](../AFLean/AFEquality/CapTests4.lean#L59) · [`no_fit_iff_five_caps4`](../AFLean/AFEquality/CapTests4.lean#L76)

**定义与结构 · Definitions and structures**

[`capWeight4`](../AFLean/AFEquality/CapTests4.lean#L10) · [`CapIndex4`](../AFLean/AFEquality/CapTests4.lean#L51) · [`capNormal4`](../AFLean/AFEquality/CapTests4.lean#L53) · [`capValue4`](../AFLean/AFEquality/CapTests4.lean#L56)

</details>

### ClassicalReduction.lean

[AFLean/AFEquality/ClassicalReduction.lean](../AFLean/AFEquality/ClassicalReduction.lean)

从多边形法向和经典面公式等输入归约到论文取等判据，涵盖二维基例。

Reduces the paper's equality criterion to classical inputs such as polygon normals and facet formulas, including the two-dimensional base case.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`one_facet_in_range`](../AFLean/AFEquality/ClassicalReduction.lean#L15) · [`planar_loritz_of_polygon_normals`](../AFLean/AFEquality/ClassicalReduction.lean#L31) · [`paper_of_classical_inputs`](../AFLean/AFEquality/ClassicalReduction.lean#L90)

**定义与结构 · Definitions and structures**

[`PolygonNormals`](../AFLean/AFEquality/ClassicalReduction.lean#L11) · [`ClassicalEuclideanInputs`](../AFLean/AFEquality/ClassicalReduction.lean#L79)

</details>

### CommonFanCriterion4.lean

[AFLean/AFEquality/CommonFanCriterion4.lean](../AFLean/AFEquality/CommonFanCriterion4.lean)

在给定共同法扇资料时，将四维的根空间估计转为取等判据。

Turns a four-dimensional radical estimate into an equality criterion given common normal fan data.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`CommonFacetData4.estimate`](../AFLean/AFEquality/CommonFanCriterion4.lean#L30) · [`common_fan_radical_fit4`](../AFLean/AFEquality/CommonFanCriterion4.lean#L58) · [`loritz4_of_common_fan_data`](../AFLean/AFEquality/CommonFanCriterion4.lean#L78)

**定义与结构 · Definitions and structures**

[`FacetTerminal4`](../AFLean/AFEquality/CommonFanCriterion4.lean#L11) · [`CommonFacetData4`](../AFLean/AFEquality/CommonFanCriterion4.lean#L21)

</details>

### CommonSummandFan.lean

[AFLean/AFEquality/CommonSummandFan.lean](../AFLean/AFEquality/CommonSummandFan.lean)

证明共同 Minkowski 和的可加数具有所需的相容法扇与法向约束。

Shows that summands of a common Minkowski sum satisfy the required compatible fan and normal constraints.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`normal_upper`](../AFLean/AFEquality/CommonSummandFan.lean#L8) · [`on_fan_of_incident_points`](../AFLean/AFEquality/CommonSummandFan.lean#L15) · [`common_fan_for_summands`](../AFLean/AFEquality/CommonSummandFan.lean#L49)

</details>

### ConeJacobian4.lean

[AFLean/AFEquality/ConeJacobian4.lean](../AFLean/AFEquality/ConeJacobian4.lean)

求四维支撑梯度生成的锥映射导数和雅可比，使用球面切向标架展开行列式。

Computes the derivative and Jacobian of the four-dimensional cone map generated by the support gradient, using a tangential frame on the sphere.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`radius_deriv_unit`](../AFLean/AFEquality/ConeJacobian4.lean#L12) · [`supportGradient_differentiableAt`](../AFLean/AFEquality/ConeJacobian4.lean#L21) · [`supportCone_derivative`](../AFLean/AFEquality/ConeJacobian4.lean#L29) · [`frame4_orth`](../AFLean/AFEquality/ConeJacobian4.lean#L64) · [`det_frame`](../AFLean/AFEquality/ConeJacobian4.lean#L78) · [`supportCone_jacobian`](../AFLean/AFEquality/ConeJacobian4.lean#L100)

**定义与结构 · Definitions and structures**

[`supportCone`](../AFLean/AFEquality/ConeJacobian4.lean#L9) · [`frame4`](../AFLean/AFEquality/ConeJacobian4.lean#L62)

</details>

### ConeVolume4.lean

[AFLean/AFEquality/ConeVolume4.lean](../AFLean/AFEquality/ConeVolume4.lean)

辨认锥映射的像及可测性，应用换元把体积写成锥积分。

Identifies the image and measurability of the cone map and uses change of variables to express volume as a cone integral.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`puncturedBall4_measurable`](../AFLean/AFEquality/ConeVolume4.lean#L16) · [`mem_puncturedBall4`](../AFLean/AFEquality/ConeVolume4.lean#L19) · [`supportCone_unit`](../AFLean/AFEquality/ConeVolume4.lean#L42) · [`supportCone_image`](../AFLean/AFEquality/ConeVolume4.lean#L49) · [`realVolume_cone_integral`](../AFLean/AFEquality/ConeVolume4.lean#L89)

**定义与结构 · Definitions and structures**

[`E`](../AFLean/AFEquality/ConeVolume4.lean#L10) · [`coords`](../AFLean/AFEquality/ConeVolume4.lean#L11) · [`puncturedBall4`](../AFLean/AFEquality/ConeVolume4.lean#L14)

</details>

### CoordinateSimplex.lean

[AFLean/AFEquality/CoordinateSimplex.lean](../AFLean/AFEquality/CoordinateSimplex.lean)

构造凸体内部的坐标单纯形，并给出严格法向与可容纳球半径所需的估计。

Constructs a coordinate simplex inside a convex body and bounds its strict normals and the radius of an inscribed ball.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`strict_directions`](../AFLean/AFEquality/CoordinateSimplex.lean#L19) · [`simplex_radius`](../AFLean/AFEquality/CoordinateSimplex.lean#L36) · [`coordinate_simplex_in`](../AFLean/AFEquality/CoordinateSimplex.lean#L67)

**定义与结构 · Definitions and structures**

[`axisRay`](../AFLean/AFEquality/CoordinateSimplex.lean#L8) · [`minusDiagonal`](../AFLean/AFEquality/CoordinateSimplex.lean#L10) · [`simplexDirections`](../AFLean/AFEquality/CoordinateSimplex.lean#L17) · [`radiusFactor`](../AFLean/AFEquality/CoordinateSimplex.lean#L34)

</details>

### Curvature4.lean

[AFLean/AFEquality/Curvature4.lean](../AFLean/AFEquality/Curvature4.lean)

建立三阶行列式极化的线性、对角公式与合同变换，得到四维曲率计算所需的 Bochner 公式。

Develops linearity, diagonal formulas, and congruence for the polarization of the determinant of a three-by-three matrix and derives a Bochner formula.

<details>
<summary>源码中的声明 · Declarations (11)</summary>

**定理与验证 · Theorems and checks**

[`disc3_linear_first`](../AFLean/AFEquality/Curvature4.lean#L13) · [`diag_formulas`](../AFLean/AFEquality/Curvature4.lean#L23) · [`disc3_identity_diagonal`](../AFLean/AFEquality/Curvature4.lean#L36) · [`bochner3_diagonal`](../AFLean/AFEquality/Curvature4.lean#L42) · [`disc3_congr`](../AFLean/AFEquality/Curvature4.lean#L70) · [`bochner3_congruence`](../AFLean/AFEquality/Curvature4.lean#L81)

**定义与结构 · Definitions and structures**

[`Mat3`](../AFLean/AFEquality/Curvature4.lean#L8) · [`disc3`](../AFLean/AFEquality/Curvature4.lean#L10) · [`sym3`](../AFLean/AFEquality/Curvature4.lean#L18) · [`diag3`](../AFLean/AFEquality/Curvature4.lean#L21) · [`congr3`](../AFLean/AFEquality/Curvature4.lean#L68)

</details>

### CurvaturePolarization4.lean

[AFLean/AFEquality/CurvaturePolarization4.lean](../AFLean/AFEquality/CurvaturePolarization4.lean)

证明四维支撑曲率形式在各参数中的加法、齐次性及对称性，建立对角公式。

Proves additivity, homogeneity, symmetry, and a diagonal formula for the four-dimensional support-curvature form.

<details>
<summary>源码中的声明 · Declarations (17)</summary>

**定理与验证 · Theorems and checks**

[`ambientSupport_add`](../AFLean/AFEquality/CurvaturePolarization4.lean#L8) · [`ambientSupport_zero`](../AFLean/AFEquality/CurvaturePolarization4.lean#L23) · [`smooth`](../AFLean/AFEquality/CurvaturePolarization4.lean#L42) · [`H_add`](../AFLean/AFEquality/CurvaturePolarization4.lean#L44) · [`integrand`](../AFLean/AFEquality/CurvaturePolarization4.lean#L53) · [`form_add₁`](../AFLean/AFEquality/CurvaturePolarization4.lean#L65) · [`form_add₂`](../AFLean/AFEquality/CurvaturePolarization4.lean#L71) · [`form_swap₂₃`](../AFLean/AFEquality/CurvaturePolarization4.lean#L79) · [`form_swap₃₄`](../AFLean/AFEquality/CurvaturePolarization4.lean#L87) · [`form_add₃`](../AFLean/AFEquality/CurvaturePolarization4.lean#L95) · [`form_add₄`](../AFLean/AFEquality/CurvaturePolarization4.lean#L99) · [`form_diagonal`](../AFLean/AFEquality/CurvaturePolarization4.lean#L103)

**定义与结构 · Definitions and structures**

[`smoothBodies4`](../AFLean/AFEquality/CurvaturePolarization4.lean#L29) · [`C2Body4`](../AFLean/AFEquality/CurvaturePolarization4.lean#L37) · [`h`](../AFLean/AFEquality/CurvaturePolarization4.lean#L40) · [`H`](../AFLean/AFEquality/CurvaturePolarization4.lean#L41) · [`form`](../AFLean/AFEquality/CurvaturePolarization4.lean#L50)

</details>

### CurvaturePositive.lean

[AFLean/AFEquality/CurvaturePositive.lean](../AFLean/AFEquality/CurvaturePositive.lean)

证明混合判别式的正性和半正定情形下的非负性，推出积分 Bochner 不等式。

Proves positivity and positive-semidefinite nonnegativity for mixed discriminants, yielding an integrated Bochner inequality.

<details>
<summary>源码中的声明 · Declarations (10)</summary>

**定理与验证 · Theorems and checks**

[`congr_comp`](../AFLean/AFEquality/CurvaturePositive.lean#L10) · [`congr_hermitian`](../AFLean/AFEquality/CurvaturePositive.lean#L14) · [`hermitian_coords`](../AFLean/AFEquality/CurvaturePositive.lean#L19) · [`diag_coords`](../AFLean/AFEquality/CurvaturePositive.lean#L25) · [`normal_frame`](../AFLean/AFEquality/CurvaturePositive.lean#L30) · [`bochner3`](../AFLean/AFEquality/CurvaturePositive.lean#L74) · [`disc3_reference_pos`](../AFLean/AFEquality/CurvaturePositive.lean#L92) · [`disc3_rankOne_pos`](../AFLean/AFEquality/CurvaturePositive.lean#L106) · [`disc3_nonneg_of_semidefinite`](../AFLean/AFEquality/CurvaturePositive.lean#L142) · [`bochner4_integral`](../AFLean/AFEquality/CurvaturePositive.lean#L166)

</details>

### DiagonalPropagation.lean

[AFLean/AFEquality/DiagonalPropagation.lean](../AFLean/AFEquality/DiagonalPropagation.lean)

从混合体积正性推出对角或面方向所需的正性，把普通 AF 和面积公式接到取等的必要方向。

Propagates mixed-volume positivity to the diagonal and facet directions needed to link ordinary AF and area formulas to the necessity of the equality criterion.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`positive_diagonal_of_mixed`](../AFLean/AFEquality/DiagonalPropagation.lean#L11) · [`positive_diagonal_of_upper_facet`](../AFLean/AFEquality/DiagonalPropagation.lean#L40) · [`loritz_necessity_of_AF_area_facets`](../AFLean/AFEquality/DiagonalPropagation.lean#L71) · [`paper_of_AF_and_area_formulas`](../AFLean/AFEquality/DiagonalPropagation.lean#L87)

</details>

### Estimates.lean

[AFLean/AFEquality/Estimates.lean](../AFLean/AFEquality/Estimates.lean)

从 Lorentz 型双线性型建立 Schwarz 界、方向更换、谱截断、替换和共同拟合估计。

Derives Schwarz, change-of-axis, spectral truncation, replacement, and common-fit estimates for Lorentzian bilinear forms.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`lorentzSchwarz`](../AFLean/AFEquality/Estimates.lean#L15) · [`changeDirection`](../AFLean/AFEquality/Estimates.lean#L27) · [`modeBounds`](../AFLean/AFEquality/Estimates.lean#L42) · [`spectralTruncation`](../AFLean/AFEquality/Estimates.lean#L59) · [`replacementEstimates`](../AFLean/AFEquality/Estimates.lean#L73) · [`commonFit`](../AFLean/AFEquality/Estimates.lean#L106) · [`normalizeEquality`](../AFLean/AFEquality/Estimates.lean#L128)

**定义与结构 · Definitions and structures**

[`retained`](../AFLean/AFEquality/Estimates.lean#L37) · [`discarded`](../AFLean/AFEquality/Estimates.lean#L40)

</details>

### EuclideanEquality.lean

[AFLean/AFEquality/EuclideanEquality.lean](../AFLean/AFEquality/EuclideanEquality.lean)

由有限面公式和固定单纯形控制测度支撑，推出对所有测试体及单位球的取等表述。

Uses finite facet formulas and a fixed simplex to control measure supports and derive equality statements for all test bodies and for the unit ball.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`support_of_finite_face_formula`](../AFLean/AFEquality/EuclideanEquality.lean#L14) · [`simplex_axis_in_every_neighborhood`](../AFLean/AFEquality/EuclideanEquality.lean#L40) · [`loritz_all_test_supports`](../AFLean/AFEquality/EuclideanEquality.lean#L88) · [`loritz_ball_support`](../AFLean/AFEquality/EuclideanEquality.lean#L102)

**定义与结构 · Definitions and structures**

[`PositiveDiagonal`](../AFLean/AFEquality/EuclideanEquality.lean#L10)

</details>

### EuclideanLoritz.lean

[AFLean/AFEquality/EuclideanLoritz.lean](../AFLean/AFEquality/EuclideanLoritz.lean)

刻画实际欧氏混合面积测度的存在和唯一性，证明实际取等判据及单位球与单点的反例。

Characterizes the unique actual Euclidean mixed area measure, proves the equality criterion, and gives the unit-ball and singleton counterexample.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`euclideanMixedArea_spec`](../AFLean/AFEquality/EuclideanLoritz.lean#L13) · [`euclideanMixedArea_unique`](../AFLean/AFEquality/EuclideanLoritz.lean#L17) · [`loritz_positive_actual`](../AFLean/AFEquality/EuclideanLoritz.lean#L23) · [`ball_point_zero_branch`](../AFLean/AFEquality/EuclideanLoritz.lean#L39)

**定义与结构 · Definitions and structures**

[`euclideanMixedArea`](../AFLean/AFEquality/EuclideanLoritz.lean#L10)

</details>

### EuclideanModel.lean

[AFLean/AFEquality/EuclideanModel.lean](../AFLean/AFEquality/EuclideanModel.lean)

构造欧氏坐标、单位球及球面面积测度，计算球面面积测度的总质量。

Constructs Euclidean coordinates, the unit ball, and spherical area measure and computes the total spherical area.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`norm_sq_coord`](../AFLean/AFEquality/EuclideanModel.lean#L13) · [`euclideanBall_isUnit`](../AFLean/AFEquality/EuclideanModel.lean#L25) · [`sphereArea_mass`](../AFLean/AFEquality/EuclideanModel.lean#L77)

**定义与结构 · Definitions and structures**

[`E`](../AFLean/AFEquality/EuclideanModel.lean#L10) · [`coord`](../AFLean/AFEquality/EuclideanModel.lean#L11) · [`euclideanBall`](../AFLean/AFEquality/EuclideanModel.lean#L20) · [`dirOfNorm`](../AFLean/AFEquality/EuclideanModel.lean#L39) · [`normOfDir`](../AFLean/AFEquality/EuclideanModel.lean#L45) · [`dirHomeomorph`](../AFLean/AFEquality/EuclideanModel.lean#L53) · [`euclideanLebesgue`](../AFLean/AFEquality/EuclideanModel.lean#L62) · [`euclideanLebesgue_isHaar`](../AFLean/AFEquality/EuclideanModel.lean#L65) · [`sphereArea`](../AFLean/AFEquality/EuclideanModel.lean#L70) · [`sphereArea_finite`](../AFLean/AFEquality/EuclideanModel.lean#L73)

</details>

### ExposedFacetStep.lean

[AFLean/AFEquality/ExposedFacetStep.lean](../AFLean/AFEquality/ExposedFacetStep.lean)

封装一次暴露面替换的几何推导，导出该步所需的估计。

Package for a single replacement on exposed facets and the geometric estimates it requires.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`exposed_facet_step`](../AFLean/AFEquality/ExposedFacetStep.lean#L13)

</details>

### ExposedLocality.lean

[AFLean/AFEquality/ExposedLocality.lean](../AFLean/AFEquality/ExposedLocality.lean)

证明混合面积测度在暴露面附近的局部性，并用局部支撑函数测试辨认原子。

Proves locality of mixed area measures near exposed faces and identifies atoms by testing with locally agreeing support functions.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`polytope_agrees_near_face`](../AFLean/AFEquality/ExposedLocality.lean#L11) · [`moment_exchange_slot`](../AFLean/AFEquality/ExposedLocality.lean#L46) · [`moment_local`](../AFLean/AFEquality/ExposedLocality.lean#L55) · [`local_moment_on_exposed_faces`](../AFLean/AFEquality/ExposedLocality.lean#L75) · [`local_mixed_area_on_faces4`](../AFLean/AFEquality/ExposedLocality.lean#L112) · [`unit_virtual_cap`](../AFLean/AFEquality/ExposedLocality.lean#L136) · [`atom_eq_of_local_virtual_tests`](../AFLean/AFEquality/ExposedLocality.lean#L163) · [`exposed_face_atom4`](../AFLean/AFEquality/ExposedLocality.lean#L197)

</details>

### FacetAbsoluteMoment.lean

[AFLean/AFEquality/FacetAbsoluteMoment.lean](../AFLean/AFEquality/FacetAbsoluteMoment.lean)

用原子面积表示和三角形基例估计绝对值矩，控制面替换前后的能量与矩。

Uses atomic area representations and a triangle base case to bound absolute moments before and after facet replacement.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`atomic_abs_axis_bound`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L16) · [`diagonal_sub_point`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L37) · [`absolute_moment_triangle`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L44) · [`virtual_moment_swap`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L58) · [`facet_forward_energy`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L68) · [`facet_reverse_absolute_moment`](../AFLean/AFEquality/FacetAbsoluteMoment.lean#L115)

</details>

### FacetAreaBalance.lean

[AFLean/AFEquality/FacetAreaBalance.lean](../AFLean/AFEquality/FacetAreaBalance.lean)

建立平移下面积不变和法向加权平衡，推出对角多面体的位似面积表示。

Proves translation invariance and weighted normal balance for facets and derives the area representation of homothetic polytopes on the diagonal.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`translated_mem`](../AFLean/AFEquality/FacetAreaBalance.lean#L8) · [`translated_facet_area`](../AFLean/AFEquality/FacetAreaBalance.lean#L17) · [`polytope_facet_balance`](../AFLean/AFEquality/FacetAreaBalance.lean#L40) · [`mixedQ_translate_test`](../AFLean/AFEquality/FacetAreaBalance.lean#L95) · [`finite_hull_homothetic_facet_measure`](../AFLean/AFEquality/FacetAreaBalance.lean#L109)

</details>

### FacetCorrection.lean

[AFLean/AFEquality/FacetCorrection.lean](../AFLean/AFEquality/FacetCorrection.lean)

利用正的面质量及零行约束构造面校正，供逐步替换使用。

Constructs a facet correction using positive facet masses and zero-row constraints.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`facetMass_pos`](../AFLean/AFEquality/FacetCorrection.lean#L20) · [`facet_correction_with_null_rows`](../AFLean/AFEquality/FacetCorrection.lean#L42)

**定义与结构 · Definitions and structures**

[`Coords`](../AFLean/AFEquality/FacetCorrection.lean#L9) · [`facetMass`](../AFLean/AFEquality/FacetCorrection.lean#L11) · [`rowOperator`](../AFLean/AFEquality/FacetCorrection.lean#L32)

</details>

### FacetDirections4.lean

[AFLean/AFEquality/FacetDirections4.lean](../AFLean/AFEquality/FacetDirections4.lean)

处理四维面的单位法向、法向覆盖及唯一性，把面求和公式接到四维取等判据。

Treats unit facet normals, their coverage and uniqueness in dimension four, and connects the facet sum formula to equality.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`flip`](../AFLean/AFEquality/FacetDirections4.lean#L8) · [`facet_rays_injective`](../AFLean/AFEquality/FacetDirections4.lean#L10) · [`support_in_cone`](../AFLean/AFEquality/FacetDirections4.lean#L19) · [`component_tight`](../AFLean/AFEquality/FacetDirections4.lean#L36) · [`full_facet_unique_positive_normal4`](../AFLean/AFEquality/FacetDirections4.lean#L51) · [`covers_facet_normals4`](../AFLean/AFEquality/FacetDirections4.lean#L83) · [`classicalFaces4_of_polytope_formula`](../AFLean/AFEquality/FacetDirections4.lean#L116) · [`loritz4_of_AF_area_and_face_sum`](../AFLean/AFEquality/FacetDirections4.lean#L127)

**定义与结构 · Definitions and structures**

[`PolytopeFaceSum4`](../AFLean/AFEquality/FacetDirections4.lean#L107)

</details>

### FacetEigenvalues.lean

[AFLean/AFEquality/FacetEigenvalues.lean](../AFLean/AFEquality/FacetEigenvalues.lean)

给出面矩阵的特征值上界及法扇模态结论。

Bounds eigenvalues of the facet matrix and derives mode estimates on the fan.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`eigen_upper`](../AFLean/AFEquality/FacetEigenvalues.lean#L7) · [`fan_modes`](../AFLean/AFEquality/FacetEigenvalues.lean#L36)

</details>

### FacetFrames.lean

[AFLean/AFEquality/FacetFrames.lean](../AFLean/AFEquality/FacetFrames.lean)

构造超平面切向的正交坐标标架，用于把投影面写成低维欧氏凸体。

Constructs orthogonal tangent frames for hyperplanes so projected facets can be represented as lower-dimensional Euclidean bodies.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`dot_inner`](../AFLean/AFEquality/FacetFrames.lean#L25) · [`facet_frame_exists`](../AFLean/AFEquality/FacetFrames.lean#L35)

**定义与结构 · Definitions and structures**

[`FacetFrame`](../AFLean/AFEquality/FacetFrames.lean#L11) · [`dropFirst`](../AFLean/AFEquality/FacetFrames.lean#L19) · [`insertZero`](../AFLean/AFEquality/FacetFrames.lean#L22) · [`euclideanFacetFrame`](../AFLean/AFEquality/FacetFrames.lean#L89)

</details>

### FacetIteration.lean

[AFLean/AFEquality/FacetIteration.lean](../AFLean/AFEquality/FacetIteration.lean)

将有限次面的替换估计组合起来，构造一个共同平移并控制误差。

Combines finitely many facet-replacement estimates into a single translation with a controlled error.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`facet_iteration_common_translation`](../AFLean/AFEquality/FacetIteration.lean#L10)

</details>

### FacetMeasure4.lean

[AFLean/AFEquality/FacetMeasure4.lean](../AFLean/AFEquality/FacetMeasure4.lean)

从四维原子面公式确定实际混合面积测度及其支撑。

Identifies the actual four-dimensional mixed area measure and its support from the atomic facet formula.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`actual_area_of_facet_formula4`](../AFLean/AFEquality/FacetMeasure4.lean#L10) · [`actual_support_of_facet_formula4`](../AFLean/AFEquality/FacetMeasure4.lean#L30)

**定义与结构 · Definitions and structures**

[`facetTerminal4_of_face_formula`](../AFLean/AFEquality/FacetMeasure4.lean#L48)

</details>

### FacetPerturbation.lean

[AFLean/AFEquality/FacetPerturbation.lean](../AFLean/AFEquality/FacetPerturbation.lean)

扰动有限个面的参数，保留所需的活跃面见证并取得一般位置。

Perturbs finitely many facet parameters to obtain general position while preserving the required active-facet witnesses.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`nearby_active_witness`](../AFLean/AFEquality/FacetPerturbation.lean#L15) · [`generic_facet_perturbation`](../AFLean/AFEquality/FacetPerturbation.lean#L55)

**定义与结构 · Definitions and structures**

[`activeWitness`](../AFLean/AFEquality/FacetPerturbation.lean#L11)

</details>

### FacetPrismVolume.lean

[AFLean/AFEquality/FacetPrismVolume.lean](../AFLean/AFEquality/FacetPrismVolume.lean)

用正交坐标分解和测度保持性，证明沿法向生成的棱柱体积公式。

Uses orthogonal coordinates and measure preservation to compute the volume of a prism in a normal direction.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`dot_flip'`](../AFLean/AFEquality/FacetPrismVolume.lean#L8) · [`assembly_value`](../AFLean/AFEquality/FacetPrismVolume.lean#L15) · [`assembly_preserves_dot`](../AFLean/AFEquality/FacetPrismVolume.lean#L18) · [`facet_frame_measurePreserving`](../AFLean/AFEquality/FacetPrismVolume.lean#L40) · [`normal_segment_description`](../AFLean/AFEquality/FacetPrismVolume.lean#L69) · [`normal_prism_volume`](../AFLean/AFEquality/FacetPrismVolume.lean#L78)

**定义与结构 · Definitions and structures**

[`frameAssembly`](../AFLean/AFEquality/FacetPrismVolume.lean#L10)

</details>

### FacetPyramidVolume.lean

[AFLean/AFEquality/FacetPyramidVolume.lean](../AFLean/AFEquality/FacetPyramidVolume.lean)

描述以面为底的锥体切片并积分，得到多面体面锥的体积公式。

Computes facet-pyramid volume by describing and integrating slices of the cone over a facet.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`origin_pyramid_description`](../AFLean/AFEquality/FacetPyramidVolume.lean#L11) · [`sheet_membership`](../AFLean/AFEquality/FacetPyramidVolume.lean#L29) · [`section_power_integral`](../AFLean/AFEquality/FacetPyramidVolume.lean#L59) · [`facet_pyramid_volume`](../AFLean/AFEquality/FacetPyramidVolume.lean#L74)

</details>

### FacetShellGeometry.lean

[AFLean/AFEquality/FacetShellGeometry.lean](../AFLean/AFEquality/FacetShellGeometry.lean)

描述支撑面收缩后的点与投影，控制一阶变分中的面的运动。

Describes points and projections on contracted facets and controls their motion in the first variation.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`mem_contractedFacet`](../AFLean/AFEquality/FacetShellGeometry.lean#L12) · [`normal_bound`](../AFLean/AFEquality/FacetShellGeometry.lean#L20) · [`projected_row`](../AFLean/AFEquality/FacetShellGeometry.lean#L24) · [`contracted_facet_motion`](../AFLean/AFEquality/FacetShellGeometry.lean#L31)

**定义与结构 · Definitions and structures**

[`contractedFacet`](../AFLean/AFEquality/FacetShellGeometry.lean#L9)

</details>

### FacetShellVolumes.lean

[AFLean/AFEquality/FacetShellVolumes.lean](../AFLean/AFEquality/FacetShellVolumes.lean)

比较伸缩切片和收缩面的体积，得到增加体积的下界。

Compares scaled slices with contracted facet volumes to give a lower bound on the increment in volume.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`radial_interval`](../AFLean/AFEquality/FacetShellVolumes.lean#L10) · [`unscaled_interval`](../AFLean/AFEquality/FacetShellVolumes.lean#L27) · [`realVolume_nonneg_smul`](../AFLean/AFEquality/FacetShellVolumes.lean#L31) · [`projected_contraction_volume`](../AFLean/AFEquality/FacetShellVolumes.lean#L37) · [`facet_shell_lower`](../AFLean/AFEquality/FacetShellVolumes.lean#L47)

**定义与结构 · Definitions and structures**

[`pyramid`](../AFLean/AFEquality/FacetShellVolumes.lean#L8)

</details>

### FacetVariationMeasure.lean

[AFLean/AFEquality/FacetVariationMeasure.lean](../AFLean/AFEquality/FacetVariationMeasure.lean)

从有限凸包的第一变分构造有限测度，将第一变分公式扩展到任意凸测试体。

Constructs a finite measure from first variation on a finite convex hull and extends the formula to arbitrary convex test bodies.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`smul_pointBody`](../AFLean/AFEquality/FacetVariationMeasure.lean#L8) · [`first_variation_arbitrary_test`](../AFLean/AFEquality/FacetVariationMeasure.lean#L15) · [`finite_hull_first_variation_measure`](../AFLean/AFEquality/FacetVariationMeasure.lean#L37)

</details>

### FacetVolumeUpper.lean

[AFLean/AFEquality/FacetVolumeUpper.lean](../AFLean/AFEquality/FacetVolumeUpper.lean)

使用径向的面参数建立面的体积上界，提供一阶变分的上估计。

Uses a radial facet parameter to derive an upper volume bound for the first variation.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`radial_facet_parameter`](../AFLean/AFEquality/FacetVolumeUpper.lean#L10) · [`facet_volume_majorant`](../AFLean/AFEquality/FacetVolumeUpper.lean#L51)

</details>

### FanBochnerFour.lean

[AFLean/AFEquality/FanBochnerFour.lean](../AFLean/AFEquality/FanBochnerFour.lean)

在四维共同法扇上证明嵌套面和局部平方和的 Bochner 公式。

Proves the four-dimensional Bochner formula on common fans using nested faces and local sums of squares.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`zero_reference`](../AFLean/AFEquality/FanBochnerFour.lean#L12) · [`origin_on_fan`](../AFLean/AFEquality/FanBochnerFour.lean#L21) · [`local_square`](../AFLean/AFEquality/FanBochnerFour.lean#L43) · [`nested_faces`](../AFLean/AFEquality/FanBochnerFour.lean#L64) · [`fan_square`](../AFLean/AFEquality/FanBochnerFour.lean#L89)

**定义与结构 · Definitions and structures**

[`ambientArea`](../AFLean/AFEquality/FanBochnerFour.lean#L30) · [`face`](../AFLean/AFEquality/FanBochnerFour.lean#L35) · [`axisMass`](../AFLean/AFEquality/FanBochnerFour.lean#L38)

</details>

### FanIncidence.lean

[AFLean/AFEquality/FanIncidence.lean](../AFLean/AFEquality/FanIncidence.lean)

证明共同法扇的关联关系连通，并由此辨认固定空间。

Proves that the incidence relation on the common fan is connected and identifies its fixed space.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`fan_incidence_connected`](../AFLean/AFEquality/FanIncidence.lean#L13) · [`fan_fixed_space`](../AFLean/AFEquality/FanIncidence.lean#L68)

</details>

### FanNumericalFour.lean

[AFLean/AFEquality/FanNumericalFour.lean](../AFLean/AFEquality/FanNumericalFour.lean)

用四维法扇上的行列式和二次型计算推出该模型的普通 AF。

Derives ordinary AF in the four-dimensional fan model through determinant and quadratic-form computations.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`determinant`](../AFLean/AFEquality/FanNumericalFour.lean#L16) · [`ordinary_on_fan`](../AFLean/AFEquality/FanNumericalFour.lean#L32)

**定义与结构 · Definitions and structures**

[`edgeIncrease`](../AFLean/AFEquality/FanNumericalFour.lean#L9)

</details>

### FanRealization.lean

[AFLean/AFEquality/FanRealization.lean](../AFLean/AFEquality/FanRealization.lean)

将相容的法扇支撑数据实现为实际凸多面体，并构造生成元。

Realizes compatible support data on a fan as actual convex polytopes and constructs generators.

<details>
<summary>源码中的声明 · Declarations (16)</summary>

**定理与验证 · Theorems and checks**

[`evalNormal_eq`](../AFLean/AFEquality/FanRealization.lean#L22) · [`dotSwap`](../AFLean/AFEquality/FanRealization.lean#L25) · [`at_vertex`](../AFLean/AFEquality/FanRealization.lean#L28) · [`combineNormals`](../AFLean/AFEquality/FanRealization.lean#L42) · [`cone_support`](../AFLean/AFEquality/FanRealization.lean#L49) · [`displace_vertices`](../AFLean/AFEquality/FanRealization.lean#L73) · [`fan_difference_of_compatible_heights`](../AFLean/AFEquality/FanRealization.lean#L98) · [`realize_array`](../AFLean/AFEquality/FanRealization.lean#L129) · [`fan_support_realization`](../AFLean/AFEquality/FanRealization.lean#L149) · [`fan_realizes_compatible_bodies`](../AFLean/AFEquality/FanRealization.lean#L191) · [`fan_body_generators`](../AFLean/AFEquality/FanRealization.lean#L228)

**定义与结构 · Definitions and structures**

[`fanVertexHull`](../AFLean/AFEquality/FanRealization.lean#L13) · [`evalNormal`](../AFLean/AFEquality/FanRealization.lean#L19) · [`facetCone`](../AFLean/AFEquality/FanRealization.lean#L67) · [`compatibleFanHeights`](../AFLean/AFEquality/FanRealization.lean#L92) · [`bodyOnFan`](../AFLean/AFEquality/FanRealization.lean#L221)

</details>

### FanSignature.lean

[AFLean/AFEquality/FanSignature.lean](../AFLean/AFEquality/FanSignature.lean)

从谱条件和面矩阵条件推出原始子空间上的符号结论。

Derives the sign of the form on the primitive subspace from spectral and facet-matrix hypotheses.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`spectral_primitive`](../AFLean/AFEquality/FanSignature.lean#L10) · [`row_primitive`](../AFLean/AFEquality/FanSignature.lean#L32)

</details>

### FanThickening.lean

[AFLean/AFEquality/FanThickening.lean](../AFLean/AFEquality/FanThickening.lean)

厚化共同法扇的参照凸体，控制支撑高度并保证低维面坐标内点。

Thickens reference polytopes on a common fan to control support heights and ensure interior points in the lower-dimensional facet charts.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`hull_height`](../AFLean/AFEquality/FanThickening.lean#L8) · [`reference_fan_heights`](../AFLean/AFEquality/FanThickening.lean#L25) · [`thickened_reference_on_fan`](../AFLean/AFEquality/FanThickening.lean#L32) · [`facet_chart_interior`](../AFLean/AFEquality/FanThickening.lean#L65) · [`thickened_facet_interior`](../AFLean/AFEquality/FanThickening.lean#L95)

</details>

### FilteredReplacement4.lean

[AFLean/AFEquality/FilteredReplacement4.lean](../AFLean/AFEquality/FilteredReplacement4.lean)

在四维光滑模型中表达测试函数的配对和算子范数，证明带谱筛选的首次参照体替换估计。

Expresses test pairings and operator norms in the smooth four-dimensional model and proves the first replacement estimate after spectral filtering.

<details>
<summary>源码中的声明 · Declarations (14)</summary>

**定理与验证 · Theorems and checks**

[`scaleTest_support`](../AFLean/AFEquality/FilteredReplacement4.lean#L13) · [`virtual_C2`](../AFLean/AFEquality/FilteredReplacement4.lean#L34) · [`actual_test_inner`](../AFLean/AFEquality/FilteredReplacement4.lean#L65) · [`actual_operator_norm`](../AFLean/AFEquality/FilteredReplacement4.lean#L73) · [`op_reference`](../AFLean/AFEquality/FilteredReplacement4.lean#L87) · [`first_filtered_replacement`](../AFLean/AFEquality/FilteredReplacement4.lean#L96)

**定义与结构 · Definitions and structures**

[`scaleTestBody`](../AFLean/AFEquality/FilteredReplacement4.lean#L10) · [`virtualTests4`](../AFLean/AFEquality/FilteredReplacement4.lean#L17) · [`hilbert4`](../AFLean/AFEquality/FilteredReplacement4.lean#L40) · [`valueCont`](../AFLean/AFEquality/FilteredReplacement4.lean#L42) · [`operatorCont`](../AFLean/AFEquality/FilteredReplacement4.lean#L48) · [`valueMap`](../AFLean/AFEquality/FilteredReplacement4.lean#L59) · [`operatorMap`](../AFLean/AFEquality/FilteredReplacement4.lean#L62) · [`referenceTest`](../AFLean/AFEquality/FilteredReplacement4.lean#L82)

</details>

### FiniteAreaCriterion.lean

[AFLean/AFEquality/FiniteAreaCriterion.lean](../AFLean/AFEquality/FiniteAreaCriterion.lean)

将有限面积表示与多面体 AF 假设用于三维取等或全维主定理的归约。

Uses finite area representations and a polytopal AF hypothesis to obtain three-dimensional equality or reduce the main theorem in all dimensions.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`area_of_finite_area`](../AFLean/AFEquality/FiniteAreaCriterion.lean#L14) · [`loritz_three_of_finite_AF`](../AFLean/AFEquality/FiniteAreaCriterion.lean#L44) · [`paper_of_finite_AF_and_high_area`](../AFLean/AFEquality/FiniteAreaCriterion.lean#L64)

**定义与结构 · Definitions and structures**

[`FiniteAreaRepresentation`](../AFLean/AFEquality/FiniteAreaCriterion.lean#L9)

</details>

### FiniteEuclideanInputs.lean

[AFLean/AFEquality/FiniteEuclideanInputs.lean](../AFLean/AFEquality/FiniteEuclideanInputs.lean)

从多面体面求和公式推导面积表示，并将空间维的输入降到平面。

Derives area representations from polytopal facet sums and passes inputs from space to the plane.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`faces_extend_test`](../AFLean/AFEquality/FiniteEuclideanInputs.lean#L20) · [`all_area_of_polytope_faces`](../AFLean/AFEquality/FiniteEuclideanInputs.lean#L39) · [`planar_AF_of_spatial`](../AFLean/AFEquality/FiniteEuclideanInputs.lean#L48) · [`paper_of_finite_AF_and_faces`](../AFLean/AFEquality/FiniteEuclideanInputs.lean#L56)

**定义与结构 · Definitions and structures**

[`FinitePolytopeFaceSum`](../AFLean/AFEquality/FiniteEuclideanInputs.lean#L9)

</details>

### FinitePolar.lean

[AFLean/AFEquality/FinitePolar.lean](../AFLean/AFEquality/FinitePolar.lean)

证明极体的双极、紧性与有限表示，把有限凸包和半空间描述联系起来。

Proves bipolarity, compactness, and finite representations of polar bodies, relating finite convex hulls to halfspace descriptions.

<details>
<summary>源码中的声明 · Declarations (10)</summary>

**定理与验证 · Theorems and checks**

[`dotFlip`](../AFLean/AFEquality/FinitePolar.lean#L8) · [`dotScale`](../AFLean/AFEquality/FinitePolar.lean#L9) · [`normalize_normal`](../AFLean/AFEquality/FinitePolar.lean#L12) · [`polar_hull`](../AFLean/AFEquality/FinitePolar.lean#L31) · [`finite_polar_rows`](../AFLean/AFEquality/FinitePolar.lean#L43) · [`bipolar_body`](../AFLean/AFEquality/FinitePolar.lean#L67) · [`compact_polar_of_interior`](../AFLean/AFEquality/FinitePolar.lean#L87) · [`finite_polar_hull`](../AFLean/AFEquality/FinitePolar.lean#L110) · [`finite_hull_halfspaces`](../AFLean/AFEquality/FinitePolar.lean#L127)

**定义与结构 · Definitions and structures**

[`coordinatePolar`](../AFLean/AFEquality/FinitePolar.lean#L28)

</details>

### FiniteTupleCharts4.lean

[AFLean/AFEquality/FiniteTupleCharts4.lean](../AFLean/AFEquality/FiniteTupleCharts4.lean)

由 Minkowski 和的描述构造四维有限元组的共同面坐标，并建立逼近版本的取等判据。

Constructs common facet charts for finite four-dimensional tuples from Minkowski sum descriptions and obtains an approximation-based equality criterion.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`common_data_of_sum_description4`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L46) · [`thicken_limit`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L85) · [`common_fan_sequence_of_sums4`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L105) · [`loritz4_of_sum_descriptions`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L129)

**定义与结构 · Definitions and structures**

[`ClassicalFaces4`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L11) · [`SumDescription4`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L23) · [`thickenTuple4`](../AFLean/AFEquality/FiniteTupleCharts4.lean#L40)

</details>

### FirstVariation4.lean

[AFLean/AFEquality/FirstVariation4.lean](../AFLean/AFEquality/FirstVariation4.lean)

在四维光滑凸体模型中证明几何体积第一变分及实际混合体积曲率公式。

Proves geometric first variation and the actual mixed-volume curvature formula in the smooth four-dimensional model.

<details>
<summary>源码中的声明 · Declarations (11)</summary>

**定理与验证 · Theorems and checks**

[`ballNhds`](../AFLean/AFEquality/FirstVariation4.lean#L11) · [`zero_add_mem`](../AFLean/AFEquality/FirstVariation4.lean#L17) · [`summand_defect`](../AFLean/AFEquality/FirstVariation4.lean#L24) · [`centered_reciprocity`](../AFLean/AFEquality/FirstVariation4.lean#L52) · [`translate_first`](../AFLean/AFEquality/FirstVariation4.lean#L71) · [`translate_matrix`](../AFLean/AFEquality/FirstVariation4.lean#L90) · [`actual_mixedQ_curvature`](../AFLean/AFEquality/FirstVariation4.lean#L95) · [`geometric_first_variation`](../AFLean/AFEquality/FirstVariation4.lean#L107)

**定义与结构 · Definitions and structures**

[`ball`](../AFLean/AFEquality/FirstVariation4.lean#L9) · [`defect`](../AFLean/AFEquality/FirstVariation4.lean#L20) · [`translate`](../AFLean/AFEquality/FirstVariation4.lean#L66)

</details>

### FitLimit4.lean

[AFLean/AFEquality/FitLimit4.lean](../AFLean/AFEquality/FitLimit4.lean)

研究四维最优平移拟合误差的非负性、零误差判据和连续性，处理共同拟合的极限。

Studies nonnegativity, zero-error equivalence, and continuity of the optimal four-dimensional translation error and passes common fits to the limit.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`fitError4_nonneg`](../AFLean/AFEquality/FitLimit4.lean#L15) · [`fitError4_eq_zero_iff`](../AFLean/AFEquality/FitLimit4.lean#L18) · [`fitError4_tendsto`](../AFLean/AFEquality/FitLimit4.lean#L26) · [`fitError4_gap`](../AFLean/AFEquality/FitLimit4.lean#L44) · [`common_fit_limit4`](../AFLean/AFEquality/FitLimit4.lean#L65) · [`common_fit_iff_approx4`](../AFLean/AFEquality/FitLimit4.lean#L98)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/FitLimit4.lean#L9) · [`fitError4`](../AFLean/AFEquality/FitLimit4.lean#L12)

</details>

### FiveFacetCore4.lean

[AFLean/AFEquality/FiveFacetCore4.lean](../AFLean/AFEquality/FiveFacetCore4.lean)

构造内接四维五面单纯形，给出终点拟合和依赖经典公式的四维取等判据。

Constructs an inscribed four-dimensional simplex with five facets, gives a terminal fit, and derives an equality criterion from classical formulas.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`diagonal_positive4`](../AFLean/AFEquality/FiveFacetCore4.lean#L10) · [`strict_rays`](../AFLean/AFEquality/FiveFacetCore4.lean#L33) · [`radius_bound`](../AFLean/AFEquality/FiveFacetCore4.lean#L45) · [`five_facet_terminal_in4`](../AFLean/AFEquality/FiveFacetCore4.lean#L65) · [`loritz4_of_classical_formulas`](../AFLean/AFEquality/FiveFacetCore4.lean#L128)

**定义与结构 · Definitions and structures**

[`coordinateRay`](../AFLean/AFEquality/FiveFacetCore4.lean#L25) · [`diagonalRay`](../AFLean/AFEquality/FiveFacetCore4.lean#L28) · [`fiveRays`](../AFLean/AFEquality/FiveFacetCore4.lean#L31)

</details>

### FiveTests4.lean

[AFLean/AFEquality/FiveTests4.lean](../AFLean/AFEquality/FiveTests4.lean)

用有限维线性代数证明四维共同平移失败可由至多五个方向检测。

Uses finite-dimensional linear algebra to show that failure of a four-dimensional common translation can be detected in at most five directions.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`linear_coordinates4`](../AFLean/AFEquality/FiveTests4.lean#L15) · [`no_fit_iff_five4`](../AFLean/AFEquality/FiveTests4.lean#L27) · [`support_no_fit_iff_five4`](../AFLean/AFEquality/FiveTests4.lean#L85)

**定义与结构 · Definitions and structures**

[`fiveObstruction4`](../AFLean/AFEquality/FiveTests4.lean#L11)

</details>

### FixedAxisLimit4.lean

[AFLean/AFEquality/FixedAxisLimit4.lean](../AFLean/AFEquality/FixedAxisLimit4.lean)

在四维固定参照模型中证明混合体积型和拟合数据的连续性，传递根空间与定量估计。

Proves continuity of the mixed-volume form and fit data along a fixed four-dimensional axis and transfers radical and quantitative estimates to the limit.

<details>
<summary>源码中的声明 · Declarations (15)</summary>

**定理与验证 · Theorems and checks**

[`tupleMixedQ_continuous4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L28) · [`continuous_diag`](../AFLean/AFEquality/FixedAxisLimit4.lean#L36) · [`continuous_defect`](../AFLean/AFEquality/FixedAxisLimit4.lean#L42) · [`axisFit4_eq_moment`](../AFLean/AFEquality/FixedAxisLimit4.lean#L50) · [`tuple_form_diagonal4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L59) · [`axisFit4_change`](../AFLean/AFEquality/FixedAxisLimit4.lean#L66) · [`fixed_axis_radical_limit4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L80) · [`fixed_axis_quantitative_limit4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L127)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/FixedAxisLimit4.lean#L10) · [`tupleRefs4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L11) · [`pairArea4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L12) · [`tupleSupportDiff4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L14) · [`axisFit4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L17) · [`signedDiagonal4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L20) · [`axisDefect4`](../AFLean/AFEquality/FixedAxisLimit4.lean#L24)

</details>

### FlatFaceAtoms.lean

[AFLean/AFEquality/FlatFaceAtoms.lean](../AFLean/AFEquality/FlatFaceAtoms.lean)

处理平坦支撑情形，描述平行方向的面原子和法向线段对应的面积质量。

Handles flat supports and identifies the face atoms in parallel directions and the area mass associated with a normal segment.

<details>
<summary>源码中的声明 · Declarations (12)</summary>

**定理与验证 · Theorems and checks**

[`onLevel.add`](../AFLean/AFEquality/FlatFaceAtoms.lean#L11) · [`onLevel.volume_zero`](../AFLean/AFEquality/FlatFaceAtoms.lean#L17) · [`mixed_zero_on_parallel_levels`](../AFLean/AFEquality/FlatFaceAtoms.lean#L36) · [`normal_segment_support`](../AFLean/AFEquality/FlatFaceAtoms.lean#L56) · [`tangent_segment`](../AFLean/AFEquality/FlatFaceAtoms.lean#L61) · [`measure_on_two_normals`](../AFLean/AFEquality/FlatFaceAtoms.lean#L72) · [`realVolume_zero_of_level`](../AFLean/AFEquality/FlatFaceAtoms.lean#L122) · [`face_measure_two_normals`](../AFLean/AFEquality/FlatFaceAtoms.lean#L127) · [`parallel_face_atom`](../AFLean/AFEquality/FlatFaceAtoms.lean#L138) · [`polytope_atom_normal_segment4`](../AFLean/AFEquality/FlatFaceAtoms.lean#L160)

**定义与结构 · Definitions and structures**

[`onLevel`](../AFLean/AFEquality/FlatFaceAtoms.lean#L8) · [`normalSegment`](../AFLean/AFEquality/FlatFaceAtoms.lean#L54)

</details>

### FourDimensional.lean

[AFLean/AFEquality/FourDimensional.lean](../AFLean/AFEquality/FourDimensional.lean)

直接计算四维盒族的混合体积、AF 差值和取等条件。

Computes the mixed volume, AF deficit, and equality criterion for a family of four-dimensional boxes.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`edge4_nonneg`](../AFLean/AFEquality/FourDimensional.lean#L11) · [`boxVolume`](../AFLean/AFEquality/FourDimensional.lean#L20) · [`mixed4_boxes`](../AFLean/AFEquality/FourDimensional.lean#L27) · [`fourDimensional_deficit`](../AFLean/AFEquality/FourDimensional.lean#L39) · [`fourDimensional_equality_iff`](../AFLean/AFEquality/FourDimensional.lean#L49)

**定义与结构 · Definitions and structures**

[`edge4`](../AFLean/AFEquality/FourDimensional.lean#L9) · [`box4`](../AFLean/AFEquality/FourDimensional.lean#L18)

</details>

### FourDimensionalFacetAtoms.lean

[AFLean/AFEquality/FourDimensionalFacetAtoms.lean](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean)

用四维棱柱与极化公式识别多面体面积原子为三维混合面体积。

Uses four-dimensional prisms and polarization to identify a polytopal area atom as a three-dimensional mixed face volume.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`level_sum`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L10) · [`polar4`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L21) · [`polar3`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L30) · [`mixed_normal_prism4`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L42) · [`polytope_atom_is_mixed_face_volume4`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L79)

**定义与结构 · Definitions and structures**

[`levelBody`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L8) · [`delta`](../AFLean/AFEquality/FourDimensionalFacetAtoms.lean#L18)

</details>

### FourEqualityClosure.lean

[AFLean/AFEquality/FourEqualityClosure.lean](../AFLean/AFEquality/FourEqualityClosure.lean)

得到四维闭合取等定理及实际单位球版本，并将任意维剩余输入归约到更高维有限面积公式。

Obtains the closed four-dimensional equality theorem, including the actual unit ball, and reduces the remaining inputs in arbitrary dimension to higher-dimensional finite area formulas.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`loritz_four_unconditional`](../AFLean/AFEquality/FourEqualityClosure.lean#L9) · [`loritz_four_actual`](../AFLean/AFEquality/FourEqualityClosure.lean#L19) · [`paper_of_finite_AF_and_area_from_five`](../AFLean/AFEquality/FourEqualityClosure.lean#L42)

</details>

### FourNumericalAF.lean

[AFLean/AFEquality/FourNumericalAF.lean](../AFLean/AFEquality/FourNumericalAF.lean)

利用加厚参照体和棱上的估计，从有限数据推出普通四维 AF 不等式。

Uses thickening of reference bodies and ridge estimates to derive ordinary four-dimensional AF from finite data.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`carrier_finite`](../AFLean/AFEquality/FourNumericalAF.lean#L8) · [`thick_ridge`](../AFLean/AFEquality/FourNumericalAF.lean#L13) · [`thick_AF`](../AFLean/AFEquality/FourNumericalAF.lean#L33) · [`centered_finite_AF`](../AFLean/AFEquality/FourNumericalAF.lean#L67) · [`finite_AF`](../AFLean/AFEquality/FourNumericalAF.lean#L108) · [`four_ordinary_AF`](../AFLean/AFEquality/FourNumericalAF.lean#L123)

</details>


<a name="proof-modules-g-p"></a>

## 证明模块 G-P · Proof modules G-P

### Geometry.lean

[AFLean/AFEquality/Geometry.lean](../AFLean/AFEquality/Geometry.lean)

定义点、紧凸体、单位方向、支撑函数、混合体积、表示测度、支撑上的拟合以及主定理的命题类型。

Defines points, compact convex bodies, unit directions, support functions, mixed volume, representing measures, support fits, and the type of the main theorem.

<details>
<summary>源码中的声明 · Declarations (18)</summary>

**定理与验证 · Theorems and checks**

[`supportFn_continuous`](../AFLean/AFEquality/Geometry.lean#L20) · [`residual_continuous`](../AFLean/AFEquality/Geometry.lean#L29) · [`dot_continuous`](../AFLean/AFEquality/Geometry.lean#L36) · [`point_le_support`](../AFLean/AFEquality/Geometry.lean#L40) · [`mixedQ_comm`](../AFLean/AFEquality/Geometry.lean#L60) · [`fit_of_zero_integral`](../AFLean/AFEquality/Geometry.lean#L93)

**定义与结构 · Definitions and structures**

[`Point`](../AFLean/AFEquality/Geometry.lean#L12) · [`Body`](../AFLean/AFEquality/Geometry.lean#L13) · [`dot`](../AFLean/AFEquality/Geometry.lean#L14) · [`Dir`](../AFLean/AFEquality/Geometry.lean#L15) · [`supportFn`](../AFLean/AFEquality/Geometry.lean#L17) · [`residual`](../AFLean/AFEquality/Geometry.lean#L26) · [`realVolume`](../AFLean/AFEquality/Geometry.lean#L48) · [`mixedQ`](../AFLean/AFEquality/Geometry.lean#L53) · [`isUnitBall`](../AFLean/AFEquality/Geometry.lean#L70) · [`representsArea`](../AFLean/AFEquality/Geometry.lean#L75) · [`fits`](../AFLean/AFEquality/Geometry.lean#L80) · [`PaperTheorem`](../AFLean/AFEquality/Geometry.lean#L84)

</details>

### HalfspaceCones.lean

[AFLean/AFEquality/HalfspaceCones.lean](../AFLean/AFEquality/HalfspaceCones.lean)

从有限个半空间的活跃约束刻画最大点的法锥，并据此覆盖所需的面。

Characterizes normal cones at maximizing points through active halfspace constraints and uses them to cover the required facets.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`normalLinear_apply`](../AFLean/AFEquality/HalfspaceCones.lean#L14) · [`coordinates_of_linear`](../AFLean/AFEquality/HalfspaceCones.lean#L17) · [`eventually_feasible_direction`](../AFLean/AFEquality/HalfspaceCones.lean#L27) · [`maximizing_normal_cone`](../AFLean/AFEquality/HalfspaceCones.lean#L48) · [`facet_cover_of_descriptions`](../AFLean/AFEquality/HalfspaceCones.lean#L97)

**定义与结构 · Definitions and structures**

[`halfspaceRegion`](../AFLean/AFEquality/HalfspaceCones.lean#L8) · [`normalLinear`](../AFLean/AFEquality/HalfspaceCones.lean#L11)

</details>

### HalfspaceVertices.lean

[AFLean/AFEquality/HalfspaceVertices.lean](../AFLean/AFEquality/HalfspaceVertices.lean)

证明有限半空间交的极点具有张成空间的活跃法向，并取得有限顶点表示。

Shows that extreme points of a finite halfspace intersection have spanning active normals and obtains a finite vertex representation.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`active_normals_span`](../AFLean/AFEquality/HalfspaceVertices.lean#L11) · [`finite_halfspace_extremes`](../AFLean/AFEquality/HalfspaceVertices.lean#L46) · [`halfspace_vertices_exist`](../AFLean/AFEquality/HalfspaceVertices.lean#L87)

**定义与结构 · Definitions and structures**

[`HalfspaceVertexData`](../AFLean/AFEquality/HalfspaceVertices.lean#L75) · [`commonFacetData4_from_halfspaces`](../AFLean/AFEquality/HalfspaceVertices.lean#L132)

</details>

### HomogeneousCone4.lean

[AFLean/AFEquality/HomogeneousCone4.lean](../AFLean/AFEquality/HomogeneousCone4.lean)

利用齐次性把四维锥映射在单位方向的计算推广到整条正射线，得到导数及雅可比。

Uses homogeneity to extend the four-dimensional cone-map derivative and Jacobian from the unit sphere to each positive ray.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`deriv_at_scale`](../AFLean/AFEquality/HomogeneousCone4.lean#L11) · [`fderiv_homogeneous_ray`](../AFLean/AFEquality/HomogeneousCone4.lean#L29) · [`support_positive_homogeneous`](../AFLean/AFEquality/HomogeneousCone4.lean#L42) · [`supportCone_homogeneous`](../AFLean/AFEquality/HomogeneousCone4.lean#L52) · [`supportCone_diff_unit`](../AFLean/AFEquality/HomogeneousCone4.lean#L57) · [`supportCone_deriv_ray`](../AFLean/AFEquality/HomogeneousCone4.lean#L62) · [`supportCone_jacobian_ray`](../AFLean/AFEquality/HomogeneousCone4.lean#L67)

</details>

### HullOrthogonality.lean

[AFLean/AFEquality/HullOrthogonality.lean](../AFLean/AFEquality/HullOrthogonality.lean)

用凸包的并交体积关系证明支撑函数差的正负部分所需的正交性质。

Uses a convex-hull union and intersection volume relation to prove the orthogonality needed for the positive and negative parts of a support-function difference.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`hull_contains`](../AFLean/AFEquality/HullOrthogonality.lean#L10) · [`double_hull_union`](../AFLean/AFEquality/HullOrthogonality.lean#L14) · [`separated_inter`](../AFLean/AFEquality/HullOrthogonality.lean#L52) · [`hull_volume_valuation`](../AFLean/AFEquality/HullOrthogonality.lean#L91) · [`hull_orthogonality`](../AFLean/AFEquality/HullOrthogonality.lean#L107)

</details>

### InnerPolytope4.lean

[AFLean/AFEquality/InnerPolytope4.lean](../AFLean/AFEquality/InnerPolytope4.lean)

构造实际凸体的内部有限凸包逼近，形成四维 Minkowski 和序列并接入取等归约。

Builds inner finite-hull approximations and four-dimensional Minkowski sum sequences for use in the equality reduction.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`FiniteHull.add`](../AFLean/AFEquality/InnerPolytope4.lean#L11) · [`finiteHull_point`](../AFLean/AFEquality/InnerPolytope4.lean#L19) · [`finite_hull_net`](../AFLean/AFEquality/InnerPolytope4.lean#L24) · [`sum_description_of_finite_hulls4`](../AFLean/AFEquality/InnerPolytope4.lean#L55) · [`inner_sum_sequence4`](../AFLean/AFEquality/InnerPolytope4.lean#L73) · [`loritz4_of_classical_facet_inputs`](../AFLean/AFEquality/InnerPolytope4.lean#L96)

**定义与结构 · Definitions and structures**

[`FiniteHull`](../AFLean/AFEquality/InnerPolytope4.lean#L8) · [`FacetRepresentation4`](../AFLean/AFEquality/InnerPolytope4.lean#L47)

</details>

### IntrinsicGeometry.lean

[AFLean/AFEquality/IntrinsicGeometry.lean](../AFLean/AFEquality/IntrinsicGeometry.lean)

把实际面的几何配对和比较转为一次参照体替换的内在几何结论。

Converts geometric pairings and comparisons on actual facets into an intrinsic one-step reference replacement.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`intrinsic_geometric_step`](../AFLean/AFEquality/IntrinsicGeometry.lean#L12)

</details>

### IntrinsicReplacement.lean

[AFLean/AFEquality/IntrinsicReplacement.lean](../AFLean/AFEquality/IntrinsicReplacement.lean)

证明四种面质量之间的替换界，并把逐步拟合误差合并成望远镜估计。

Bounds the four facet masses under replacement and telescopes the stepwise fitting errors.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`intrinsic_replacement_bounds`](../AFLean/AFEquality/IntrinsicReplacement.lean#L11) · [`four_mass_replacement`](../AFLean/AFEquality/IntrinsicReplacement.lean#L64) · [`telescoping_facet_fit`](../AFLean/AFEquality/IntrinsicReplacement.lean#L95)

</details>

### IrredundantFacets.lean

[AFLean/AFEquality/IrredundantFacets.lean](../AFLean/AFEquality/IrredundantFacets.lean)

将有限凸包写成无冗余的面半空间形式，连接四维混合体积面公式与取等判据。

Writes finite convex hulls in irredundant facet-halfspace form and connects the four-dimensional mixed-volume facet formula to equality.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`irredundant_finite_hull`](../AFLean/AFEquality/IrredundantFacets.lean#L11) · [`finite_facet_representation4`](../AFLean/AFEquality/IrredundantFacets.lean#L84) · [`loritz4_from_mixed_volume_formulas`](../AFLean/AFEquality/IrredundantFacets.lean#L91)

</details>

### JointFacetMoments.lean

[AFLean/AFEquality/JointFacetMoments.lean](../AFLean/AFEquality/JointFacetMoments.lean)

用有限多个测试凸体的共同 Minkowski 和构造共享面方向，同时得到所需的面积积分表示。

Uses a common Minkowski sum of finitely many test bodies to obtain shared facet directions and simultaneous area integral representations.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`finite_body_sum`](../AFLean/AFEquality/JointFacetMoments.lean#L8) · [`joint_polytope_area_moments`](../AFLean/AFEquality/JointFacetMoments.lean#L18)

</details>

### LoritzCriterion4.lean

[AFLean/AFEquality/LoritzCriterion4.lean](../AFLean/AFEquality/LoritzCriterion4.lean)

连接四维实际混合面积测度与支撑拟合，建立给定逼近数据时的四维取等判据。

Connects actual four-dimensional mixed area measures with support fits and gives an equality criterion from the stipulated approximation data.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`actualMixedArea4_represents`](../AFLean/AFEquality/LoritzCriterion4.lean#L12) · [`equality_of_fit4`](../AFLean/AFEquality/LoritzCriterion4.lean#L17) · [`loritz4_of_approximation`](../AFLean/AFEquality/LoritzCriterion4.lean#L24)

**定义与结构 · Definitions and structures**

[`actualMixedArea4`](../AFLean/AFEquality/LoritzCriterion4.lean#L9)

</details>

### LoritzSufficiency4.lean

[AFLean/AFEquality/LoritzSufficiency4.lean](../AFLean/AFEquality/LoritzSufficiency4.lean)

证明四维测试测度集中在球参照测度的支撑上，由共同平移推出 AF 取等。

Proves that four-dimensional test measures are carried by the unit-ball measure support and derives AF equality from a common translation.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`dominated_smooth_test`](../AFLean/AFEquality/LoritzSufficiency4.lean#L8) · [`mixedArea_on_ball_support4`](../AFLean/AFEquality/LoritzSufficiency4.lean#L38) · [`loritz_sufficiency4`](../AFLean/AFEquality/LoritzSufficiency4.lean#L68)

</details>

### MeasureGeometry.lean

[AFLean/AFEquality/MeasureGeometry.lean](../AFLean/AFEquality/MeasureGeometry.lean)

证明球面支撑函数可积、点的混合体积为零及表示测度重心为零。

Proves support-function integrability on the sphere, vanishing mixed volume for a singleton, and zero centroid for representing measures.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`sphere_integrable`](../AFLean/AFEquality/MeasureGeometry.lean#L28) · [`point_support`](../AFLean/AFEquality/MeasureGeometry.lean#L37) · [`translate_volume`](../AFLean/AFEquality/MeasureGeometry.lean#L44) · [`mixedQ_point`](../AFLean/AFEquality/MeasureGeometry.lean#L52) · [`centroid_of_representation`](../AFLean/AFEquality/MeasureGeometry.lean#L67)

**定义与结构 · Definitions and structures**

[`dirCompact`](../AFLean/AFEquality/MeasureGeometry.lean#L9) · [`dirBorel`](../AFLean/AFEquality/MeasureGeometry.lean#L25) · [`pointBody`](../AFLean/AFEquality/MeasureGeometry.lean#L34)

</details>

### MixedArea4.lean

[AFLean/AFEquality/MixedArea4.lean](../AFLean/AFEquality/MixedArea4.lean)

从非负混合曲率密度开始，构造并刻画任意四维凸体的唯一混合面积测度。

Starts from a nonnegative mixed curvature density and constructs the unique mixed area measure for arbitrary four-dimensional convex bodies.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`disc3_nonneg_psd`](../AFLean/AFEquality/MixedArea4.lean#L10) · [`mixedDensity_continuous`](../AFLean/AFEquality/MixedArea4.lean#L30) · [`mixedDensity_nonneg`](../AFLean/AFEquality/MixedArea4.lean#L37) · [`mixedArea_integral`](../AFLean/AFEquality/MixedArea4.lean#L44) · [`mixedArea_represents`](../AFLean/AFEquality/MixedArea4.lean#L53) · [`existsUnique_mixedArea4`](../AFLean/AFEquality/MixedArea4.lean#L83)

**定义与结构 · Definitions and structures**

[`mixedDensity`](../AFLean/AFEquality/MixedArea4.lean#L28) · [`mixedArea`](../AFLean/AFEquality/MixedArea4.lean#L41)

</details>

### MixedCurvature4.lean

[AFLean/AFEquality/MixedCurvature4.lean](../AFLean/AFEquality/MixedCurvature4.lean)

处理四维混合曲率密度的零重心、光滑测试体的可加性和混合体积的第一变分表述。

Proves zero centroid for four-dimensional mixed curvature densities, additivity for smooth test bodies, and a first-variation description of mixed volume.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_add_smooth`](../AFLean/AFEquality/MixedCurvature4.lean#L11) · [`form_point₂`](../AFLean/AFEquality/MixedCurvature4.lean#L23) · [`curvature_centroid`](../AFLean/AFEquality/MixedCurvature4.lean#L33) · [`mixedQ_of_first_variation`](../AFLean/AFEquality/MixedCurvature4.lean#L44)

**定义与结构 · Definitions and structures**

[`symmetricForm`](../AFLean/AFEquality/MixedCurvature4.lean#L8) · [`pt`](../AFLean/AFEquality/MixedCurvature4.lean#L18)

</details>

### MixedDiagonalVolume.lean

[AFLean/AFEquality/MixedDiagonalVolume.lean](../AFLean/AFEquality/MixedDiagonalVolume.lean)

计算重复凸体的混合体积，得到其普通体积、面表示及缩放公式。

Computes mixed volumes with repeated convex bodies, yielding ordinary volume, facet representations, and dilation identities.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`power_increment`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L10) · [`top_difference`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L21) · [`diagonal_difference`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L45) · [`volume_nsmul`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L56) · [`mixedQ_diagonal_volume`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L66) · [`mixedQ_diagonal_facet_measure`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L91) · [`mixedQ_diagonal_dilation`](../AFLean/AFEquality/MixedDiagonalVolume.lean#L115)

</details>

### MixedFacetReplacement.lean

[AFLean/AFEquality/MixedFacetReplacement.lean](../AFLean/AFEquality/MixedFacetReplacement.lean)

建立虚支撑差在面轴上的不等式，并导出一次混合面替换估计。

Establishes an inequality for virtual support functions along a facet axis and derives a one-step mixed facet replacement.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`virtual_axis_inequality`](../AFLean/AFEquality/MixedFacetReplacement.lean#L9) · [`mixed_facet_replacement`](../AFLean/AFEquality/MixedFacetReplacement.lean#L31)

**定义与结构 · Definitions and structures**

[`facetPullback`](../AFLean/AFEquality/MixedFacetReplacement.lean#L23)

</details>

### MixedOrder4.lean

[AFLean/AFEquality/MixedOrder4.lean](../AFLean/AFEquality/MixedOrder4.lean)

证明四维混合体积参数的对称性与单调性，并给出球参照的面积表示。

Proves symmetry and monotonicity of four-dimensional mixed-volume arguments and gives an area representation for ball references.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_swap_pairs4`](../AFLean/AFEquality/MixedOrder4.lean#L12) · [`mixedQ_first_mono4`](../AFLean/AFEquality/MixedOrder4.lean#L23) · [`mixedQ_references_mono4`](../AFLean/AFEquality/MixedOrder4.lean#L39) · [`ball_triple_area4`](../AFLean/AFEquality/MixedOrder4.lean#L48)

</details>

### MixedRidgeInduction.lean

[AFLean/AFEquality/MixedRidgeInduction.lean](../AFLean/AFEquality/MixedRidgeInduction.lean)

用棱的邻接方向、正权和低维支撑条件，把普通 AF 归纳推广到高维。

Uses adjacent ridge directions, positive weights, and lower-dimensional support conditions to lift ordinary AF to higher dimensions.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`flip`](../AFLean/AFEquality/MixedRidgeInduction.lean#L9) · [`incident_direction`](../AFLean/AFEquality/MixedRidgeInduction.lean#L14) · [`tangent_dot`](../AFLean/AFEquality/MixedRidgeInduction.lean#L47) · [`tangent_decomposition`](../AFLean/AFEquality/MixedRidgeInduction.lean#L54) · [`joint_contact`](../AFLean/AFEquality/MixedRidgeInduction.lean#L68) · [`ridge_height`](../AFLean/AFEquality/MixedRidgeInduction.lean#L91) · [`support_forces_increase`](../AFLean/AFEquality/MixedRidgeInduction.lean#L121) · [`ordinary_of_ridge_support`](../AFLean/AFEquality/MixedRidgeInduction.lean#L179) · [`positive_ridge`](../AFLean/AFEquality/MixedRidgeInduction.lean#L200) · [`model_ridge_interior`](../AFLean/AFEquality/MixedRidgeInduction.lean#L225) · [`thick_ridge`](../AFLean/AFEquality/MixedRidgeInduction.lean#L278)

**定义与结构 · Definitions and structures**

[`facetMeasure`](../AFLean/AFEquality/MixedRidgeInduction.lean#L118) · [`ridgeFace`](../AFLean/AFEquality/MixedRidgeInduction.lean#L194)

</details>

### MomentReplacement.lean

[AFLean/AFEquality/MomentReplacement.lean](../AFLean/AFEquality/MomentReplacement.lean)

在给定预解方程可解与光滑矩界时，推出参照体替换的正反向估计。

Derives forward and reverse replacement estimates from solvability of a resolvent equation and given bounds for smooth moments.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`replacement_from_smooth_moments`](../AFLean/AFEquality/MomentReplacement.lean#L12)

</details>

### NormalPrism.lean

[AFLean/AFEquality/NormalPrism.lean](../AFLean/AFEquality/NormalPrism.lean)

用正交切向坐标与法向区间分解，建立棱柱的混合体积公式。

Establishes the mixed-volume formula for a prism by decomposing it into tangent coordinates and a normal segment.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`level_add`](../AFLean/AFEquality/NormalPrism.lean#L10) · [`level_subsum`](../AFLean/AFEquality/NormalPrism.lean#L18) · [`chart_subsum`](../AFLean/AFEquality/NormalPrism.lean#L24) · [`split_subsets`](../AFLean/AFEquality/NormalPrism.lean#L34) · [`mixed_normal_prism`](../AFLean/AFEquality/NormalPrism.lean#L58)

**定义与结构 · Definitions and structures**

[`level`](../AFLean/AFEquality/NormalPrism.lean#L8)

</details>

### NumericalInduction.lean

[AFLean/AFEquality/NumericalInduction.lean](../AFLean/AFEquality/NumericalInduction.lean)

建立普通 AF 的升维归纳，并把高维有限面积公式接到论文主定理。

Builds the dimensional induction for ordinary AF and connects higher-dimensional finite area formulas to the paper's main theorem.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`thick_AF`](../AFLean/AFEquality/NumericalInduction.lean#L13) · [`centered_AF`](../AFLean/AFEquality/NumericalInduction.lean#L49) · [`ordinary_next`](../AFLean/AFEquality/NumericalInduction.lean#L93) · [`paper_of_finite_area_from_five`](../AFLean/AFEquality/NumericalInduction.lean#L110)

</details>

### OrdinaryVolume4.lean

[AFLean/AFEquality/OrdinaryVolume4.lean](../AFLean/AFEquality/OrdinaryVolume4.lean)

由平行体极限推得四维体积的支撑函数—行列式积分，进而得到对称化的混合体积公式。

Passes parallel bodies to the limit to obtain a four-dimensional support-function and determinant integral for volume and a symmetrized mixed-volume formula.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`tendsto_parallel_zero`](../AFLean/AFEquality/OrdinaryVolume4.lean#L9) · [`parallel_matrix`](../AFLean/AFEquality/OrdinaryVolume4.lean#L27) · [`realVolume_support_det`](../AFLean/AFEquality/OrdinaryVolume4.lean#L37) · [`actual_mixedQ_symmetrized`](../AFLean/AFEquality/OrdinaryVolume4.lean#L69) · [`actual_mixedQ_of_reciprocity`](../AFLean/AFEquality/OrdinaryVolume4.lean#L75)

</details>

### OuterApproximation4.lean

[AFLean/AFEquality/OuterApproximation4.lean](../AFLean/AFEquality/OuterApproximation4.lean)

构造四维凸体的外逼近，保证支撑函数光滑且切向 Hessian 正定。

Constructs outer approximations of four-dimensional bodies with smooth support functions and positive-definite tangential Hessians.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`contains_by_distance`](../AFLean/AFEquality/OuterApproximation4.lean#L12) · [`outer_approximation4`](../AFLean/AFEquality/OuterApproximation4.lean#L40)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/OuterApproximation4.lean#L8)

</details>

### ParallelBodyVolume4.lean

[AFLean/AFEquality/ParallelBodyVolume4.lean](../AFLean/AFEquality/ParallelBodyVolume4.lean)

利用平行体的支撑函数和梯度单射性，证明四维平行体的体积公式。

Uses the support function of a parallel body and injectivity of its gradient map to prove a four-dimensional parallel-body volume formula.

<details>
<summary>源码中的声明 · Declarations (10)</summary>

**定理与验证 · Theorems and checks**

[`ambientSupport_scale`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L9) · [`parallel_support`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L24) · [`parallel_smooth`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L28) · [`parallel_gradient`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L34) · [`unit_dot`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L49) · [`unit_eq`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L58) · [`parallel_gradient_injective`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L74) · [`cone_injective_of_normals`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L95) · [`parallelBody_volume`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L114)

**定义与结构 · Definitions and structures**

[`parallelBody`](../AFLean/AFEquality/ParallelBodyVolume4.lean#L22)

</details>

### Passage.lean

[AFLean/AFEquality/Passage.lean](../AFLean/AFEquality/Passage.lean)

把残差零积分提升为整个测度支撑上的逐点等式，并提供光滑链式法则的提升步骤。

Lifts a vanishing residual integral to pointwise equality on the entire measure support and supplies a smooth chain-rule lifting step.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`zeroOnSupport`](../AFLean/AFEquality/Passage.lean#L17) · [`liftSmoothChain`](../AFLean/AFEquality/Passage.lean#L32)

**定义与结构 · Definitions and structures**

[`measureSupport`](../AFLean/AFEquality/Passage.lean#L13)

</details>

### PlanarLifting.lean

[AFLean/AFEquality/PlanarLifting.lean](../AFLean/AFEquality/PlanarLifting.lean)

通过柱体及体积分解把空间面积表示降到平面。

Uses cylinders and volume decomposition to descend a spatial area representation to the plane.

<details>
<summary>源码中的声明 · Declarations (16)</summary>

**定理与验证 · Theorems and checks**

[`stack_apply`](../AFLean/AFEquality/PlanarLifting.lean#L14) · [`cylinder_mem`](../AFLean/AFEquality/PlanarLifting.lean#L25) · [`cylinder_add_flat`](../AFLean/AFEquality/PlanarLifting.lean#L35) · [`planarCylinder_volume`](../AFLean/AFEquality/PlanarLifting.lean#L53) · [`vertical_segment_mixed`](../AFLean/AFEquality/PlanarLifting.lean#L73) · [`radius_sq`](../AFLean/AFEquality/PlanarLifting.lean#L89) · [`radius_cont`](../AFLean/AFEquality/PlanarLifting.lean#L91) · [`projected_measurable`](../AFLean/AFEquality/PlanarLifting.lean#L105) · [`horizontal_factor`](../AFLean/AFEquality/PlanarLifting.lean#L116) · [`flat_support`](../AFLean/AFEquality/PlanarLifting.lean#L128) · [`planar_area_of_spatial`](../AFLean/AFEquality/PlanarLifting.lean#L155)

**定义与结构 · Definitions and structures**

[`stack`](../AFLean/AFEquality/PlanarLifting.lean#L10) · [`planarCylinder`](../AFLean/AFEquality/PlanarLifting.lean#L19) · [`horiz`](../AFLean/AFEquality/PlanarLifting.lean#L87) · [`radius`](../AFLean/AFEquality/PlanarLifting.lean#L88) · [`projected`](../AFLean/AFEquality/PlanarLifting.lean#L95)

</details>

### PlanarMixedPositive.lean

[AFLean/AFEquality/PlanarMixedPositive.lean](../AFLean/AFEquality/PlanarMixedPositive.lean)

给出平面混合面积的极化公式及非负性。

Proves the polarization formula and nonnegativity for planar mixed area.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`planar_polarization`](../AFLean/AFEquality/PlanarMixedPositive.lean#L8) · [`planar_mixed_nonnegative`](../AFLean/AFEquality/PlanarMixedPositive.lean#L17)

</details>

### PlanarSlices.lean

[AFLean/AFEquality/PlanarSlices.lean](../AFLean/AFEquality/PlanarSlices.lean)

通过平面切片的长度与面积证明二维普通 AF 及二维取等定理。

Uses lengths and areas of planar slices to prove ordinary two-dimensional AF and its equality theorem.

<details>
<summary>源码中的声明 · Declarations (17)</summary>

**定理与验证 · Theorems and checks**

[`pair_coords`](../AFLean/AFEquality/PlanarSlices.lean#L14) · [`fiber_exists`](../AFLean/AFEquality/PlanarSlices.lean#L17) · [`interval_of_compact_convex`](../AFLean/AFEquality/PlanarSlices.lean#L23) · [`span_interval`](../AFLean/AFEquality/PlanarSlices.lean#L27) · [`fiber_interval`](../AFLean/AFEquality/PlanarSlices.lean#L31) · [`slice_volume`](../AFLean/AFEquality/PlanarSlices.lean#L50) · [`normalized_volume`](../AFLean/AFEquality/PlanarSlices.lean#L60) · [`fiber_add`](../AFLean/AFEquality/PlanarSlices.lean#L72) · [`area_div_width`](../AFLean/AFEquality/PlanarSlices.lean#L89) · [`zero_area_of_span_point`](../AFLean/AFEquality/PlanarSlices.lean#L122) · [`planar_self`](../AFLean/AFEquality/PlanarSlices.lean#L131) · [`ordinary_planar_AF`](../AFLean/AFEquality/PlanarSlices.lean#L143) · [`loritz_planar_unconditional`](../AFLean/AFEquality/PlanarSlices.lean#L178)

**定义与结构 · Definitions and structures**

[`pair`](../AFLean/AFEquality/PlanarSlices.lean#L9) · [`fiber`](../AFLean/AFEquality/PlanarSlices.lean#L10) · [`spanX`](../AFLean/AFEquality/PlanarSlices.lean#L11) · [`lengthAt`](../AFLean/AFEquality/PlanarSlices.lean#L12)

</details>

### PolarizationNormalization.lean

[AFLean/AFEquality/PolarizationNormalization.lean](../AFLean/AFEquality/PolarizationNormalization.lean)

展开交错 Minkowski 和的体积差分，核对 mixedQ 的规范化公式。

Expands finite differences over alternating Minkowski sums and checks the normalization of mixedQ.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`bodyDifference_cons`](../AFLean/AFEquality/PolarizationNormalization.lean#L14) · [`mixedQ_inversion`](../AFLean/AFEquality/PolarizationNormalization.lean#L37)

**定义与结构 · Definitions and structures**

[`bodyDifference`](../AFLean/AFEquality/PolarizationNormalization.lean#L9)

</details>

### PolarizedFacetRows.lean

[AFLean/AFEquality/PolarizedFacetRows.lean](../AFLean/AFEquality/PolarizedFacetRows.lean)

对共有法向上的面面积作极化，用增量识别常数右导数。

Polarizes facet areas along shared normal directions and identifies a constant right derivative using increments.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`polarized_facet_rows`](../AFLean/AFEquality/PolarizedFacetRows.lean#L31) · [`derivative_from_increments`](../AFLean/AFEquality/PolarizedFacetRows.lean#L49) · [`constant_right_increment`](../AFLean/AFEquality/PolarizedFacetRows.lean#L63)

**定义与结构 · Definitions and structures**

[`facetChartHom`](../AFLean/AFEquality/PolarizedFacetRows.lean#L11)

</details>

### PolarizedRay.lean

[AFLean/AFEquality/PolarizedRay.lean](../AFLean/AFEquality/PolarizedRay.lean)

沿 Minkowski 加法射线建立混合增量公式，利用多个多面体共享的面方向。

Proves a mixed increment formula along a Minkowski addition ray using facet directions shared by multiple polytopes.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`body_dilation_continuous`](../AFLean/AFEquality/PolarizedRay.lean#L8) · [`positive_scalars_add_body`](../AFLean/AFEquality/PolarizedRay.lean#L23) · [`mixed_increment_on_shared_rows`](../AFLean/AFEquality/PolarizedRay.lean#L32)

</details>

### PolygonSupportLocality.lean

[AFLean/AFEquality/PolygonSupportLocality.lean](../AFLean/AFEquality/PolygonSupportLocality.lean)

从局部支撑函数和二维支撑点的形态推出多边形混合面积测度的法向支撑。

Uses local support functions and the shape of planar support faces to locate the support of a polygon's mixed area measure.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`form_zero_of_disjoint`](../AFLean/AFEquality/PolygonSupportLocality.lean#L10) · [`outside_area_of_locally_point`](../AFLean/AFEquality/PolygonSupportLocality.lean#L27) · [`line_interior_of_distinct`](../AFLean/AFEquality/PolygonSupportLocality.lean#L63) · [`polygonNormals_of_area`](../AFLean/AFEquality/PolygonSupportLocality.lean#L85)

</details>

### PolytopeEquality.lean

[AFLean/AFEquality/PolytopeEquality.lean](../AFLean/AFEquality/PolytopeEquality.lean)

覆盖多面体面法向并建立共同法扇面求和，再由经典公式推出取等归约。

Covers the facet normals, obtains a common-fan facet sum, and derives an equality reduction from classical formulas.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`dot_flip`](../AFLean/AFEquality/PolytopeEquality.lean#L9) · [`full_facet_unique_normal`](../AFLean/AFEquality/PolytopeEquality.lean#L11) · [`covers_facet_normals`](../AFLean/AFEquality/PolytopeEquality.lean#L40) · [`fan_face_sum_of_polytopes`](../AFLean/AFEquality/PolytopeEquality.lean#L80) · [`loritz_of_classical_formulas`](../AFLean/AFEquality/PolytopeEquality.lean#L90)

**定义与结构 · Definitions and structures**

[`PolytopeFaceSum`](../AFLean/AFEquality/PolytopeEquality.lean#L70)

</details>

### PolytopeFaceFormula.lean

[AFLean/AFEquality/PolytopeFaceFormula.lean](../AFLean/AFEquality/PolytopeFaceFormula.lean)

将多面体面公式扩展到支撑函数差，并用于面替换步骤。

Extends the polytope facet formula to differences of support functions and applies it to facet replacement.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`forms_equal_on_generators`](../AFLean/AFEquality/PolytopeFaceFormula.lean#L9) · [`virtual_formulas_from_polytope_formula`](../AFLean/AFEquality/PolytopeFaceFormula.lean#L21) · [`classical_face_formula_step`](../AFLean/AFEquality/PolytopeFaceFormula.lean#L85)

</details>

### PolytopeFaceSum4.lean

[AFLean/AFEquality/PolytopeFaceSum4.lean](../AFLean/AFEquality/PolytopeFaceSum4.lean)

把四维多面体的有限支撑积分改写为面求和，并处理低维退化造成的零质量。

Converts a finite-support integral for four-dimensional polytopes to a facet sum and accounts for zero mass in degenerate cases.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`atom_nonzero_of_support`](../AFLean/AFEquality/PolytopeFaceSum4.lean#L9) · [`realVolume_zero_of_null_sum`](../AFLean/AFEquality/PolytopeFaceSum4.lean#L46) · [`interior_of_nonzero_mixed3`](../AFLean/AFEquality/PolytopeFaceSum4.lean#L57) · [`integral_eq_sum_on_finite_support`](../AFLean/AFEquality/PolytopeFaceSum4.lean#L82) · [`polytopeFaceSum_four_unconditional`](../AFLean/AFEquality/PolytopeFaceSum4.lean#L106)

</details>

### PolytopeFirstVariation.lean

[AFLean/AFEquality/PolytopeFirstVariation.lean](../AFLean/AFEquality/PolytopeFirstVariation.lean)

以局部面层的上下界夹逼体积差商，证明多面体的面第一变分公式。

Squeezes a volume difference quotient between local facet-shell bounds to prove the polytope first-variation formula.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`squeeze_patches`](../AFLean/AFEquality/PolytopeFirstVariation.lean#L9) · [`polytope_first_variation_at_facets`](../AFLean/AFEquality/PolytopeFirstVariation.lean#L29)

</details>

### PolytopePyramidSum.lean

[AFLean/AFEquality/PolytopePyramidSum.lean](../AFLean/AFEquality/PolytopePyramidSum.lean)

把含原点的多面体按面分成锥体，推出体积与面面积的求和公式。

Decomposes a polytope containing the origin into facet pyramids and sums their volumes in terms of facet areas.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`polytope_pyramid_sum`](../AFLean/AFEquality/PolytopePyramidSum.lean#L11) · [`finite_hull_diagonal_facets`](../AFLean/AFEquality/PolytopePyramidSum.lean#L119)

</details>

### PolytopeReplacement.lean

[AFLean/AFEquality/PolytopeReplacement.lean](../AFLean/AFEquality/PolytopeReplacement.lean)

证明面法向上的平移插值唯一性及多面体替换的正反向估计。

Proves uniqueness of the interpolated translation on facet normals and the forward and reverse estimates for polytope replacement.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`facet_interpolation_unique`](../AFLean/AFEquality/PolytopeReplacement.lean#L12) · [`polytope_forward_reverse`](../AFLean/AFEquality/PolytopeReplacement.lean#L31)

</details>

### PositiveMixedVolumes.lean

[AFLean/AFEquality/PositiveMixedVolumes.lean](../AFLean/AFEquality/PositiveMixedVolumes.lean)

先建立正混合体积的起点和替换规则，再推出满维参数组的混合体积严格为正。

Establishes seed positivity and a replacement rule, then proves strict positivity of mixed volumes of full-dimensional arguments.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`positive_mixed_seed`](../AFLean/AFEquality/PositiveMixedVolumes.lean#L11) · [`positive_replace`](../AFLean/AFEquality/PositiveMixedVolumes.lean#L43) · [`positive_full_mixed`](../AFLean/AFEquality/PositiveMixedVolumes.lean#L56)

</details>

### ProportionalAreas.lean

[AFLean/AFEquality/ProportionalAreas.lean](../AFLean/AFEquality/ProportionalAreas.lean)

证明给定非负测度比例下的共同平移推论，包含原混合体积为零的情形。

Proves a common translation for a prescribed nonnegative ratio of area measures, including when the original mixed volume is zero.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`proportional_areas_common_translation`](../AFLean/AFEquality/ProportionalAreas.lean#L12)

</details>


<a name="proof-modules-q-z"></a>

## 证明模块 Q-Z · Proof modules Q-Z

### RadialComparison4.lean

[AFLean/AFEquality/RadialComparison4.lean](../AFLean/AFEquality/RadialComparison4.lean)

用极体和 Minkowski 泛函刻画各方向的径向界，得到四维相对径向体积积分公式。

Uses polar bodies and the Minkowski gauge to describe radial bounds and derive a relative radial volume integral in dimension four.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`positive_polar`](../AFLean/AFEquality/RadialComparison4.lean#L11) · [`dir_nonzero`](../AFLean/AFEquality/RadialComparison4.lean#L20) · [`gauge_positive`](../AFLean/AFEquality/RadialComparison4.lean#L25) · [`contact_gauge`](../AFLean/AFEquality/RadialComparison4.lean#L29) · [`cone_punctured`](../AFLean/AFEquality/RadialComparison4.lean#L37) · [`interior_realVolume`](../AFLean/AFEquality/RadialComparison4.lean#L78) · [`relative_radial_volume4`](../AFLean/AFEquality/RadialComparison4.lean#L89)

**定义与结构 · Definitions and structures**

[`E`](../AFLean/AFEquality/RadialComparison4.lean#L8) · [`coords`](../AFLean/AFEquality/RadialComparison4.lean#L9)

</details>

### RadialCutoff4.lean

[AFLean/AFEquality/RadialCutoff4.lean](../AFLean/AFEquality/RadialCutoff4.lean)

对径向截断函数作四维极坐标积分，建立锥体积换元需要的积分引理。

Integrates radial cutoff functions in four-dimensional polar coordinates for the cone-volume change of variables.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`radial_slice`](../AFLean/AFEquality/RadialCutoff4.lean#L12) · [`integrate_radial_cutoff4`](../AFLean/AFEquality/RadialCutoff4.lean#L21)

**定义与结构 · Definitions and structures**

[`E`](../AFLean/AFEquality/RadialCutoff4.lean#L8) · [`coords`](../AFLean/AFEquality/RadialCutoff4.lean#L9) · [`J`](../AFLean/AFEquality/RadialCutoff4.lean#L10)

</details>

### Rectangles.lean

[AFLean/AFEquality/Rectangles.lean](../AFLean/AFEquality/Rectangles.lean)

计算二维矩形的 Minkowski 和、面积、混合体积、AF 差值及取等条件。

Computes Minkowski sums, areas, mixed areas, AF deficits, and equality for planar rectangles.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`rect_add`](../AFLean/AFEquality/Rectangles.lean#L13) · [`rect_volume`](../AFLean/AFEquality/Rectangles.lean#L36) · [`rect_mixed`](../AFLean/AFEquality/Rectangles.lean#L42) · [`rect_deficit`](../AFLean/AFEquality/Rectangles.lean#L53) · [`rect_equality_iff`](../AFLean/AFEquality/Rectangles.lean#L63)

**定义与结构 · Definitions and structures**

[`rect`](../AFLean/AFEquality/Rectangles.lean#L10)

</details>

### Reduction.lean

[AFLean/AFEquality/Reduction.lean](../AFLean/AFEquality/Reduction.lean)

定义测试测度、替换数据和逼近数据，由这些几何输入推出定量拟合与条件取等定理。

Defines test measures, replacement data, and approximations and derives a quantitative fit and a conditional equality theorem from these geometric inputs.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`integrableSupport`](../AFLean/AFEquality/Reduction.lean#L21) · [`integrableLinear`](../AFLean/AFEquality/Reduction.lean#L26) · [`centroid`](../AFLean/AFEquality/Reduction.lean#L31) · [`pairFromFit`](../AFLean/AFEquality/Reduction.lean#L36) · [`diagonalNonneg`](../AFLean/AFEquality/Reduction.lean#L54) · [`estimateFromApproximation`](../AFLean/AFEquality/Reduction.lean#L105) · [`fitFromApproximation`](../AFLean/AFEquality/Reduction.lean#L135) · [`conditionalEquality`](../AFLean/AFEquality/Reduction.lean#L146) · [`paper_of_realization`](../AFLean/AFEquality/Reduction.lean#L185)

**定义与结构 · Definitions and structures**

[`TestMeasure`](../AFLean/AFEquality/Reduction.lean#L11) · [`StepData`](../AFLean/AFEquality/Reduction.lean#L65) · [`Approximation`](../AFLean/AFEquality/Reduction.lean#L85) · [`GeometricInputs`](../AFLean/AFEquality/Reduction.lean#L177)

</details>

### ReferenceCentering.lean

[AFLean/AFEquality/ReferenceCentering.lean](../AFLean/AFEquality/ReferenceCentering.lean)

证明参照体平移保持混合体积与面积测度，并将小单纯形条件归约到公共中心。

Proves that translating references preserves mixed volume and area measures and reduces the small-simplex condition to a common center.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_translate_tuple`](../AFLean/AFEquality/ReferenceCentering.lean#L10) · [`area_translate_tuple`](../AFLean/AFEquality/ReferenceCentering.lean#L29) · [`translated_center`](../AFLean/AFEquality/ReferenceCentering.lean#L36) · [`positive_equality_of_small_simplices`](../AFLean/AFEquality/ReferenceCentering.lean#L48)

</details>

### ReferenceReordering.lean

[AFLean/AFEquality/ReferenceReordering.lean](../AFLean/AFEquality/ReferenceReordering.lean)

证明参照体重排的不变性，以及重排对混合型、矩和相邻面行的作用。

Proves invariance under reordering reference bodies and tracks the mixed forms, moments, and neighboring facet rows.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_reindex`](../AFLean/AFEquality/ReferenceReordering.lean#L11) · [`moment_of_equal_mixed_forms`](../AFLean/AFEquality/ReferenceReordering.lean#L21) · [`form_of_equal_mixed_forms`](../AFLean/AFEquality/ReferenceReordering.lean#L29) · [`adjacent_reference_rows`](../AFLean/AFEquality/ReferenceReordering.lean#L44)

**定义与结构 · Definitions and structures**

[`replacedRefs`](../AFLean/AFEquality/ReferenceReordering.lean#L39)

</details>

### ReferenceSlots.lean

[AFLean/AFEquality/ReferenceSlots.lean](../AFLean/AFEquality/ReferenceSlots.lean)

证明测试体可与参照槽交换，并得到参照体逐槽单调性。

Permutes test and reference slots in mixed volume and proves monotonicity one reference at a time.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_swap_slot`](../AFLean/AFEquality/ReferenceSlots.lean#L11) · [`referencewise_mono`](../AFLean/AFEquality/ReferenceSlots.lean#L40)

</details>

### ReferenceSymmetry.lean

[AFLean/AFEquality/ReferenceSymmetry.lean](../AFLean/AFEquality/ReferenceSymmetry.lean)

由有限差分的对称性推出首个参照槽的交换公式。

Derives interchange of the first reference slot from symmetry of the finite differences.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`swap_cube`](../AFLean/AFEquality/ReferenceSymmetry.lean#L8) · [`mixedQ_swap_first_reference`](../AFLean/AFEquality/ReferenceSymmetry.lean#L17)

</details>

### RefiningCharts4.lean

[AFLean/AFEquality/RefiningCharts4.lean](../AFLean/AFEquality/RefiningCharts4.lean)

构造四维面的投影和等距提升，并为多个面数据取得同时细化的坐标。

Constructs facet projections and isometric lifts in dimension four and finds simultaneous refinements for several sets of facet data.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`projection_apply`](../AFLean/AFEquality/RefiningCharts4.lean#L17) · [`lift_apply`](../AFLean/AFEquality/RefiningCharts4.lean#L21) · [`facetProjection_lift4`](../AFLean/AFEquality/RefiningCharts4.lean#L25) · [`facetLift_tangent4`](../AFLean/AFEquality/RefiningCharts4.lean#L31) · [`facetLift_projection4`](../AFLean/AFEquality/RefiningCharts4.lean#L35) · [`facetLift_isometric4`](../AFLean/AFEquality/RefiningCharts4.lean#L41) · [`simultaneous_refining_charts4`](../AFLean/AFEquality/RefiningCharts4.lean#L53)

**定义与结构 · Definitions and structures**

[`facetProjection4`](../AFLean/AFEquality/RefiningCharts4.lean#L11) · [`facetLift4`](../AFLean/AFEquality/RefiningCharts4.lean#L14)

</details>

### RegularRidges.lean

[AFLean/AFEquality/RegularRidges.lean](../AFLean/AFEquality/RegularRidges.lean)

在简单法扇模型中刻画棱上两个紧约束，并证明模型棱的相对内点性质。

Characterizes the two tight constraints on a ridge in a simple fan and establishes a relative interior point for the model ridge.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`two_tight`](../AFLean/AFEquality/RegularRidges.lean#L10) · [`model_ridge_interior`](../AFLean/AFEquality/RegularRidges.lean#L53)

</details>

### RepeatedEndpoint4.lean

[AFLean/AFEquality/RepeatedEndpoint4.lean](../AFLean/AFEquality/RepeatedEndpoint4.lean)

在给定重复参照体的谱隙等条件时，证明重复端点的矩估计。

Proves the repeated-reference endpoint moment estimate given the spectral gap and related hypotheses.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`repeated_endpoint_moment`](../AFLean/AFEquality/RepeatedEndpoint4.lean#L11)

</details>

### ResolventReplacement.lean

[AFLean/AFEquality/ResolventReplacement.lean](../AFLean/AFEquality/ResolventReplacement.lean)

用预解方程的解和配对估计建立一次参照体替换结论。

Uses a solution of the resolvent equation and pairing bounds to establish a one-step reference replacement.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`resolventReplacement`](../AFLean/AFEquality/ResolventReplacement.lean#L12)

</details>

### ResolventStep.lean

[AFLean/AFEquality/ResolventStep.lean](../AFLean/AFEquality/ResolventStep.lean)

推导预解方程的联合恒等式与精确能量分解。

Derives the joint resolvent identity and an exact decomposition of its energy.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`resolvent_joint_equation`](../AFLean/AFEquality/ResolventStep.lean#L11) · [`resolvent_joint_decomposition`](../AFLean/AFEquality/ResolventStep.lean#L70) · [`resolvent_decomposition`](../AFLean/AFEquality/ResolventStep.lean#L85)

</details>

### RidgeDirections.lean

[AFLean/AFEquality/RidgeDirections.lean](../AFLean/AFEquality/RidgeDirections.lean)

分解棱的切方向和法向，描述相邻面的共同接触和低维支撑高度。

Decomposes tangent and normal directions at a ridge and describes common contact and lower-dimensional support heights of adjacent facets.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`flip`](../AFLean/AFEquality/RidgeDirections.lean#L8) · [`incident_direction`](../AFLean/AFEquality/RidgeDirections.lean#L13) · [`tangent_dot`](../AFLean/AFEquality/RidgeDirections.lean#L46) · [`tangent_decomposition`](../AFLean/AFEquality/RidgeDirections.lean#L53) · [`joint_contact`](../AFLean/AFEquality/RidgeDirections.lean#L67) · [`ridge_height`](../AFLean/AFEquality/RidgeDirections.lean#L90)

</details>

### RidgeMass.lean

[AFLean/AFEquality/RidgeMass.lean](../AFLean/AFEquality/RidgeMass.lean)

给出有限凸包的暴露面坐标，证明正的面质量、棱原子及其支撑关系。

Builds exposed-face charts for finite convex hulls and proves positive facet masses, positive ridge atoms, and the corresponding support relation.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`FiniteHull.exposed`](../AFLean/AFEquality/RidgeMass.lean#L9) · [`FiniteHull.chart`](../AFLean/AFEquality/RidgeMass.lean#L37) · [`full_volume`](../AFLean/AFEquality/RidgeMass.lean#L46) · [`positive_facet_mass`](../AFLean/AFEquality/RidgeMass.lean#L51) · [`positive_ridge_atom`](../AFLean/AFEquality/RidgeMass.lean#L72) · [`support_of_positive_atom`](../AFLean/AFEquality/RidgeMass.lean#L99)

**定义与结构 · Definitions and structures**

[`ridgeFace`](../AFLean/AFEquality/RidgeMass.lean#L67)

</details>

### RidgeSupport.lean

[AFLean/AFEquality/RidgeSupport.lean](../AFLean/AFEquality/RidgeSupport.lean)

用棱支撑条件推出严格增量，并把局部支撑信息接到普通 AF。

Derives strict increase from ridge-support hypotheses and connects local support information to ordinary AF.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`support_forces_increase`](../AFLean/AFEquality/RidgeSupport.lean#L12) · [`ordinary_of_ridge_support`](../AFLean/AFEquality/RidgeSupport.lean#L70)

**定义与结构 · Definitions and structures**

[`facetMeasure`](../AFLean/AFEquality/RidgeSupport.lean#L9)

</details>

### RoundedEnergy4.lean

[AFLean/AFEquality/RoundedEnergy4.lean](../AFLean/AFEquality/RoundedEnergy4.lean)

计算光滑绝对值近似的切 Hessian，证明四维算子下的能量不等式与测试极限。

Computes the tangential Hessian for a smooth approximation of absolute value, giving a four-dimensional energy comparison and a limit for tests.

<details>
<summary>源码中的声明 · Declarations (15)</summary>

**定理与验证 · Theorems and checks**

[`ball_value`](../AFLean/AFEquality/RoundedEnergy4.lean#L14) · [`ball_tangent`](../AFLean/AFEquality/RoundedEnergy4.lean#L17) · [`round_sq`](../AFLean/AFEquality/RoundedEnergy4.lean#L25) · [`roundedAbs4_smooth`](../AFLean/AFEquality/RoundedEnergy4.lean#L33) · [`square_first`](../AFLean/AFEquality/RoundedEnergy4.lean#L42) · [`square_hessian`](../AFLean/AFEquality/RoundedEnergy4.lean#L48) · [`round_gradient`](../AFLean/AFEquality/RoundedEnergy4.lean#L74) · [`roundedAbs4_bounds`](../AFLean/AFEquality/RoundedEnergy4.lean#L93) · [`roundedAbs4_hessian`](../AFLean/AFEquality/RoundedEnergy4.lean#L107) · [`rank_one_psd`](../AFLean/AFEquality/RoundedEnergy4.lean#L147) · [`roundedAbs4_density`](../AFLean/AFEquality/RoundedEnergy4.lean#L156) · [`SmoothPair4.rounded_abs_energy`](../AFLean/AFEquality/RoundedEnergy4.lean#L175) · [`roundedAbs4_test_limit`](../AFLean/AFEquality/RoundedEnergy4.lean#L195)

**定义与结构 · Definitions and structures**

[`beta`](../AFLean/AFEquality/RoundedEnergy4.lean#L8) · [`roundedAbs4`](../AFLean/AFEquality/RoundedEnergy4.lean#L11)

</details>

### SegmentBound.lean

[AFLean/AFEquality/SegmentBound.lean](../AFLean/AFEquality/SegmentBound.lean)

构造线段凸体，计算其支撑函数并由线段的混合体积下界控制平移。

Constructs line segments, computes their support functions, and controls translation from a lower mixed-volume bound for segments.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`dot_swap`](../AFLean/AFEquality/SegmentBound.lean#L14) · [`segment_support`](../AFLean/AFEquality/SegmentBound.lean#L17) · [`integral_abs_dot`](../AFLean/AFEquality/SegmentBound.lean#L46) · [`WeakData.coercive_of_segment_lower`](../AFLean/AFEquality/SegmentBound.lean#L53)

**定义与结构 · Definitions and structures**

[`symmetricSegment`](../AFLean/AFEquality/SegmentBound.lean#L9)

</details>

### SharedFacetRows.lean

[AFLean/AFEquality/SharedFacetRows.lean](../AFLean/AFEquality/SharedFacetRows.lean)

证明 Minkowski 可加数共享面约束，刻画和体的严格面行。

Shows that Minkowski summands share facet constraints and describes the strict facet rows of their sum.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`dot_normal_upper`](../AFLean/AFEquality/SharedFacetRows.lean#L8) · [`member_of_normal_bounds`](../AFLean/AFEquality/SharedFacetRows.lean#L13) · [`summand_halfspaces`](../AFLean/AFEquality/SharedFacetRows.lean#L29) · [`sum_strict_facet_rows`](../AFLean/AFEquality/SharedFacetRows.lean#L59)

</details>

### SignedBochner4.lean

[AFLean/AFEquality/SignedBochner4.lean](../AFLean/AFEquality/SignedBochner4.lean)

建立光滑型的带符号 Bochner 比较，涵盖嵌套、重复参照和支撑函数差。

Proves signed Bochner comparisons for nested and repeated references and for differences of support functions.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`integ`](../AFLean/AFEquality/SignedBochner4.lean#L23) · [`sub₁`](../AFLean/AFEquality/SignedBochner4.lean#L30) · [`sub₂`](../AFLean/AFEquality/SignedBochner4.lean#L36) · [`swapLast`](../AFLean/AFEquality/SignedBochner4.lean#L51) · [`sub₃`](../AFLean/AFEquality/SignedBochner4.lean#L60) · [`cycle`](../AFLean/AFEquality/SignedBochner4.lean#L65) · [`virtual_cycle`](../AFLean/AFEquality/SignedBochner4.lean#L71) · [`nested_signed_bochner`](../AFLean/AFEquality/SignedBochner4.lean#L97) · [`repeated_signed_bochner`](../AFLean/AFEquality/SignedBochner4.lean#L140) · [`virtual_signed_bochner`](../AFLean/AFEquality/SignedBochner4.lean#L166)

**定义与结构 · Definitions and structures**

[`replaceFirst`](../AFLean/AFEquality/SignedBochner4.lean#L9) · [`tri`](../AFLean/AFEquality/SignedBochner4.lean#L20) · [`withFirst`](../AFLean/AFEquality/SignedBochner4.lean#L83)

</details>

### SimpleRefinement.lean

[AFLean/AFEquality/SimpleRefinement.lean](../AFLean/AFEquality/SimpleRefinement.lean)

从有限半空间描述构造简单法扇细化，供不同凸体的共同逼近使用。

Constructs a simple normal fan refinement from finite halfspace data for simultaneous approximation of different bodies.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`closed_region`](../AFLean/AFEquality/SimpleRefinement.lean#L8) · [`simple_refinement_of_halfspaces`](../AFLean/AFEquality/SimpleRefinement.lean#L18)

</details>

### SimplexMoment.lean

[AFLean/AFEquality/SimplexMoment.lean](../AFLean/AFEquality/SimplexMoment.lean)

在单纯形面法向上用线性插值拟合，证明迭代终点的矩与能量估计。

Interpolates on simplex facet normals and proves the terminal moment and energy estimates.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`basis_plus_one_fit`](../AFLean/AFEquality/SimplexMoment.lean#L12) · [`simplex_terminal_moment`](../AFLean/AFEquality/SimplexMoment.lean#L59) · [`simplex_terminal_energy`](../AFLean/AFEquality/SimplexMoment.lean#L82)

</details>

### SimplexReplacement.lean

[AFLean/AFEquality/SimplexReplacement.lean](../AFLean/AFEquality/SimplexReplacement.lean)

在有限面行模型中解预解方程，建立单纯形替换及面行比较。

Solves a finite facet-row resolvent and derives simplex replacement and comparison estimates for facet rows.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`finite_resolvent_equation`](../AFLean/AFEquality/SimplexReplacement.lean#L11) · [`finite_replacement_resolvent`](../AFLean/AFEquality/SimplexReplacement.lean#L50) · [`simplex_facet_fit`](../AFLean/AFEquality/SimplexReplacement.lean#L66) · [`facet_rows_descend`](../AFLean/AFEquality/SimplexReplacement.lean#L77) · [`facet_signed_comparison`](../AFLean/AFEquality/SimplexReplacement.lean#L95)

</details>

### SimplexSegmentBound.lean

[AFLean/AFEquality/SimplexSegmentBound.lean](../AFLean/AFEquality/SimplexSegmentBound.lean)

由固定单纯形的方向基给出线段测试下界，并控制所有测试体支撑上的平移。

Uses a direction basis from a fixed simplex to bound tests by line segments and control translation on all test measure supports.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`basis_absolute_lower`](../AFLean/AFEquality/SimplexSegmentBound.lean#L11) · [`common_simplex_segment_lower`](../AFLean/AFEquality/SimplexSegmentBound.lean#L61) · [`fixed_simplex_all_supports`](../AFLean/AFEquality/SimplexSegmentBound.lean#L81)

</details>

### SmoothAbsolute.lean

[AFLean/AFEquality/SmoothAbsolute.lean](../AFLean/AFEquality/SmoothAbsolute.lean)

在光滑矩界条件下推出绝对值矩估计与反向替换估计。

Derives an absolute-moment estimate and a reverse replacement bound under smooth moment hypotheses.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`smooth_abs_moment_bound`](../AFLean/AFEquality/SmoothAbsolute.lean#L11) · [`reverse_from_smooth_moments`](../AFLean/AFEquality/SmoothAbsolute.lean#L26)

</details>

### SmoothCriterion4.lean

[AFLean/AFEquality/SmoothCriterion4.lean](../AFLean/AFEquality/SmoothCriterion4.lean)

从比例测度得到根空间缺陷为零，再在给定局部统一光滑误差界下得到共同拟合。

Deduces a zero radical defect from proportional measures and obtains a common fit under a locally uniform smooth error bound.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`radicalDefect4_continuous`](../AFLean/AFEquality/SmoothCriterion4.lean#L20) · [`radical_of_proportional_measures4`](../AFLean/AFEquality/SmoothCriterion4.lean#L37) · [`radicalDefect4_eq_zero`](../AFLean/AFEquality/SmoothCriterion4.lean#L47) · [`regular_sequence`](../AFLean/AFEquality/SmoothCriterion4.lean#L59) · [`fit_of_local_smooth_modulus4`](../AFLean/AFEquality/SmoothCriterion4.lean#L67)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/SmoothCriterion4.lean#L9) · [`BodyTuple4`](../AFLean/AFEquality/SmoothCriterion4.lean#L10) · [`radicalDefect4`](../AFLean/AFEquality/SmoothCriterion4.lean#L14) · [`regularBody4`](../AFLean/AFEquality/SmoothCriterion4.lean#L56)

</details>

### SmoothDensity4.lean

[AFLean/AFEquality/SmoothDensity4.lean](../AFLean/AFEquality/SmoothDensity4.lean)

构造全阶光滑的 Hausdorff 逼近，并将实际混合面积测度识别为光滑曲率测度。

Constructs smooth Hausdorff approximations of all orders and identifies the actual mixed area measure with the smooth curvature measure.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`mem_parallel4`](../AFLean/AFEquality/SmoothDensity4.lean#L10) · [`finite_smooth_cover4`](../AFLean/AFEquality/SmoothDensity4.lean#L16) · [`exists_all_orders_hausdorff4`](../AFLean/AFEquality/SmoothDensity4.lean#L56) · [`exists_smooth_hausdorff4`](../AFLean/AFEquality/SmoothDensity4.lean#L86) · [`SmoothPair4.actual_curvatureMeasure`](../AFLean/AFEquality/SmoothDensity4.lean#L93)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/SmoothDensity4.lean#L8)

</details>

### SmoothHull4.lean

[AFLean/AFEquality/SmoothHull4.lean](../AFLean/AFEquality/SmoothHull4.lean)

构造带约束的光滑近似凸包，验证支撑函数的全阶可微性及集合包含关系。

Constructs a constrained smooth approximation of a convex hull and proves smoothness of every order and set containment.

<details>
<summary>源码中的声明 · Declarations (20)</summary>

**定理与验证 · Theorems and checks**

[`compactCloud`](../AFLean/AFEquality/SmoothHull4.lean#L17) · [`cloud_left`](../AFLean/AFEquality/SmoothHull4.lean#L22) · [`cloud_right`](../AFLean/AFEquality/SmoothHull4.lean#L27) · [`roundedHull4_contains`](../AFLean/AFEquality/SmoothHull4.lean#L40) · [`cap_sq`](../AFLean/AFEquality/SmoothHull4.lean#L45) · [`scalar_max`](../AFLean/AFEquality/SmoothHull4.lean#L48) · [`plane_generator`](../AFLean/AFEquality/SmoothHull4.lean#L78) · [`functional_comm`](../AFLean/AFEquality/SmoothHull4.lean#L84) · [`roundedHull4_support`](../AFLean/AFEquality/SmoothHull4.lean#L88) · [`ball_all_orders4`](../AFLean/AFEquality/SmoothHull4.lean#L129) · [`roundedHull4_contDiff`](../AFLean/AFEquality/SmoothHull4.lean#L140) · [`roundedHull4_smooth`](../AFLean/AFEquality/SmoothHull4.lean#L152) · [`roundedHull4_subset`](../AFLean/AFEquality/SmoothHull4.lean#L157)

**定义与结构 · Definitions and structures**

[`interval`](../AFLean/AFEquality/SmoothHull4.lean#L8) · [`ball4`](../AFLean/AFEquality/SmoothHull4.lean#L9) · [`capRadius`](../AFLean/AFEquality/SmoothHull4.lean#L10) · [`generator`](../AFLean/AFEquality/SmoothHull4.lean#L11) · [`cloud`](../AFLean/AFEquality/SmoothHull4.lean#L14) · [`roundedHull4`](../AFLean/AFEquality/SmoothHull4.lean#L33) · [`smoothSupport4`](../AFLean/AFEquality/SmoothHull4.lean#L126)

</details>

### SmoothStep.lean

[AFLean/AFEquality/SmoothStep.lean](../AFLean/AFEquality/SmoothStep.lean)

在抽象光滑型数据下证明能量非负、绝对值配对界及一次参照体替换。

Proves energy nonnegativity, an absolute-value pairing bound, and a one-step replacement under abstract smooth-form hypotheses.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`energySq_nonneg`](../AFLean/AFEquality/SmoothStep.lean#L8) · [`abs_pair_bound`](../AFLean/AFEquality/SmoothStep.lean#L24) · [`oneReplacement`](../AFLean/AFEquality/SmoothStep.lean#L36)

</details>

### SmoothSupport4.lean

[AFLean/AFEquality/SmoothSupport4.lean](../AFLean/AFEquality/SmoothSupport4.lean)

从光滑支撑函数得到切向 Hessian 半正定性，并刻画有限曲率测度的表示条件。

Derives positive semidefiniteness of the tangential Hessian of a smooth support function and characterizes the representation by a finite curvature measure.

<details>
<summary>源码中的声明 · Declarations (12)</summary>

**定理与验证 · Theorems and checks**

[`pointFunctional_apply`](../AFLean/AFEquality/SmoothSupport4.lean#L14) · [`ambient_support_attained`](../AFLean/AFEquality/SmoothSupport4.lean#L19) · [`ambient_support_ge`](../AFLean/AFEquality/SmoothSupport4.lean#L26) · [`support_derivative_at_contact`](../AFLean/AFEquality/SmoothSupport4.lean#L33) · [`support_euler`](../AFLean/AFEquality/SmoothSupport4.lean#L46) · [`support_hessian_radial`](../AFLean/AFEquality/SmoothSupport4.lean#L52) · [`directional_mono`](../AFLean/AFEquality/SmoothSupport4.lean#L69) · [`support_hessian_nonneg`](../AFLean/AFEquality/SmoothSupport4.lean#L84) · [`tangentHessian_support_posSemidef`](../AFLean/AFEquality/SmoothSupport4.lean#L110) · [`finite_curvatureMeasure`](../AFLean/AFEquality/SmoothSupport4.lean#L125) · [`curvature_representation_iff`](../AFLean/AFEquality/SmoothSupport4.lean#L135)

**定义与结构 · Definitions and structures**

[`pointFunctional`](../AFLean/AFEquality/SmoothSupport4.lean#L11)

</details>

### SmoothVolumeForm4.lean

[AFLean/AFEquality/SmoothVolumeForm4.lean](../AFLean/AFEquality/SmoothVolumeForm4.lean)

定义非负曲率测度候选，将其表示性质与实际混合体积配对相联系。

Defines a nonnegative candidate curvature measure and relates its representation property to the actual mixed-volume pairing.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`candidate_nonneg`](../AFLean/AFEquality/SmoothVolumeForm4.lean#L18) · [`curvatureMeasure_represents_iff`](../AFLean/AFEquality/SmoothVolumeForm4.lean#L23) · [`pairing_eq_mixedQ`](../AFLean/AFEquality/SmoothVolumeForm4.lean#L52)

**定义与结构 · Definitions and structures**

[`references`](../AFLean/AFEquality/SmoothVolumeForm4.lean#L10) · [`curvatureMeasure`](../AFLean/AFEquality/SmoothVolumeForm4.lean#L15)

</details>

### SpatialAreaFromFour.lean

[AFLean/AFEquality/SpatialAreaFromFour.lean](../AFLean/AFEquality/SpatialAreaFromFour.lean)

借助四维柱体或低维切片得到三维及二维面积表示，并完成相应维数的归约。

Uses four-dimensional lifts and lower-dimensional slices to construct three- and two-dimensional area representations and derives dimensional reductions.

<details>
<summary>源码中的声明 · Declarations (20)</summary>

**定理与验证 · Theorems and checks**

[`lower_back`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L13) · [`mixed_lift`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L19) · [`weight_sq`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L34) · [`horizontal_cont`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L36) · [`weight_cont`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L37) · [`projection_measurable`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L47) · [`split_horizontal`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L57) · [`flat_dot`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L69) · [`lift_support`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L79) · [`spatial_area_unconditional`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L98) · [`planar_area_unconditional`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L131) · [`spatial_AF_of_four`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L134) · [`loritz_four_of_finite_AF`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L145)

**定义与结构 · Definitions and structures**

[`axis4`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L8) · [`frame`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L9) · [`lifted`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L10) · [`vertical`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L11) · [`horizontal`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L32) · [`weight`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L33) · [`sphereProjection`](../AFLean/AFEquality/SpatialAreaFromFour.lean#L39)

</details>

### SpatialCubic.lean

[AFLean/AFEquality/SpatialCubic.lean](../AFLean/AFEquality/SpatialCubic.lean)

计算三维凸体体积的三次极化，建立重复参数、对角项与沿线公式。

Computes the cubic polarization of three-dimensional volume and its formulas for repeated arguments, diagonal terms, and lines of bodies.

<details>
<summary>源码中的声明 · Declarations (19)</summary>

**定理与验证 · Theorems and checks**

[`swap_body`](../AFLean/AFEquality/SpatialCubic.lean#L13) · [`repr_body`](../AFLean/AFEquality/SpatialCubic.lean#L21) · [`coeff_eval`](../AFLean/AFEquality/SpatialCubic.lean#L25) · [`ext_form`](../AFLean/AFEquality/SpatialCubic.lean#L31) · [`trilinear_body`](../AFLean/AFEquality/SpatialCubic.lean#L45) · [`swap_left`](../AFLean/AFEquality/SpatialCubic.lean#L50) · [`swap_right`](../AFLean/AFEquality/SpatialCubic.lean#L59) · [`scale_volume`](../AFLean/AFEquality/SpatialCubic.lean#L63) · [`doubles`](../AFLean/AFEquality/SpatialCubic.lean#L69) · [`triples`](../AFLean/AFEquality/SpatialCubic.lean#L74) · [`diagonal`](../AFLean/AFEquality/SpatialCubic.lean#L81) · [`diagonal_line`](../AFLean/AFEquality/SpatialCubic.lean#L93)

**定义与结构 · Definitions and structures**

[`V`](../AFLean/AFEquality/SpatialCubic.lean#L9) · [`rows`](../AFLean/AFEquality/SpatialCubic.lean#L10) · [`q`](../AFLean/AFEquality/SpatialCubic.lean#L11) · [`posBody`](../AFLean/AFEquality/SpatialCubic.lean#L19) · [`negBody`](../AFLean/AFEquality/SpatialCubic.lean#L20) · [`coeff`](../AFLean/AFEquality/SpatialCubic.lean#L23) · [`trilinear`](../AFLean/AFEquality/SpatialCubic.lean#L38)

</details>

### SpatialEquality.lean

[AFLean/AFEquality/SpatialEquality.lean](../AFLean/AFEquality/SpatialEquality.lean)

证明三维闭合取等定理，并把任意维结果归约到所列高维有限输入。

Proves the closed three-dimensional equality theorem and reduces the result in all dimensions to the stated higher-dimensional finite inputs.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`loritz_three_unconditional`](../AFLean/AFEquality/SpatialEquality.lean#L9) · [`paper_of_finite_AF_from_four_and_area_from_five`](../AFLean/AFEquality/SpatialEquality.lean#L20)

</details>

### SpatialNumericalAF.lean

[AFLean/AFEquality/SpatialNumericalAF.lean](../AFLean/AFEquality/SpatialNumericalAF.lean)

使用三维体积的二元型、正性和正交化，推出普通三维 AF。

Derives ordinary three-dimensional AF using positivity and orthogonalization in the polarized volume form.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`positive_binary`](../AFLean/AFEquality/SpatialNumericalAF.lean#L11) · [`exists_orthogonal`](../AFLean/AFEquality/SpatialNumericalAF.lean#L21) · [`body_line`](../AFLean/AFEquality/SpatialNumericalAF.lean#L26) · [`on_mixture`](../AFLean/AFEquality/SpatialNumericalAF.lean#L33) · [`spatial_ordinary_AF`](../AFLean/AFEquality/SpatialNumericalAF.lean#L96)

**定义与结构 · Definitions and structures**

[`Vir`](../AFLean/AFEquality/SpatialNumericalAF.lean#L9)

</details>

### SpatialSlices.lean

[AFLean/AFEquality/SpatialSlices.lean](../AFLean/AFEquality/SpatialSlices.lean)

通过空间凸体的平面切片证明层面积性质和三维中点体积不等式。

Proves layer-area properties and a three-dimensional midpoint volume inequality by planar slicing.

<details>
<summary>源码中的声明 · Declarations (29)</summary>

**定理与验证 · Theorems and checks**

[`compact_floor`](../AFLean/AFEquality/SpatialSlices.lean#L16) · [`sheet_sub`](../AFLean/AFEquality/SpatialSlices.lean#L18) · [`sheet_compact`](../AFLean/AFEquality/SpatialSlices.lean#L21) · [`sheet_convex`](../AFLean/AFEquality/SpatialSlices.lean#L28) · [`section_fubini`](../AFLean/AFEquality/SpatialSlices.lean#L41) · [`planar_sqrt`](../AFLean/AFEquality/SpatialSlices.lean#L69) · [`sqrt_scaled`](../AFLean/AFEquality/SpatialSlices.lean#L85) · [`area_mono`](../AFLean/AFEquality/SpatialSlices.lean#L93) · [`nonempty_of_area`](../AFLean/AFEquality/SpatialSlices.lean#L97) · [`sqrt_add`](../AFLean/AFEquality/SpatialSlices.lean#L101) · [`superlevel_convex`](../AFLean/AFEquality/SpatialSlices.lean#L109) · [`height_bdd`](../AFLean/AFEquality/SpatialSlices.lean#L139) · [`le_height`](../AFLean/AFEquality/SpatialSlices.lean#L144) · [`height_pos`](../AFLean/AFEquality/SpatialSlices.lean#L147) · [`level_nonempty`](../AFLean/AFEquality/SpatialSlices.lean#L156) · [`level_bounded`](../AFLean/AFEquality/SpatialSlices.lean#L163) · [`width_eq`](../AFLean/AFEquality/SpatialSlices.lean#L172) · [`level_width`](../AFLean/AFEquality/SpatialSlices.lean#L178) · [`normalized_layers`](../AFLean/AFEquality/SpatialSlices.lean#L197) · [`area_layers_add`](../AFLean/AFEquality/SpatialSlices.lean#L209) · [`spatial_midpoint_volume`](../AFLean/AFEquality/SpatialSlices.lean#L259)

**定义与结构 · Definitions and structures**

[`plane`](../AFLean/AFEquality/SpatialSlices.lean#L10) · [`stack`](../AFLean/AFEquality/SpatialSlices.lean#L11) · [`sheet`](../AFLean/AFEquality/SpatialSlices.lean#L12) · [`floorImage`](../AFLean/AFEquality/SpatialSlices.lean#L13) · [`sectionArea`](../AFLean/AFEquality/SpatialSlices.lean#L14) · [`sliceBody`](../AFLean/AFEquality/SpatialSlices.lean#L38) · [`height`](../AFLean/AFEquality/SpatialSlices.lean#L138) · [`layers`](../AFLean/AFEquality/SpatialSlices.lean#L195)

</details>

### SpectralMoment4.lean

[AFLean/AFEquality/SpectralMoment4.lean](../AFLean/AFEquality/SpectralMoment4.lean)

在给定 Hilbert 谱基及相应符号条件时，从谱数据恢复四维绝对值矩界。

Obtains a four-dimensional absolute-moment bound from a stipulated Hilbert spectral basis and sign hypotheses.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`diagonal_on_virtual`](../AFLean/AFEquality/SpectralMoment4.lean#L57) · [`inner_test`](../AFLean/AFEquality/SpectralMoment4.lean#L63) · [`spectral_primitive`](../AFLean/AFEquality/SpectralMoment4.lean#L71) · [`absolute_moment_of_spectral_basis`](../AFLean/AFEquality/SpectralMoment4.lean#L110)

**定义与结构 · Definitions and structures**

[`homogeneousTests4`](../AFLean/AFEquality/SpectralMoment4.lean#L9) · [`bodyTest`](../AFLean/AFEquality/SpectralMoment4.lean#L19) · [`testEmbeddings`](../AFLean/AFEquality/SpectralMoment4.lean#L23) · [`homogeneousOfVirtual`](../AFLean/AFEquality/SpectralMoment4.lean#L45)

</details>

### SpectralWindow.lean

[AFLean/AFEquality/SpectralWindow.lean](../AFLean/AFEquality/SpectralWindow.lean)

在给定测试空间内截取谱窗口并估计保留模态。

Truncates to a spectral window on a given test space and bounds the retained modes.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`window_mode`](../AFLean/AFEquality/SpectralWindow.lean#L8) · [`spectral_window_on_tests`](../AFLean/AFEquality/SpectralWindow.lean#L40)

</details>

### SphereEllipticity4.lean

[AFLean/AFEquality/SphereEllipticity4.lean](../AFLean/AFEquality/SphereEllipticity4.lean)

证明四维球面算子的线性、主符号连续性和一致椭圆性，定义对应能量。

Proves linearity, symbol continuity, and uniform ellipticity for the four-dimensional spherical operator and defines its energy.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`tangentHessian_linear_combination`](../AFLean/AFEquality/SphereEllipticity4.lean#L10) · [`operator_linear_combination`](../AFLean/AFEquality/SphereEllipticity4.lean#L28) · [`symbol_positive`](../AFLean/AFEquality/SphereEllipticity4.lean#L40) · [`symbol_scale`](../AFLean/AFEquality/SphereEllipticity4.lean#L46) · [`symbol_cont`](../AFLean/AFEquality/SphereEllipticity4.lean#L55) · [`uniform_ellipticity`](../AFLean/AFEquality/SphereEllipticity4.lean#L80) · [`canonical_energy`](../AFLean/AFEquality/SphereEllipticity4.lean#L111)

**定义与结构 · Definitions and structures**

[`principalSymbol`](../AFLean/AFEquality/SphereEllipticity4.lean#L36) · [`balls`](../AFLean/AFEquality/SphereEllipticity4.lean#L100)

</details>

### SphereIntegrals4.lean

[AFLean/AFEquality/SphereIntegrals4.lean](../AFLean/AFEquality/SphereIntegrals4.lean)

建立切 Hessian、算子和权重的连续可积性，证明加权配对和替换用的积分公式。

Establishes continuity and integrability for the tangent Hessian, operator, and weights and proves weighted pairing and replacement integrals.

<details>
<summary>源码中的声明 · Declarations (20)</summary>

**定理与验证 · Theorems and checks**

[`frame_cont`](../AFLean/AFEquality/SphereIntegrals4.lean#L13) · [`tangentHessian_continuous`](../AFLean/AFEquality/SphereIntegrals4.lean#L19) · [`disc_cont`](../AFLean/AFEquality/SphereIntegrals4.lean#L32) · [`ref_ge_one`](../AFLean/AFEquality/SphereIntegrals4.lean#L62) · [`weight_positive`](../AFLean/AFEquality/SphereIntegrals4.lean#L70) · [`density_continuous`](../AFLean/AFEquality/SphereIntegrals4.lean#L74) · [`weight_continuous`](../AFLean/AFEquality/SphereIntegrals4.lean#L79) · [`operator_continuous`](../AFLean/AFEquality/SphereIntegrals4.lean#L84) · [`integrate_weighted`](../AFLean/AFEquality/SphereIntegrals4.lean#L95) · [`weighted_pairing`](../AFLean/AFEquality/SphereIntegrals4.lean#L104) · [`replacement_integral`](../AFLean/AFEquality/SphereIntegrals4.lean#L124)

**定义与结构 · Definitions and structures**

[`SphereC2`](../AFLean/AFEquality/SphereIntegrals4.lean#L11) · [`SmoothPair4`](../AFLean/AFEquality/SphereIntegrals4.lean#L41) · [`density`](../AFLean/AFEquality/SphereIntegrals4.lean#L55) · [`ref`](../AFLean/AFEquality/SphereIntegrals4.lean#L57) · [`weight`](../AFLean/AFEquality/SphereIntegrals4.lean#L58) · [`operator`](../AFLean/AFEquality/SphereIntegrals4.lean#L59) · [`weightedMeasure`](../AFLean/AFEquality/SphereIntegrals4.lean#L60) · [`weightedFinite`](../AFLean/AFEquality/SphereIntegrals4.lean#L89) · [`operatorL2`](../AFLean/AFEquality/SphereIntegrals4.lean#L118)

</details>

### SphereMoment4.lean

[AFLean/AFEquality/SphereMoment4.lean](../AFLean/AFEquality/SphereMoment4.lean)

证明四维球面测度对非空开集赋正质量，并给出平移矩的一致正下界。

Proves that every nonempty open set has positive four-dimensional spherical area and bounds the translation moment from below uniformly.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`sphereArea_open_pos4`](../AFLean/AFEquality/SphereMoment4.lean#L10) · [`translationMoment4_continuous`](../AFLean/AFEquality/SphereMoment4.lean#L34) · [`translationMoment4_pos`](../AFLean/AFEquality/SphereMoment4.lean#L47) · [`translationMoment4_smul`](../AFLean/AFEquality/SphereMoment4.lean#L62) · [`sphere_uniform_translation4`](../AFLean/AFEquality/SphereMoment4.lean#L72)

**定义与结构 · Definitions and structures**

[`translationMoment4`](../AFLean/AFEquality/SphereMoment4.lean#L32) · [`coordinateDir`](../AFLean/AFEquality/SphereMoment4.lean#L42)

</details>

### SphereOperator4.lean

[AFLean/AFEquality/SphereOperator4.lean](../AFLean/AFEquality/SphereOperator4.lean)

构造四维球面的正交切标架，定义切 Hessian 和算子并证明其作用公式。

Constructs an orthonormal tangent frame on the sphere in dimension four, defines the tangent Hessian and operator, and proves their action formulas.

<details>
<summary>源码中的声明 · Declarations (13)</summary>

**定理与验证 · Theorems and checks**

[`frame_tangent`](../AFLean/AFEquality/SphereOperator4.lean#L17) · [`frame_orthonormal`](../AFLean/AFEquality/SphereOperator4.lean#L20) · [`frame_decomposition`](../AFLean/AFEquality/SphereOperator4.lean#L27) · [`ambientSupport_dir`](../AFLean/AFEquality/SphereOperator4.lean#L38) · [`tangentHessian_symmetric`](../AFLean/AFEquality/SphereOperator4.lean#L45) · [`tangentHessian_linear`](../AFLean/AFEquality/SphereOperator4.lean#L51) · [`sphereOperator_reference`](../AFLean/AFEquality/SphereOperator4.lean#L63) · [`sphereOperator_linear`](../AFLean/AFEquality/SphereOperator4.lean#L69) · [`sphereOperator_bochner`](../AFLean/AFEquality/SphereOperator4.lean#L75)

**定义与结构 · Definitions and structures**

[`sphereFrame`](../AFLean/AFEquality/SphereOperator4.lean#L14) · [`ambientSupport`](../AFLean/AFEquality/SphereOperator4.lean#L36) · [`tangentHessian`](../AFLean/AFEquality/SphereOperator4.lean#L42) · [`sphereOperator`](../AFLean/AFEquality/SphereOperator4.lean#L59)

</details>

### SphericalVolume4.lean

[AFLean/AFEquality/SphericalVolume4.lean](../AFLean/AFEquality/SphericalVolume4.lean)

对射线积分，并在单射条件下将四维体积写为支撑函数乘切 Hessian 行列式的积分。

Integrates along rays to express four-dimensional volume by a support-function and tangent-Hessian determinant integral under injectivity hypotheses.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`integrate_rays4`](../AFLean/AFEquality/SphericalVolume4.lean#L13) · [`realVolume_support_det_of_inj`](../AFLean/AFEquality/SphericalVolume4.lean#L75)

**定义与结构 · Definitions and structures**

[`E`](../AFLean/AFEquality/SphericalVolume4.lean#L8) · [`coords`](../AFLean/AFEquality/SphericalVolume4.lean#L9)

</details>

### StableReference4.lean

[AFLean/AFEquality/StableReference4.lean](../AFLean/AFEquality/StableReference4.lean)

对具有正内半径的参照体给出稳定的内部核心，并界定其附近的拟合平移。

Gives a stable inner core for references with positive inradius and bounds fitting translations nearby.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`stable_core4`](../AFLean/AFEquality/StableReference4.lean#L10) · [`nearby_translation_bound4`](../AFLean/AFEquality/StableReference4.lean#L43)

</details>

### SummandVariation.lean

[AFLean/AFEquality/SummandVariation.lean](../AFLean/AFEquality/SummandVariation.lean)

描述共享面坐标下的多面体加数移动，证明共同行的第一变分。

Describes variation of a polytopal summand in shared facet coordinates and computes first variation along the shared rows.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`charted_facet_translate`](../AFLean/AFEquality/SummandVariation.lean#L9) · [`shared_rows_variation`](../AFLean/AFEquality/SummandVariation.lean#L16)

</details>

### SupportBoundary4.lean

[AFLean/AFEquality/SupportBoundary4.lean](../AFLean/AFEquality/SupportBoundary4.lean)

证明凸体边界点有单位支撑法向，并识别光滑支撑函数梯度的值域。

Proves that a convex boundary point has a unit supporting normal and identifies the range of the smooth support-gradient map.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`dot_dualPoint`](../AFLean/AFEquality/SupportBoundary4.lean#L11) · [`dualPoint_pointFunctional`](../AFLean/AFEquality/SupportBoundary4.lean#L18) · [`contact_iff_gradient`](../AFLean/AFEquality/SupportBoundary4.lean#L26) · [`dot_comm4`](../AFLean/AFEquality/SupportBoundary4.lean#L40) · [`dot_scale_left`](../AFLean/AFEquality/SupportBoundary4.lean#L43) · [`boundary_has_unit_normal`](../AFLean/AFEquality/SupportBoundary4.lean#L48) · [`supportGradient_range`](../AFLean/AFEquality/SupportBoundary4.lean#L93)

**定义与结构 · Definitions and structures**

[`dualPoint`](../AFLean/AFEquality/SupportBoundary4.lean#L9) · [`supportGradient`](../AFLean/AFEquality/SupportBoundary4.lean#L22)

</details>

### SupportDensity.lean

[AFLean/AFEquality/SupportDensity.lean](../AFLean/AFEquality/SupportDensity.lean)

证明支撑函数之差构成含常数、分离点的函数格，并在球面连续函数中稠密。

Shows that differences of support functions form a point-separating lattice containing constants and are dense among continuous functions on the sphere.

<details>
<summary>源码中的声明 · Declarations (15)</summary>

**定理与验证 · Theorems and checks**

[`dotForm_apply`](../AFLean/AFEquality/SupportDensity.lean#L13) · [`dot_le`](../AFLean/AFEquality/SupportDensity.lean#L16) · [`support_attained`](../AFLean/AFEquality/SupportDensity.lean#L20) · [`support_add_body`](../AFLean/AFEquality/SupportDensity.lean#L26) · [`support_scale_body`](../AFLean/AFEquality/SupportDensity.lean#L38) · [`support_hull_body`](../AFLean/AFEquality/SupportDensity.lean#L57) · [`unitBall_support`](../AFLean/AFEquality/SupportDensity.lean#L80) · [`virtual_neg`](../AFLean/AFEquality/SupportDensity.lean#L94) · [`virtual_add`](../AFLean/AFEquality/SupportDensity.lean#L99) · [`virtual_sup`](../AFLean/AFEquality/SupportDensity.lean#L105) · [`virtual_const`](../AFLean/AFEquality/SupportDensity.lean#L116) · [`virtualSupports_dense`](../AFLean/AFEquality/SupportDensity.lean#L127)

**定义与结构 · Definitions and structures**

[`dotForm`](../AFLean/AFEquality/SupportDensity.lean#L10) · [`bodyHull`](../AFLean/AFEquality/SupportDensity.lean#L50) · [`virtualSupports`](../AFLean/AFEquality/SupportDensity.lean#L91)

</details>

### TerminalAxisPassage.lean

[AFLean/AFEquality/TerminalAxisPassage.lean](../AFLean/AFEquality/TerminalAxisPassage.lean)

由固定单纯形终点的零误差传到所有测试轴，推出各测度支撑上的统一平移。

Transfers zero error at the fixed-simplex endpoint to all test axes and obtains a common translation on their measure supports.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`areaFamily.zero_at_all_axes`](../AFLean/AFEquality/TerminalAxisPassage.lean#L13) · [`fixed_terminal_all_supports`](../AFLean/AFEquality/TerminalAxisPassage.lean#L27)

</details>

### TestSupport.lean

[AFLean/AFEquality/TestSupport.lean](../AFLean/AFEquality/TestSupport.lean)

建立测度支撑的闭性与几乎处处性质，并处理弱收敛下的闭支撑约束。

Establishes closedness and almost-everywhere properties of measure supports and handles a closed support condition under weak convergence.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`compl_support_eq`](../AFLean/AFEquality/TestSupport.lean#L9) · [`support_closed`](../AFLean/AFEquality/TestSupport.lean#L21) · [`ae_on_support`](../AFLean/AFEquality/TestSupport.lean#L27) · [`closedSupport_of_weak`](../AFLean/AFEquality/TestSupport.lean#L39)

**定义与结构 · Definitions and structures**

[`TestMeasure.of_weakly_dominated`](../AFLean/AFEquality/TestSupport.lean#L66) · [`TestMeasure.of_smooth_summands`](../AFLean/AFEquality/TestSupport.lean#L83)

</details>

### TranslatedVolume4.lean

[AFLean/AFEquality/TranslatedVolume4.lean](../AFLean/AFEquality/TranslatedVolume4.lean)

用平移处理任意原点位置，推广四维平行体公式及支撑 Hessian 的变换关系。

Uses translations to remove the restriction on the origin in the four-dimensional parallel-body formula and tracks the change in the support Hessian.

<details>
<summary>源码中的声明 · Declarations (7)</summary>

**定理与验证 · Theorems and checks**

[`ambientSupport_pointBody`](../AFLean/AFEquality/TranslatedVolume4.lean#L8) · [`translate_support_matrix`](../AFLean/AFEquality/TranslatedVolume4.lean#L14) · [`translate_smooth`](../AFLean/AFEquality/TranslatedVolume4.lean#L20) · [`ball_nhds`](../AFLean/AFEquality/TranslatedVolume4.lean#L26) · [`parallel_contains_interior`](../AFLean/AFEquality/TranslatedVolume4.lean#L32) · [`centered_shift`](../AFLean/AFEquality/TranslatedVolume4.lean#L42) · [`parallel_volume_arbitrary_origin`](../AFLean/AFEquality/TranslatedVolume4.lean#L53)

</details>

### TranslationBound4.lean

[AFLean/AFEquality/TranslationBound4.lean](../AFLean/AFEquality/TranslationBound4.lean)

比较四维参照凸体与位似球，给出混合面积测度上的统一平移下界。

Compares four-dimensional reference bodies with homothetic balls to obtain a uniform lower bound for translation under the mixed area measure.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_homothet4`](../AFLean/AFEquality/TranslationBound4.lean#L13) · [`contains_homothetic_ball4`](../AFLean/AFEquality/TranslationBound4.lean#L27) · [`mixedArea_translation_lower4`](../AFLean/AFEquality/TranslationBound4.lean#L50) · [`uniform_reference_translations4`](../AFLean/AFEquality/TranslationBound4.lean#L70)

**定义与结构 · Definitions and structures**

[`B`](../AFLean/AFEquality/TranslationBound4.lean#L10)

</details>

### TupleFanApproximation.lean

[AFLean/AFEquality/TupleFanApproximation.lean](../AFLean/AFEquality/TupleFanApproximation.lean)

用有限凸包及其 Minkowski 和构造凸体元组的共同简单法扇逼近序列。

Uses finite convex hulls and Minkowski sums to construct common simple fan approximations for tuples of convex bodies.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`finite_sum_hull`](../AFLean/AFEquality/TupleFanApproximation.lean#L22) · [`thicken_finite_tuple`](../AFLean/AFEquality/TupleFanApproximation.lean#L33) · [`simultaneous_fan_sequence`](../AFLean/AFEquality/TupleFanApproximation.lean#L68)

**定义与结构 · Definitions and structures**

[`TupleFan`](../AFLean/AFEquality/TupleFanApproximation.lean#L12)

</details>

### TupleRadical.lean

[AFLean/AFEquality/TupleRadical.lean](../AFLean/AFEquality/TupleRadical.lean)

从混合体积型的根空间假设出发，利用公共内接单纯形和共同法扇逼近，推出所有测试体上的共同平移。

Starts from a radical hypothesis for the mixed-volume form and uses a common inscribed simplex and fan approximations to obtain a common translation for all tests.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`positive_support_of_interior`](../AFLean/AFEquality/TupleRadical.lean#L21) · [`radical_of_common_simplex`](../AFLean/AFEquality/TupleRadical.lean#L56)

**定义与结构 · Definitions and structures**

[`FanFaceSum`](../AFLean/AFEquality/TupleRadical.lean#L12) · [`SimplexAxis`](../AFLean/AFEquality/TupleRadical.lean#L37)

</details>

### TwoFacetSteps4.lean

[AFLean/AFEquality/TwoFacetSteps4.lean](../AFLean/AFEquality/TwoFacetSteps4.lean)

处理两个可独立变化的四维参照体，连接两次面替换及参照顺序交换。

Handles two independently varying four-dimensional references and connects two facet replacement steps with interchange of the reference order.

<details>
<summary>源码中的声明 · Declarations (12)</summary>

**定理与验证 · Theorems and checks**

[`swap_refs`](../AFLean/AFEquality/TwoFacetSteps4.lean#L21) · [`swap_moment`](../AFLean/AFEquality/TwoFacetSteps4.lean#L25) · [`swap_form`](../AFLean/AFEquality/TwoFacetSteps4.lean#L30) · [`FacetInputs4.step`](../AFLean/AFEquality/TwoFacetSteps4.lean#L63) · [`two_facet_steps4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L90)

**定义与结构 · Definitions and structures**

[`ordinaryAF4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L11) · [`pairForm4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L14) · [`pairMoment4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L15) · [`facetEnergy4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L16) · [`facetError4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L18) · [`FaceGeometry4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L37) · [`FacetInputs4`](../AFLean/AFEquality/TwoFacetSteps4.lean#L55)

</details>

### UniformReference.lean

[AFLean/AFEquality/UniformReference.lean](../AFLean/AFEquality/UniformReference.lean)

建立更换正参照轴时的归一化能量比较。

Compares normalized energy after changing the positive reference axis.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`normalized_axis_bounds`](../AFLean/AFEquality/UniformReference.lean#L10)

</details>

### VariationBound4.lean

[AFLean/AFEquality/VariationBound4.lean](../AFLean/AFEquality/VariationBound4.lean)

用正支撑函数比及体积比较给出四维第一变分的上界。

Uses positive support-function ratios and volume comparison to upper-bound first variation in dimension four.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`support_pos_interior4`](../AFLean/AFEquality/VariationBound4.lean#L8) · [`support_ratio_volume_bound4`](../AFLean/AFEquality/VariationBound4.lean#L22) · [`firstVariation_upper`](../AFLean/AFEquality/VariationBound4.lean#L69)

</details>

### VertexCriterion4.lean

[AFLean/AFEquality/VertexCriterion4.lean](../AFLean/AFEquality/VertexCriterion4.lean)

利用参照体的平移不变性，把四维取等问题移到具有共同中心的有限法扇模型。

Uses translation invariance of the references to reduce four-dimensional equality to a finite fan model with a common center.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`mixedQ_translate_refs4`](../AFLean/AFEquality/VertexCriterion4.lean#L30) · [`actual_area_translate_refs4`](../AFLean/AFEquality/VertexCriterion4.lean#L37) · [`loritz4_of_recentered_fan`](../AFLean/AFEquality/VertexCriterion4.lean#L45)

**定义与结构 · Definitions and structures**

[`commonFacetData4_of_vertices`](../AFLean/AFEquality/VertexCriterion4.lean#L11)

</details>

### VirtualFaces.lean

[AFLean/AFEquality/VirtualFaces.lean](../AFLean/AFEquality/VirtualFaces.lean)

构造支撑函数差在各面的限制及低维坐标映射，证明真实凸体限制与其一致。

Constructs restrictions of support-function differences to projected facets and proves agreement with the restrictions for actual bodies.

<details>
<summary>源码中的声明 · Declarations (15)</summary>

**定理与验证 · Theorems and checks**

[`dotMap_apply`](../AFLean/AFEquality/VirtualFaces.lean#L12) · [`flipDot`](../AFLean/AFEquality/VirtualFaces.lean#L15) · [`body_support_injective`](../AFLean/AFEquality/VirtualFaces.lean#L18) · [`mem_exposedFaceBody`](../AFLean/AFEquality/VirtualFaces.lean#L77) · [`face_add`](../AFLean/AFEquality/VirtualFaces.lean#L82) · [`face_scale`](../AFLean/AFEquality/VirtualFaces.lean#L99) · [`chart_add`](../AFLean/AFEquality/VirtualFaces.lean#L119) · [`chart_scale`](../AFLean/AFEquality/VirtualFaces.lean#L128) · [`virtual_face_map`](../AFLean/AFEquality/VirtualFaces.lean#L140) · [`faceRestriction_body`](../AFLean/AFEquality/VirtualFaces.lean#L190) · [`faceRestriction_unique`](../AFLean/AFEquality/VirtualFaces.lean#L194)

**定义与结构 · Definitions and structures**

[`dotMap`](../AFLean/AFEquality/VirtualFaces.lean#L9) · [`exposedFaceBody`](../AFLean/AFEquality/VirtualFaces.lean#L65) · [`chartBody`](../AFLean/AFEquality/VirtualFaces.lean#L113) · [`faceRestriction`](../AFLean/AFEquality/VirtualFaces.lean#L187)

</details>

### VirtualMoment.lean

[AFLean/AFEquality/VirtualMoment.lean](../AFLean/AFEquality/VirtualMoment.lean)

把混合体积及面积积分延拓到支撑函数差，研究原始二次型和非光滑绝对值矩。

Extends mixed volume and area integrals to support-function differences and studies primitive forms and nonsmooth absolute moments.

<details>
<summary>源码中的声明 · Declarations (26)</summary>

**定理与验证 · Theorems and checks**

[`ofBody_add`](../AFLean/AFEquality/VirtualMoment.lean#L34) · [`ofBody_scale`](../AFLean/AFEquality/VirtualMoment.lean#L37) · [`write_diff`](../AFLean/AFEquality/VirtualMoment.lean#L40) · [`continuous_val`](../AFLean/AFEquality/VirtualMoment.lean#L44) · [`absVal_diff`](../AFLean/AFEquality/VirtualMoment.lean#L59) · [`moment_body`](../AFLean/AFEquality/VirtualMoment.lean#L93) · [`rp_body`](../AFLean/AFEquality/VirtualMoment.lean#L103) · [`rp_sym`](../AFLean/AFEquality/VirtualMoment.lean#L112) · [`form_sym`](../AFLean/AFEquality/VirtualMoment.lean#L134) · [`form_body_right`](../AFLean/AFEquality/VirtualMoment.lean#L136) · [`form_body_body`](../AFLean/AFEquality/VirtualMoment.lean#L139) · [`abs_diagonal`](../AFLean/AFEquality/VirtualMoment.lean#L143) · [`nonneg_body`](../AFLean/AFEquality/VirtualMoment.lean#L152) · [`inside_homothet`](../AFLean/AFEquality/VirtualMoment.lean#L164) · [`body_mono`](../AFLean/AFEquality/VirtualMoment.lean#L189) · [`zero_of_full_axis`](../AFLean/AFEquality/VirtualMoment.lean#L206) · [`primitive_of_AF`](../AFLean/AFEquality/VirtualMoment.lean#L228) · [`absolute_moment_of_AF`](../AFLean/AFEquality/VirtualMoment.lean#L291) · [`nonsmooth_abs_moment4`](../AFLean/AFEquality/VirtualMoment.lean#L306)

**定义与结构 · Definitions and structures**

[`supportDifferences`](../AFLean/AFEquality/VirtualMoment.lean#L11) · [`ofBody`](../AFLean/AFEquality/VirtualMoment.lean#L31) · [`absVal`](../AFLean/AFEquality/VirtualMoment.lean#L48) · [`areaFamily`](../AFLean/AFEquality/VirtualMoment.lean#L74) · [`moment`](../AFLean/AFEquality/VirtualMoment.lean#L80) · [`rightPair`](../AFLean/AFEquality/VirtualMoment.lean#L98) · [`form`](../AFLean/AFEquality/VirtualMoment.lean#L125)

</details>

### VolumeContinuity.lean

[AFLean/AFEquality/VolumeContinuity.lean](../AFLean/AFEquality/VolumeContinuity.lean)

证明凸体体积、Minkowski 和与混合体积在 Hausdorff 拓扑下的联合连续性。

Proves joint Hausdorff continuity of volume, Minkowski addition, and mixed volume.

<details>
<summary>源码中的声明 · Declarations (9)</summary>

**定理与验证 · Theorems and checks**

[`exists_close_point`](../AFLean/AFEquality/VolumeContinuity.lean#L14) · [`interior_persists`](../AFLean/AFEquality/VolumeContinuity.lean#L23) · [`exterior_persists`](../AFLean/AFEquality/VolumeContinuity.lean#L41) · [`realVolume_continuous`](../AFLean/AFEquality/VolumeContinuity.lean#L52) · [`minkowski_dist_le`](../AFLean/AFEquality/VolumeContinuity.lean#L93) · [`mixedQ_continuous`](../AFLean/AFEquality/VolumeContinuity.lean#L121) · [`mixedQ_tendsto_tuple`](../AFLean/AFEquality/VolumeContinuity.lean#L136)

**定义与结构 · Definitions and structures**

[`bodyContinuousAdd`](../AFLean/AFEquality/VolumeContinuity.lean#L108) · [`TestMeasure.of_hausdorff_summands`](../AFLean/AFEquality/VolumeContinuity.lean#L150)

</details>

### VolumePolarization4.lean

[AFLean/AFEquality/VolumePolarization4.lean](../AFLean/AFEquality/VolumePolarization4.lean)

对四维体积和曲率形式作交错差分，辨认对称化混合体积及曲率积分。

Uses alternating finite differences of four-dimensional volume and curvature forms to identify symmetrized mixed volumes and curvature integrals.

<details>
<summary>源码中的声明 · Declarations (6)</summary>

**定理与验证 · Theorems and checks**

[`difference_volume`](../AFLean/AFEquality/VolumePolarization4.lean#L13) · [`form_zero`](../AFLean/AFEquality/VolumePolarization4.lean#L23) · [`difference_form`](../AFLean/AFEquality/VolumePolarization4.lean#L32) · [`mixedQ_symmetrized`](../AFLean/AFEquality/VolumePolarization4.lean#L41) · [`mixedQ_curvature`](../AFLean/AFEquality/VolumePolarization4.lean#L58)

**定义与结构 · Definitions and structures**

[`difference4`](../AFLean/AFEquality/VolumePolarization4.lean#L9)

</details>

### VolumeVariation4.lean

[AFLean/AFEquality/VolumeVariation4.lean](../AFLean/AFEquality/VolumeVariation4.lean)

计算四维体积沿 Minkowski 射线的右导数，证明几何第一变分与曲率表示的等价性。

Computes the right derivative of four-dimensional volume along a Minkowski ray and equates geometric first variation with curvature representation.

<details>
<summary>源码中的声明 · Declarations (8)</summary>

**定理与验证 · Theorems and checks**

[`H_scale`](../AFLean/AFEquality/VolumeVariation4.lean#L11) · [`scale₁`](../AFLean/AFEquality/VolumeVariation4.lean#L17) · [`scale₂`](../AFLean/AFEquality/VolumeVariation4.lean#L24) · [`scale₃`](../AFLean/AFEquality/VolumeVariation4.lean#L32) · [`scale₄`](../AFLean/AFEquality/VolumeVariation4.lean#L36) · [`volume_ray_derivative`](../AFLean/AFEquality/VolumeVariation4.lean#L42) · [`curvature_iff_geometric_first_variation`](../AFLean/AFEquality/VolumeVariation4.lean#L76)

**定义与结构 · Definitions and structures**

[`dilate`](../AFLean/AFEquality/VolumeVariation4.lean#L8)

</details>

### WeakLimit.lean

[AFLean/AFEquality/WeakLimit.lean](../AFLean/AFEquality/WeakLimit.lean)

用测度质量上界、弱收敛和统一逼近控制带移动平移的积分极限。

Uses mass bounds, weak convergence, and uniform approximation to control an integral limit with varying translations.

<details>
<summary>源码中的声明 · Declarations (4)</summary>

**定理与验证 · Theorems and checks**

[`dot_sub_bound`](../AFLean/AFEquality/WeakLimit.lean#L9) · [`WeakData.massBound`](../AFLean/AFEquality/WeakLimit.lean#L46) · [`WeakData.translatedLimit`](../AFLean/AFEquality/WeakLimit.lean#L54)

**定义与结构 · Definitions and structures**

[`WeakData`](../AFLean/AFEquality/WeakLimit.lean#L33)

</details>

### WeakResolvent.lean

[AFLean/AFEquality/WeakResolvent.lean](../AFLean/AFEquality/WeakResolvent.lean)

用基态变换恒等式及给定的正则性，建立光滑移位方程的可解性。

Uses a ground-state identity and stipulated regularity to obtain solvability of the shifted equation in the smooth space.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`ground_state_integrand`](../AFLean/AFEquality/WeakResolvent.lean#L13) · [`smooth_shift_surjective`](../AFLean/AFEquality/WeakResolvent.lean#L24)

</details>


<a name="verification-files"></a>

## 验证文件 · Verification files

### ClosedEuclideanTarget.lean

[AFLean/checks/ClosedEuclideanTarget.lean](../AFLean/checks/ClosedEuclideanTarget.lean)

检查主定理的精确类型、实际欧氏单位球版本，以及混合面积测度的存在唯一性。

Checks the exact type of the main theorem, the actual Euclidean unit-ball statement, and existence and uniqueness of the mixed area measure.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/ClosedEuclideanTarget.lean#L7) · [`example 2`](../AFLean/checks/ClosedEuclideanTarget.lean#L10) · [`example 3`](../AFLean/checks/ClosedEuclideanTarget.lean#L21)

</details>

### FacetAndPlanarTargets.lean

[AFLean/checks/FacetAndPlanarTargets.lean](../AFLean/checks/FacetAndPlanarTargets.lean)

检查面求和公式、普通平面 AF、平面取等以及依赖高维面积表示的归约。

Checks the facet sum formula, ordinary planar AF, planar equality, and the reduction using higher-dimensional area representations.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FacetAndPlanarTargets.lean#L3) · [`example 2`](../AFLean/checks/FacetAndPlanarTargets.lean#L4) · [`example 3`](../AFLean/checks/FacetAndPlanarTargets.lean#L6) · [`example 4`](../AFLean/checks/FacetAndPlanarTargets.lean#L8) · [`example 5`](../AFLean/checks/FacetAndPlanarTargets.lean#L13)

</details>

### FacetGeometryTarget.lean

[AFLean/checks/FacetGeometryTarget.lean](../AFLean/checks/FacetGeometryTarget.lean)

检查对角多面体的面积表示和平衡，以及面锥体积、缩放和平移所用声明的公理依赖。

Checks the area representation and balance for diagonal polytopes and audits axioms for the facet-pyramid volume, scaling, and translation results.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FacetGeometryTarget.lean#L6)

</details>

### FiniteAreaTarget.lean

[AFLean/checks/FiniteAreaTarget.lean](../AFLean/checks/FiniteAreaTarget.lean)

以高维有限面积表示为输入检查任意维归约，同时检查正性、升维与极化规范化声明的公理依赖。

Checks the all-dimensional reduction from higher-dimensional finite area representation and audits positivity, dimension induction, and polarization normalization.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FiniteAreaTarget.lean#L7)

</details>

### FirstVariationTarget.lean

[AFLean/checks/FirstVariationTarget.lean](../AFLean/checks/FirstVariationTarget.lean)

检查多面体对任意凸测试体的体积第一变分及对应的有限测度构造。

Checks variation of a polytope's volume in an arbitrary convex test direction and the corresponding finite measure construction.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FirstVariationTarget.lean#L6)

</details>

### FourActualTarget.lean

[AFLean/checks/FourActualTarget.lean](../AFLean/checks/FourActualTarget.lean)

检查真正的四维欧氏单位球和混合面积测度上的取等判据，以及普通四维 AF。

Checks the equality theorem for the actual four-dimensional Euclidean unit ball and mixed area measure and ordinary four-dimensional AF.

<details>
<summary>源码中的声明 · Declarations (2)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FourActualTarget.lean#L7) · [`example 2`](../AFLean/checks/FourActualTarget.lean#L18)

</details>

### FourDimensionalTarget.lean

[AFLean/checks/FourDimensionalTarget.lean](../AFLean/checks/FourDimensionalTarget.lean)

检查从有限四维多面体 AF 假设出发、两个满维参照体的实际取等判据。

Checks the actual equality criterion for two full-dimensional references given ordinary AF for finite four-dimensional polytopes.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/FourDimensionalTarget.lean#L4)

</details>

### ManuscriptTarget.lean

[AFLean/checks/ManuscriptTarget.lean](../AFLean/checks/ManuscriptTarget.lean)

检查论文定理 1.1 的所有测试体版本、缩放系数唯一性，以及推论 6.1 的指定比例结论。

Checks Theorem 1.1 for all test bodies, uniqueness of the scaling factor, and the prescribed-factor form of Corollary 6.1.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`ordinary`](../AFLean/checks/ManuscriptTarget.lean#L8) · [`inclusion`](../AFLean/checks/ManuscriptTarget.lean#L20) · [`equality_iff_all_tests`](../AFLean/checks/ManuscriptTarget.lean#L27) · [`scale_unique`](../AFLean/checks/ManuscriptTarget.lean#L41) · [`proportional_all_tests`](../AFLean/checks/ManuscriptTarget.lean#L58)

</details>

### PolarizedVolumeTarget.lean

[AFLean/checks/PolarizedVolumeTarget.lean](../AFLean/checks/PolarizedVolumeTarget.lean)

展开混合体积的 Lebesgue 体积交错和、归一化因子和支撑函数，检查展开后的任意维主定理。

Expands mixed volume as an alternating sum of Lebesgue volumes, with its normalization and support function, and checks the expanded theorem in all dimensions.

<details>
<summary>源码中的声明 · Declarations (5)</summary>

**定理与验证 · Theorems and checks**

[`normalized`](../AFLean/checks/PolarizedVolumeTarget.lean#L19) · [`example 1`](../AFLean/checks/PolarizedVolumeTarget.lean#L31)

**定义与结构 · Definitions and structures**

[`V`](../AFLean/checks/PolarizedVolumeTarget.lean#L10) · [`args`](../AFLean/checks/PolarizedVolumeTarget.lean#L16) · [`support`](../AFLean/checks/PolarizedVolumeTarget.lean#L25)

</details>

### ProportionalAreasTarget.lean

[AFLean/checks/ProportionalAreasTarget.lean](../AFLean/checks/ProportionalAreasTarget.lean)

检查四维两个独立满维参照体下、已知测度比例时的共同平移。

Checks common translation with a prescribed ratio for two independently chosen full-dimensional four-dimensional references.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/ProportionalAreasTarget.lean#L6)

</details>

### ReplayClosed.lean

[AFLean/checks/ReplayClosed.lean](../AFLean/checks/ReplayClosed.lean)

运行 Lean 的内核重放，从外部依赖环境开始逐模块重新检查主结果所用声明和证明项。

Runs Lean kernel replay from the external dependency environment to recheck the declarations and proof terms used in the main result, module by module.

<details>
<summary>源码中的声明 · Declarations (1)</summary>

**定义与结构 · Definitions and structures**

[`main`](../AFLean/checks/ReplayClosed.lean#L7)

</details>

### SpatialTarget.lean

[AFLean/checks/SpatialTarget.lean](../AFLean/checks/SpatialTarget.lean)

检查三维普通 AF、满维参照体下的三维取等及从高维有限面积表示到论文主定理的归约。

Checks ordinary three-dimensional AF, three-dimensional equality for a full-dimensional reference, and the reduction from higher-dimensional finite area representations.

<details>
<summary>源码中的声明 · Declarations (3)</summary>

**定理与验证 · Theorems and checks**

[`example 1`](../AFLean/checks/SpatialTarget.lean#L4) · [`example 2`](../AFLean/checks/SpatialTarget.lean#L8) · [`example 3`](../AFLean/checks/SpatialTarget.lean#L26)

</details>
