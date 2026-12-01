# 满维参照体的 Alexandrov–Fenchel 取等定理

*Equality in the Alexandrov–Fenchel inequality with full-dimensional reference bodies*

**中文** · [English](README.en.md)

**[下载论文 PDF](https://github.com/Li-FengChen/alexandrov-fenchel-equality/raw/refs/heads/main/equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf)** · [在线预览论文](equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf)

## 项目说明

### 中文简介

本项目研究 Alexandrov–Fenchel 不等式的取等条件。在任意维数 $`n\ge 2`$ 下，若所有参照体都有非空内部，且两个待比较凸集与参照体的混合体积为正，则不等式取等当且仅当其中一个凸集经正比例缩放和平移后，其支撑函数与另一个凸集的支撑函数在单位球对应的混合面积测度支撑上相同。同一组缩放和平移参数适用于所有凸测试体。论文还证明，若一个混合面积测度等于另一个乘以给定的非负系数，则可沿用该比例得到共同平移，即使原混合体积为零。

证明用具有共同简单法扇的多面体逼近凸集，通过与面数无关的误差估计，将参照体逐个替换为同一个内接单纯形，再把结果传到极限。配套 Lean 4 工程形式化了主定理、指定比例推论，以及零混合体积时的球与单点反例。

### English Introduction

This project studies equality in the Alexandrov–Fenchel inequality. In every dimension $`n\ge 2`$, when the reference bodies have nonempty interior and the mixed volume of the two convex sets with those bodies is positive, equality holds exactly when one set can be scaled by a positive factor and translated so that its support function agrees with that of the other set on the support of the mixed area measure associated with the Euclidean unit ball and the reference bodies. The same dilation and translation work on the corresponding support for every convex test body. If one mixed area measure is a prescribed nonnegative multiple of the other, a separate corollary gives a common translation with that factor even when the original mixed volume is zero.

The proof approximates the convex sets by polytopes with common simple normal fans. An estimate independent of the number of facets allows the reference bodies to be replaced one at a time by a fixed inscribed simplex before passing to the limit. The accompanying Lean 4 project formalizes the equality theorem, the prescribed-factor corollary, and a ball–point counterexample at zero mixed volume.

### AI 生成说明 / AI Disclosure

本仓库的论文稿件使用 **ChatGPT 6.2 Astra** 生成，推理档位为 **「极高」**。仓库附有 Lean 4 形式化源码及其复核记录。

The manuscript in this repository was generated using **ChatGPT 6.2 Astra** with reasoning set to **Extra High** (极高). The repository includes the Lean 4 formalization source files and verification records.

### 研究背景

AF 不等式是凸几何中关于混合体积的基本不等式。在 $`n\ge 2`$ 维空间固定 $`n-2`$ 个参照体 $`\mathcal C=(C_1,\ldots,C_{n-2})`$ 后，记 $`Q(X,Y)=V_n(X,Y,C_1,\ldots,C_{n-2})`$。不等式断言 $`Q(K,L)^2\ge Q(K,K)Q(L,L)`$。取等问题问的是，数值上的等号对两个凸集的形状和相对位置意味着什么。

Schneider 的综述将用混合面积测度刻画取等的猜想归于 A. Loritz。Shenfeld 与 van Handel 对多面体参照体给出了取等分类。本文处理猜想 A 中参照体均为满维、混合体积为正的情形，允许参照体具有任意边界正则性。论文指出，从多面体逼近一般凸体时，等号可能无法在逼近过程中保持，因此证明需要一个与面数无关、能传到极限的误差估计。[论文第 1 节](Loritz-A.tex#L47)

### 基本定义

- **满维参照体与测试体。** 这里的凸集都是非空紧凸集。满维是指在 $`\mathbb R^n`$ 中有非空内部。主定理要求参照体 $`C_i`$ 满维，参与比较的 $`K,L`$ 及测试体 $`Z`$ 可以是低维集合。二维时参照体组为空。
- **Minkowski 和与混合体积。** $`X+Y=\{x+y:x\in X,\ y\in Y\}`$。将凸集先按非负系数缩放再相加，所得体积是这些系数的多项式。对于 $`t_1A_1+\cdots+t_nA_n`$，体积多项式中 $`t_1\cdots t_n`$ 的系数除以 $`n!`$，就是混合体积 $`V_n(A_1,\ldots,A_n)`$。所有参数都取同一个凸集时，混合体积等于它的普通体积。
- **支撑函数。** $`h_X(u)=\max_{x\in X}\langle x,u\rangle`$，表示凸集 $`X`$ 在方向 $`u`$ 上的最大投影。将 $`L`$ 缩放 $`a>0`$ 倍并平移 $`v`$ 后，支撑函数变为 $`a h_L(u)+\langle v,u\rangle`$。主定理比较的正是这个函数与 $`h_K`$ 在指定方向上的值。
- **混合面积测度。** $`S_{Z,\mathcal C}`$ 是由测试体 $`Z`$ 和参照体组 $`\mathcal C`$ 确定的单位球面上的有限非负测度。它把支撑函数和混合体积连接起来，满足 $`Q(X,Z)=\frac{1}{n}\int_{\mathbb S^{n-1}} h_X(u)\,dS_{Z,\mathcal C}(u)`$。
- **测度的支撑。** 一个单位方向位于测度支撑中，当且仅当包含该方向的每个球面开邻域都有正测度。本文用欧氏单位球 $`B`$ 作为测试体时，记对应测度为 $`S_{B,\mathcal C}`$。在该测度的支撑上找到的一组缩放和平移参数，也适用于所有其他测试体对应的支撑。[论文第 2 节](Loritz-A.tex#L80)

## 论文与源码

| 资料 | 内容 |
| --- | --- |
| [在线预览论文 PDF](equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf) · [LaTeX 源稿](Loritz-A.tex) | 数学证明，以及论文各步骤与 Lean 声明的对照。 |
| [研究笔记 PDF（中文）](docs/AF_取等条件研究笔记_阅读版.pdf) · [阅读指引](docs/AF_取等条件研究笔记.md) | 2026 年 11 月 26 日版，记录已知取等分类、候选证明、定量估计与 Lean 形式化的进展。 |
| [Lean 工程目录](AFLean/) · [全部证明模块](AFLean/AFEquality/) | 192 个原始 `.lean` 文件随仓库展开，可直接在 GitHub 打开。 |
| [主定理源码](AFLean/AFEquality/AllFiniteAreas.lean#L83) · [论文命题检查](AFLean/checks/ManuscriptTarget.lean) | 从主定理、所有测试体版本和指定比例推论开始阅读。 |
| [原始 Lean 压缩包](AF_Lean_Verification.zip) | 保留的原始 ZIP，可整包下载。 |
| [如何运行 Lean](docs/lean-run.md) · [逐文件定理索引](docs/lean-files.md) | 安装、构建和验证步骤，以及每个 Lean 文件的作用与声明链接。 |

### 研究笔记阅读指引

想了解问题背景，可先读第 1–5 节的已知分类与具体算例。想追踪论文的证明路线，可读第 38–46 节的固定单纯形、逐步替换和面数无关的误差估计。第 47–49 节记录以五项经典几何事实为输入的归约。第 56–58 节记录混合面积公式的构造、任意维闭合主声明、指定比例推论和零混合体积反例。

笔记保留了早期路线的假设和待证步骤。引用主要结论时，可对照论文定理 1.1、推论 6.1 及仓库的验证记录。PDF 阅读版已排好所有公式，保留原章节与公式编号，并提供可点击目录。[打开 PDF 阅读版](docs/AF_取等条件研究笔记_阅读版.pdf) · [下载未经排版调整的原稿](https://raw.githubusercontent.com/Li-FengChen/alexandrov-fenchel-equality/1315c0887c232eaa75673398334dae7fe2f67855/docs/AF_%E5%8F%96%E7%AD%89%E6%9D%A1%E4%BB%B6%E7%A0%94%E7%A9%B6%E7%AC%94%E8%AE%B0.md) · [Lean 核验记录](AFLean/verification.txt)

## 主要结果

**取等定理（定理 1.1）。** 若各参照体均满维，且非空紧凸集 $`K,L`$ 满足 $`Q(K,L)>0`$，以下三项等价。

1. $`Q(K,L)^2=Q(K,K)Q(L,L)`$。
2. 存在 $`a>0`$ 和 $`v\in\mathbb R^n`$，使得对每个测试体 $`Z`$，恒等式 $`h_K(u)-a h_L(u)=\langle v,u\rangle`$ 在混合面积测度 $`S_{Z,\mathcal C}`$ 支撑上的每个方向 $`u`$ 都成立。同一组 $`(a,v)`$ 同时适用于所有 $`Z`$。
3. 上述支撑函数恒等式在混合面积测度 $`S_{B,\mathcal C}`$ 的支撑上成立，其中 $`a>0`$ 和 $`v`$ 只需对单位球这一测试体选定。

取等时，缩放系数唯一，由 $`a=Q(K,L)/Q(L,L)`$ 给出。

**指定比例推论（推论 6.1）。** 若 $`S_{K,\mathcal C}=a S_{L,\mathcal C}`$，其中 $`a\ge0`$ 已给定，则存在同一个平移向量 $`v`$，使上述恒等式用原来的 $`a`$ 在所有测试体的测度支撑上成立。该推论也覆盖 $`Q(K,L)=0`$。在零混合体积下，单位球与单点的反例表明，单凭 AF 取等无法推出该支撑函数恒等式。

## 证明做了什么

1. **建立几何模型。** Lean 从坐标 Lebesgue 体积的有限差分定义混合体积，再由多面体的面公式和维数归纳构造混合面积测度。[混合体积定义](AFLean/AFEquality/Geometry.lean#L53) · [混合面积测度的构造](AFLean/AFEquality/AllFiniteAreas.lean#L76)
2. **在多面体上控制误差。** 用具有共同简单法扇的多面体同时逼近输入凸体。建立与面数无关的误差界，将参照体逐个替换为同一个内接单纯形，并用其面法向插值构造平移。[共同法扇逼近](AFLean/AFEquality/TupleFanApproximation.lean#L68) · [参照体替换估计](AFLean/AFEquality/AllFacetSteps.lean#L71)
3. **把估计传到极限。** 利用 Hausdorff 收敛和混合面积测度的弱收敛，得到对所有测试体通用的支撑函数恒等式。[所有测度支撑上的共同平移](AFLean/AFEquality/TerminalAxisPassage.lean#L27)

| 结果 | Lean 入口 |
| --- | --- |
| 闭合的主定理，类型为 `AFEquality.PaperTheorem` | [`paper_unconditional`](AFLean/AFEquality/AllFiniteAreas.lean#L83) |
| 欧氏单位球与其实际混合面积测度上的取等判据 | [`loritz_positive_actual`](AFLean/AFEquality/EuclideanLoritz.lean#L23) |
| 所有测试体版本、缩放系数唯一性和指定比例推论 | [`ManuscriptTarget.lean`](AFLean/checks/ManuscriptTarget.lean) |
| 指定比例结论及零混合体积反例 | [`proportional_areas_common_translation`](AFLean/AFEquality/ProportionalAreas.lean#L12)、[`ball_point_zero_branch`](AFLean/AFEquality/EuclideanLoritz.lean#L39) |

## 本地复核

安装步骤、Windows 与 macOS/Linux 命令、如何检查单个文件和阅读证明见 [Lean 运行指南](docs/lean-run.md)。每个文件所包含的定理、定义和验证见 [Lean 源文件与定理索引](docs/lean-files.md)。

克隆仓库或通过 GitHub 的 **Code → Download ZIP** 下载整个仓库，即可从已展开的 `AFLean/` 目录运行检查。完整命令与原始输出见 [原始 Lean 工程说明（中文）](AFLean/README.md)、[英文译本](docs/lean-project-notes.en.md)和[随包验证记录](AFLean/verification.txt)。

工程锁定 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在支持 `sh` 的终端运行以下命令。

```sh
cd AFLean
lake exe cache get
sh verify.sh --full
lake build AFEquality.ProportionalAreas
lake env lean -DwarningAsError=true checks/ManuscriptTarget.lean
```

随包记录显示，完整构建、主定理类型检查、论文对应检查与内核重放均通过。主定理和论文对应声明的传递公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。更多检查命令见 Lean 工程说明。

上传时复核了 `ClosedEuclideanTarget.lean` 和 `ManuscriptTarget.lean`，两项均通过。此次复核复用了已有构建产物，对应的 192 个 Lean 源文件与仓库版本逐文件一致。另运行 `ReplayClosed.lean`，由 Lean 内核重新检查了 160 个项目模块中的 1,287 条定理声明。
