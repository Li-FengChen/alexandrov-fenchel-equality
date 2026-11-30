# 满维参照体的 Alexandrov–Fenchel 取等定理

*Equality in the Alexandrov–Fenchel inequality with full-dimensional reference bodies*

本仓库收录论文及配套 Lean 4 形式化。论文给出任意维数 $`n\ge 2`$ 下、所有参照体都有非空内部且混合体积为正时的 Alexandrov–Fenchel（AF）取等判据。这是 Schneider 综述中归于 A. Loritz 的猜想 A 在上述条件下的结论。

## 主要结果

固定参照体 $`\mathcal C=(C_1,\dots,C_{n-2})`$，记 $`Q(X,Y)=V_n(X,Y,C_1,\dots,C_{n-2})`$，$`h_X`$ 为支撑函数，$`S_{Z,\mathcal C}`$ 为测试体 $`Z`$ 与这些参照体的混合面积测度，$`B`$ 为欧氏单位球。

**取等定理（定理 1.1）。** 对任意非空紧凸集 $`K,L`$，若 $`Q(K,L)>0`$，以下三项等价。

1. $`Q(K,L)^2=Q(K,K)Q(L,L)`$。
2. 存在 $`a>0`$ 和 $`v\in\mathbb R^n`$，使得对每个测试体 $`Z`$，恒等式 $`h_K(u)-a h_L(u)=\langle v,u\rangle`$ 在混合面积测度 $`S_{Z,\mathcal C}`$ 支撑上的每个方向 $`u`$ 都成立。同一组 $`(a,v)`$ 同时适用于所有 $`Z`$。
3. 上述支撑函数恒等式在混合面积测度 $`S_{B,\mathcal C}`$ 的支撑上成立，其中 $`a>0`$ 和 $`v`$ 只需对单位球这一测试体选定。

取等时，缩放系数唯一，由 $`a=Q(K,L)/Q(L,L)`$ 给出。

**指定比例推论（推论 6.1）。** 若 $`S_{K,\mathcal C}=a S_{L,\mathcal C}`$，其中 $`a\ge0`$ 已给定，则存在同一个平移向量 $`v`$，使上述恒等式用原来的 $`a`$ 在所有测试体的测度支撑上成立。该推论也覆盖 $`Q(K,L)=0`$。在零混合体积下，单位球与单点的反例表明，单凭 AF 取等无法推出该支撑函数恒等式。

## 证明做了什么

论文用具有共同简单法扇的多面体逼近给定凸体。在该模型上建立与面数无关的误差估计，把参照体逐个替换为同一个内接单纯形，用单纯形的面法向插值构造平移，再通过 Hausdorff 收敛与混合面积测度的弱收敛得到对所有测试体通用的平移。

Lean 工程用坐标 Lebesgue 体积的有限差分定义混合体积，并通过维数归纳构造实际混合面积测度。论文附录逐项对应纸笔证明和 Lean 声明。

| 结果 | Lean 入口 |
| --- | --- |
| 闭合的主定理，类型为 `AFEquality.PaperTheorem` | [`paper_unconditional`](AFLean/AFEquality/AllFiniteAreas.lean#L83) |
| 欧氏单位球与其实际混合面积测度上的取等判据 | [`loritz_positive_actual`](AFLean/AFEquality/EuclideanLoritz.lean#L23) |
| 所有测试体版本、缩放系数唯一性和指定比例推论 | [`ManuscriptTarget.lean`](AFLean/checks/ManuscriptTarget.lean) |
| 指定比例结论及零混合体积反例 | [`proportional_areas_common_translation`](AFLean/AFEquality/ProportionalAreas.lean#L12)、[`ball_point_zero_branch`](AFLean/AFEquality/EuclideanLoritz.lean#L39) |

## 论文与复核

- [论文 PDF](equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf)和 [LaTeX 源稿](Loritz-A.tex)。
- [Lean 工程说明](AFLean/README.md)、[原始 Lean 压缩包](AF_Lean_Verification.zip)和[随包验证记录](AFLean/verification.txt)。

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
