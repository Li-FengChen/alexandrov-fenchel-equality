# 如何运行与核验 Lean 代码

**中文** · [English](lean-run.en.md)

本工程使用 **Lean 4.19.0** 和 **mathlib v4.19.0**。运行 Lean 源文件会检查定义与证明是否通过类型检查；构建成功或某个检查通过时，有的命令只输出构建进度或公理列表。

## 1. 安装并进入工程

1. 安装 Git 和 Lean 的版本管理器 elan。需要交互查看证明时，再安装 VS Code 和 **Lean 4** 扩展。安装方法见 [Lean 官方安装指南](https://lean-lang.org/install/manual/)。
2. 在 Windows PowerShell、macOS 或 Linux 的终端执行以下命令。

```text
git clone https://github.com/Li-FengChen/alexandrov-fenchel-equality.git
cd alexandrov-fenchel-equality/AFLean
lean --version
lake --version
```

如果已经在 GitHub 通过 **Code → Download ZIP** 下载整个仓库，可解压后直接进入 `AFLean`。如果只下载了原始 `AF_Lean_Verification.zip`，解压后同样进入其中的 `AFLean`。在终端运行命令时，当前目录应有 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json`。elan 会根据 `lean-toolchain` 选择 Lean 4.19.0，首次使用时会安装该版本。

## 2. 下载依赖并构建

以下命令在 PowerShell 与 macOS/Linux 终端中相同。请在 `AFLean` 下逐条执行，等前一条完成后再运行下一条。

```text
lake exe cache get
lake build
lake build AFEquality.ProportionalAreas
```

- `lake exe cache get` 取得 mathlib 等依赖的预编译缓存，首次运行需要联网。
- `lake build` 构建默认的 `AFEquality` 库。
- `lake build AFEquality.ProportionalAreas` 单独构建指定比例推论，供论文命题检查和内核重放导入。

## 3. 复核论文里的结论

构建完成后，以下命令可以直接在 PowerShell 或 macOS/Linux 终端执行。

```text
lake env lean -DwarningAsError=true checks/ClosedEuclideanTarget.lean
lake env lean -DwarningAsError=true checks/ManuscriptTarget.lean
lake env lean -DwarningAsError=true checks/PolarizedVolumeTarget.lean
lake env lean -DwarningAsError=true checks/ProportionalAreasTarget.lean
lake env lean --run checks/ReplayClosed.lean
```

| 检查 | 它核验什么 |
| --- | --- |
| [ClosedEuclideanTarget.lean](../AFLean/checks/ClosedEuclideanTarget.lean) | 主声明 `paper_unconditional : PaperTheorem` 的精确类型，以及实际单位球与混合面积测度的版本。 |
| [ManuscriptTarget.lean](../AFLean/checks/ManuscriptTarget.lean) | 论文定理 1.1 的所有测试体版本、缩放系数唯一性和推论 6.1 的指定比例版本。 |
| [PolarizedVolumeTarget.lean](../AFLean/checks/PolarizedVolumeTarget.lean) | 将混合体积展开为坐标 Lebesgue 体积的交错和，并检查规范化因子和支撑函数。 |
| [ProportionalAreasTarget.lean](../AFLean/checks/ProportionalAreasTarget.lean) | 在四维两个满维参照体下，按给定比例得到共同平移。 |
| [ReplayClosed.lean](../AFLean/checks/ReplayClosed.lean) | 从依赖环境开始，交给 Lean 内核逐模块重放主结果使用的声明。 |

在 Linux、macOS 或支持 `sh` 的 Git Bash 中，也可以执行 `sh verify.sh --full`。该脚本会构建默认库，核对总入口的公理列表，并在单独文件里检查主定理的精确类型。纯 PowerShell 中可直接运行上面的主定理检查；如需另外打印总入口的公理列表，执行 `lake env lean -DwarningAsError=true AFEquality.lean`。总入口的手动打印没有脚本里的自动筛选步骤。

主定理和论文对应声明的传递公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。随包内核重放记录为 160 个项目模块和 1,287 条定理声明。可将自己的终端输出与[随包验证记录](../AFLean/verification.txt)对照。

## 4. 检查一个文件或在编辑器里读证明

在完成构建后，按下面的方式检查单个文件。把最后的路径换成索引里的目标文件即可。

```text
lake env lean -DwarningAsError=true AFEquality/Geometry.lean
```

在 VS Code 的 **File → Open Folder** 中打开 `AFLean` 这一目录。打开目标 `.lean` 文件，将光标放到 `by` 后的证明步骤上，Lean Infoview 会显示当前假设和待证目标。把鼠标悬停在定理名上可以查看它的类型。

读命题时先看冒号前列出的前提，再看冒号后的结论。主定理正文可从 `paper_unconditional` 跳到 `PaperTheorem` 的命题定义；更贴近论文正文的版本可从 `ManuscriptTarget.lean` 里的 `equality_iff_all_tests` 开始。

- [主定理的证明](../AFLean/AFEquality/AllFiniteAreas.lean#L83)
- [主定理命题类型](../AFLean/AFEquality/Geometry.lean#L84)
- [论文命题检查](../AFLean/checks/ManuscriptTarget.lean)
- [192 个 Lean 源文件与定理索引](lean-files.md)
