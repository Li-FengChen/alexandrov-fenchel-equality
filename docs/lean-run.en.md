# Run and verify the Lean code

[中文](lean-run.md) · **English**

This project uses **Lean 4.19.0** and **mathlib v4.19.0**. Running a Lean source file type-checks its definitions and proofs. A successful build or check can produce only build progress or an axiom report.

## 1. Install the tools and open the project

1. Install Git and the Lean version manager elan. To read proofs interactively, install VS Code and the **Lean 4** extension. [Official Lean installation guide](https://lean-lang.org/install/manual/)
2. Run these commands in Windows PowerShell or a macOS or Linux terminal.

```text
git clone https://github.com/Li-FengChen/alexandrov-fenchel-equality.git
cd alexandrov-fenchel-equality/AFLean
lean --version
lake --version
```

If you used **Code → Download ZIP** on GitHub, extract the repository and open `AFLean`. If you downloaded the original `AF_Lean_Verification.zip`, extract it and open its `AFLean` folder. Your working directory should contain `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Elan reads `lean-toolchain` to select Lean 4.19.0 and installs it on first use.

## 2. Fetch dependencies and build

Run these commands in `AFLean`, one at a time. They are the same in PowerShell and macOS or Linux shells.

```text
lake exe cache get
lake build
lake build AFEquality.ProportionalAreas
```

- `lake exe cache get` fetches precompiled artifacts for mathlib and its dependencies. The first run needs internet access.
- `lake build` builds the default `AFEquality` library.
- `lake build AFEquality.ProportionalAreas` builds the prescribed-factor corollary separately for the manuscript checks and kernel replay.

## 3. Verify the manuscript results

After building, run these commands in PowerShell or a macOS or Linux terminal.

```text
lake env lean -DwarningAsError=true checks/ClosedEuclideanTarget.lean
lake env lean -DwarningAsError=true checks/ManuscriptTarget.lean
lake env lean -DwarningAsError=true checks/PolarizedVolumeTarget.lean
lake env lean -DwarningAsError=true checks/ProportionalAreasTarget.lean
lake env lean --run checks/ReplayClosed.lean
```

| Check | What it verifies |
| --- | --- |
| [ClosedEuclideanTarget.lean](../AFLean/checks/ClosedEuclideanTarget.lean) | The exact type `paper_unconditional : PaperTheorem` and the statement for the actual Euclidean ball and mixed area measure. |
| [ManuscriptTarget.lean](../AFLean/checks/ManuscriptTarget.lean) | Theorem 1.1 for all test bodies, uniqueness of the scaling factor, and the prescribed-factor version of Corollary 6.1. |
| [PolarizedVolumeTarget.lean](../AFLean/checks/PolarizedVolumeTarget.lean) | The alternating sum of coordinate Lebesgue volumes, the normalization factor, and the support function in the expanded main statement. |
| [ProportionalAreasTarget.lean](../AFLean/checks/ProportionalAreasTarget.lean) | A common translation with the prescribed factor for two full-dimensional reference bodies in dimension four. |
| [ReplayClosed.lean](../AFLean/checks/ReplayClosed.lean) | Lean's kernel replays the declarations used by the main result, module by module, starting from the dependency environment. |

In Linux, macOS, or Git Bash with `sh`, you can also run `sh verify.sh --full`. It builds the default library, audits the axiom reports in the main module, and checks the exact type of the main theorem in a separate file. In native PowerShell, the commands above check the main theorem directly. To print the main module's axiom reports manually, run `lake env lean -DwarningAsError=true AFEquality.lean`. The shell script applies the automatic axiom filter when it runs those checks.

The main theorem and manuscript declarations depend transitively on `propext`, `Classical.choice`, and `Quot.sound`. The bundled replay log records 160 project modules and 1,287 theorem declarations. [Bundled verification log](../AFLean/verification.txt)

## 4. Check a single file or read proofs in an editor

After building, use this command to check one file. Replace the last path with any file from the index.

```text
lake env lean -DwarningAsError=true AFEquality/Geometry.lean
```

In VS Code, open the `AFLean` directory with **File → Open Folder**. Open a `.lean` file and place the cursor on a proof step after `by`. Lean Infoview displays the current hypotheses and goals. Hover over a theorem name to see its type.

Read the hypotheses to the left of the colon that introduces the conclusion, then read the conclusion itself. From `paper_unconditional`, follow `PaperTheorem` to its statement. For the version corresponding most closely to the manuscript, start with `equality_iff_all_tests` in `ManuscriptTarget.lean`.

- [Main theorem proof](../AFLean/AFEquality/AllFiniteAreas.lean#L83)
- [Main theorem statement](../AFLean/AFEquality/Geometry.lean#L84)
- [Manuscript checks](../AFLean/checks/ManuscriptTarget.lean)
- [Index of all 192 Lean files](lean-files.md)
