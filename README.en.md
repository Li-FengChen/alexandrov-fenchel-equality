# Equality in the Alexandrov–Fenchel inequality with full-dimensional reference bodies

[中文](README.md) · **English**

**[Download the paper PDF](https://github.com/Li-FengChen/alexandrov-fenchel-equality/raw/refs/heads/main/equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf)** · [Preview the paper online](equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf)

## Project overview

This project studies equality in the Alexandrov–Fenchel inequality. In every dimension $`n\ge 2`$, when the reference bodies have nonempty interior and the mixed volume of the two convex sets with those bodies is positive, equality holds exactly when one set can be scaled by a positive factor and translated so that its support function agrees with that of the other set on the support of the mixed area measure associated with the Euclidean unit ball and the reference bodies. The same dilation and translation work on the corresponding support for every convex test body. If one mixed area measure is a prescribed nonnegative multiple of the other, a separate corollary gives a common translation with that factor even when the original mixed volume is zero.

The proof approximates the convex sets by polytopes with common simple normal fans. An estimate independent of the number of facets allows the reference bodies to be replaced one at a time by a fixed inscribed simplex before passing to the limit. The accompanying Lean 4 project formalizes the equality theorem, the prescribed-factor corollary, and a ball–point counterexample at zero mixed volume.

### AI disclosure

The manuscript in this repository was generated using **ChatGPT 6.2 Astra** with reasoning set to **Extra High** (极高). The repository includes the Lean 4 formalization source files and verification records.

### Research background

The Alexandrov–Fenchel (AF) inequality is a fundamental inequality for mixed volumes in convex geometry. In dimension $`n\ge 2`$, fix $`n-2`$ reference bodies $`\mathcal C=(C_1,\ldots,C_{n-2})`$ and write $`Q(X,Y)=V_n(X,Y,C_1,\ldots,C_{n-2})`$. The inequality states that $`Q(K,L)^2\ge Q(K,K)Q(L,L)`$. The equality problem asks what equality says about the shapes and relative positions of the two convex sets.

Schneider's survey attributes to A. Loritz a conjecture characterizing equality in terms of mixed area measures. Shenfeld and van Handel classified equality for polytopal reference bodies. This paper treats Conjecture A for full-dimensional reference bodies and positive mixed volume, allowing arbitrary boundary regularity. Equality can be lost along a polytope approximation, so the proof needs an error estimate that is independent of the number of facets and survives the limit. [Paper, Section 1](Loritz-A.tex#L47)

### Basic definitions

- **Full-dimensional reference bodies and test bodies.** The convex sets here are nonempty and compact. A set is full-dimensional if it has nonempty interior in $`\mathbb R^n`$. The theorem requires the reference bodies $`C_i`$ to be full-dimensional. The sets $`K,L`$ and the test body $`Z`$ may be lower-dimensional. The list of reference bodies is empty in dimension two.
- **Minkowski sum and mixed volume.** The Minkowski sum is $`X+Y=\{x+y:x\in X,\ y\in Y\}`$. The volume of a Minkowski sum with nonnegative scaling coefficients is a polynomial in those coefficients. For $`t_1A_1+\cdots+t_nA_n`$, divide the coefficient of $`t_1\cdots t_n`$ by $`n!`$ to obtain the mixed volume $`V_n(A_1,\ldots,A_n)`$. When all arguments are the same set, its mixed volume is its ordinary volume.
- **Support function.** The support function $`h_X(u)=\max_{x\in X}\langle x,u\rangle`$ gives the largest scalar projection of $`X`$ in the direction $`u`$. Scaling $`L`$ by $`a>0`$ and translating it by $`v`$ changes its support function to $`a h_L(u)+\langle v,u\rangle`$. The theorem compares this function to $`h_K`$ on the specified directions.
- **Mixed area measure.** The test body $`Z`$ and references $`\mathcal C`$ determine a finite nonnegative measure $`S_{Z,\mathcal C}`$ on the unit sphere. It relates support functions to mixed volume through $`Q(X,Z)=\frac{1}{n}\int_{\mathbb S^{n-1}} h_X(u)\,dS_{Z,\mathcal C}(u)`$.
- **Support of a measure.** A unit direction belongs to the support if every open neighborhood of it on the sphere has positive measure. For the Euclidean unit ball $`B`$, the measure is $`S_{B,\mathcal C}`$. Scaling and translation that work on its support also work on the support corresponding to every other test body. [Paper, Section 2](Loritz-A.tex#L80)

## Paper and source code

| Resource | Contents |
| --- | --- |
| [Preview the paper PDF](equality%20in%20the%20alexandrov%E2%80%93fenchel%20inequality%20with%20full-dimensional%20reference%20bodies.pdf) · [LaTeX source](Loritz-A.tex) | The mathematical proof and its correspondence with the Lean declarations. |
| [Research notes PDF (Chinese)](docs/AF_取等条件研究笔记_阅读版.pdf) · [Reading guide](docs/AF_取等条件研究笔记.md) | The November 26, 2026 version records known equality classifications, candidate proofs, quantitative estimates, and progress on the Lean formalization. |
| [Lean project](AFLean/) · [All proof modules](AFLean/AFEquality/) | Browse all 192 original `.lean` files directly on GitHub. |
| [Main theorem source](AFLean/AFEquality/AllFiniteAreas.lean#L83) · [Manuscript checks](AFLean/checks/ManuscriptTarget.lean) | Start with the main theorem, the all-test-body statement, and the prescribed-factor corollary. |
| [Original Lean ZIP](AF_Lean_Verification.zip) | Download the original companion archive. |
| [Lean run guide](docs/lean-run.en.md) · [File and theorem index](docs/lean-files.md) | Installation, build, and verification steps, plus bilingual explanations and declaration links for each file. |

### Reading the research notes

Sections 1–5 introduce the known classifications and worked examples. Sections 38–46 trace the proof through a fixed simplex, successive replacement of the reference bodies, and an error bound independent of the number of facets. Sections 47–49 document the reduction with five classical geometric inputs. Sections 56–58 record the construction of the mixed area formula, the closed theorem in arbitrary dimensions, the prescribed-factor corollary, and the zero-mixed-volume counterexample.

The notes retain the assumptions and pending steps of earlier approaches. For the main statements, consult Theorem 1.1 and Corollary 6.1 of the paper and the companion verification log. The PDF typesets every formula, preserves the section and equation numbering, and includes a linked table of contents. [Open the PDF reading edition](docs/AF_取等条件研究笔记_阅读版.pdf) · [Download the original Markdown](https://raw.githubusercontent.com/Li-FengChen/alexandrov-fenchel-equality/1315c0887c232eaa75673398334dae7fe2f67855/docs/AF_%E5%8F%96%E7%AD%89%E6%9D%A1%E4%BB%B6%E7%A0%94%E7%A9%B6%E7%AC%94%E8%AE%B0.md) · [Lean verification log](AFLean/verification.txt)

## Main results

**Equality theorem (Theorem 1.1).** Suppose every reference body is full-dimensional and the nonempty compact convex sets $`K,L`$ satisfy $`Q(K,L)>0`$. The following are equivalent.

1. $`Q(K,L)^2=Q(K,K)Q(L,L)`$.
2. There are $`a>0`$ and $`v\in\mathbb R^n`$ such that for every test body $`Z`$, the identity $`h_K(u)-a h_L(u)=\langle v,u\rangle`$ holds at every direction $`u`$ in the support of $`S_{Z,\mathcal C}`$. The same pair $`(a,v)`$ works for all $`Z`$.
3. The support-function identity holds on the support of $`S_{B,\mathcal C}`$ for some $`a>0`$ and $`v`$ chosen for the unit ball alone.

In the equality case, the scaling factor is uniquely given by $`a=Q(K,L)/Q(L,L)`$.

**Prescribed-factor corollary (Corollary 6.1).** If $`S_{K,\mathcal C}=a S_{L,\mathcal C}`$ for a prescribed $`a\ge0`$, one translation vector $`v`$ gives the support-function identity with that same $`a`$ on the supports of all test measures. This includes $`Q(K,L)=0`$. At zero mixed volume, the ball–point example shows that AF equality alone can fail to imply the support-function identity.

## Proof and formalization

1. **Build the geometric model.** Lean defines mixed volume via finite differences of coordinate Lebesgue volume. It constructs mixed area measures from polytope facet formulas and induction on the dimension. [Mixed volume definition](AFLean/AFEquality/Geometry.lean#L53) · [Construction of mixed area measures](AFLean/AFEquality/AllFiniteAreas.lean#L76)
2. **Control the polytope error.** Approximate the input sets simultaneously by polytopes with common simple normal fans. Use a bound independent of the number of facets to replace the reference bodies one by one with a fixed inscribed simplex. Interpolation on the simplex facet normals gives the translation. [Common normal fan approximations](AFLean/AFEquality/TupleFanApproximation.lean#L68) · [Reference body replacement estimate](AFLean/AFEquality/AllFacetSteps.lean#L71)
3. **Pass to the limit.** Hausdorff convergence and weak convergence of the mixed area measures give a single support-function identity valid for every test body. [Common translation on all supports](AFLean/AFEquality/TerminalAxisPassage.lean#L27)

| Result | Lean entry point |
| --- | --- |
| Closed main theorem of type `AFEquality.PaperTheorem` | [`paper_unconditional`](AFLean/AFEquality/AllFiniteAreas.lean#L83) |
| Equality criterion for the Euclidean unit ball and its actual mixed area measure | [`loritz_positive_actual`](AFLean/AFEquality/EuclideanLoritz.lean#L23) |
| All-test-body statement, uniqueness of the scaling factor, and prescribed-factor corollary | [`ManuscriptTarget.lean`](AFLean/checks/ManuscriptTarget.lean) |
| Prescribed-factor result and counterexample at zero mixed volume | [`proportional_areas_common_translation`](AFLean/AFEquality/ProportionalAreas.lean#L12) · [`ball_point_zero_branch`](AFLean/AFEquality/EuclideanLoritz.lean#L39) |

## Local verification

The run guide covers installation, Windows, macOS and Linux commands, and how to check a single file or read a proof. The source index describes the theorems, definitions, and checks in each file. [Lean run guide](docs/lean-run.en.md) · [File and theorem index](docs/lean-files.md)

Clone the repository or use **Code → Download ZIP** on GitHub. Run the checks from the extracted `AFLean/` directory. The original project notes and verification log give the complete commands and recorded output. [Project notes in English](docs/lean-project-notes.en.md) · [Original Chinese notes](AFLean/README.md) · [Verification log](AFLean/verification.txt)

The project pins Lean 4.19.0 and mathlib v4.19.0. After installing elan, run the following commands in a shell with `sh`.

```sh
cd AFLean
lake exe cache get
sh verify.sh --full
lake build AFEquality.ProportionalAreas
lake env lean -DwarningAsError=true checks/ManuscriptTarget.lean
```

The bundled log records a successful full build, type checking of the main theorem, the manuscript checks, and kernel replay. The transitive axiom dependencies of the main theorem and the manuscript declarations are `propext`, `Classical.choice`, and `Quot.sound`. See the project notes for additional checks.

At upload, `ClosedEuclideanTarget.lean` and `ManuscriptTarget.lean` both passed in an existing build whose 192 Lean source files matched this repository byte for byte. Running `ReplayClosed.lean` also rechecked 1,287 theorem declarations across 160 project modules in the Lean kernel.
