# Lean project notes

[中文原文 / Original Chinese notes](../AFLean/README.md) · **English**

This is an English translation of the README in the original Lean archive. It retains the section and equation references of those notes, including reports on earlier proof routes. For the current arbitrary-dimensional result, see `paper_unconditional` and the bundled verification log. [Main theorem](../AFLean/AFEquality/AllFiniteAreas.lean#L83) · [Verification log](../AFLean/verification.txt)

In each dimension $`n\ge2`$, fix $`n-2`$ nonempty compact convex sets with nonempty interior. For $`V(K,L,\mathbf C)>0`$, equality in Alexandrov–Fenchel (AF) holds exactly when $`h_K-a h_L`$ agrees with a single linear function on the entire support of $`S(B,\mathbf C)`$ for some $`a>0`$. Here $`B`$ is the Euclidean unit ball.

- `AFEquality.paper_unconditional : AFEquality.PaperTheorem` is the closed main entry point.
- `AFEquality.loritz_positive_actual` uses the actual unit ball and mixed area measure. `euclideanMixedArea_spec` and `euclideanMixedArea_unique` characterize the measure by its integral formula against all compact convex test bodies.
- `AFEquality.proportional_areas_common_translation` proves that a prescribed ratio of the two measures gives a common translation on the entire support. Import `AFEquality.ProportionalAreas` separately.
- `AFEquality.ball_point_zero_branch` verifies the counterexample at zero mixed volume formed by a ball and a singleton. Full dimensionality is required of the reference bodies. Test bodies may be degenerate.
- `finite_area_next` derives the higher-dimensional area formula from the previous dimension. The planar base case and the geometric reduction to equality are both in the project.

## Verification

Install elan, extract the archive, and enter `AFLean`. The project pins Lean 4.19.0 and mathlib v4.19.0. Fetch the dependencies on first use.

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

`checks/ManuscriptTarget.lean` checks the all-test-body statement of Theorem 1.1, uniqueness of the scale, and the prescribed-factor version of Corollary 6.1.

The full verification script checks the exact declaration type and transitive axiom dependencies. The extra checks expand the arbitrary-dimensional theorem and the polarization formula in terms of Lebesgue volume, and verify the four-dimensional prescribed-factor conclusion. The replay command starts from the external dependency environment and asks the kernel to recheck the proof terms used by the main result, module by module. [Verification log](../AFLean/verification.txt)

## Correspondence between the proof and Lean declarations

This table records earlier entry points and their hypotheses. The final arbitrary-dimensional entry point and its scope appear above. Section, equation, and appendix labels in the table refer to the proof versions discussed by the original project notes.

| Location in the notes | Lean declarations | Coverage |
| --- | --- | --- |
| Lemma 2, (4) and (5) | `primitiveGram`, `formSchwarz`, `changeDirection`, `radical_of_normalized` | For a symmetric bilinear form on a real vector space, negative semidefiniteness on the primitive subspace gives a Gram bound, a pairing estimate, and the radical property for vectors of zero normalized energy. The positive-index hypothesis is verified for the mixed-volume form separately. |
| Lemma 4, (7) and (8) | `absDirichletEnergy` | The almost-everywhere chain rule for the gradient gives energy invariance. The proof text proves or cites the spherical Sobolev chain rule and the first-order integral representation of mixed volume. |
| (10), (14), and Appendix B | `bochner3`, `disc3_reference_pos`, `bochner4_integral` | Starts from polarization of the determinant of a three-by-three matrix to prove a simultaneous congruence normal form, a sum-of-squares formula, and positivity of the denominator. Applying these to an integrable matrix field gives an integrated bound with signed densities in ambient dimension four. |
| Lemma 5, (11)–(14) | `spectralTruncation`, `oneReplacement` | Proves a truncation bound for summable spectral weights. For two forms on the same real space, a positive primitive axis and the stipulated pairing, energy, and absolute-value identities give the forward and reverse bounds and iterable `StepData`. |
| Section 5 and Appendix A | `commonFit`, `WeakData.translatedLimit`, `estimateFromApproximation` | Weak convergence on fixed continuous tests and uniform approximation give convergence of the integrals when the translation varies. Finitely many replacements, the endpoint bound, coercivity, and compactness give a quantitative conclusion with explicit iteration constants. |
| Section 6 | `mixedQ_point`, `centroid_of_representation`, `pairFromFit`, `zeroOnSupport` | Translation invariance of Lebesgue volume gives zero mixed volume for a singleton, and the integral formula gives zero centroid. Compactness of the sphere gives integrability. A vanishing residual integral yields pointwise equality on the entire support. |
| Worked examples | `rect_equality_iff`, `fourDimensional_equality_iff` | The planar rectangle and four-dimensional box examples use the same `mixedQ` as the main development. The four-dimensional family is $`[0,t]\times[0,1]^3`$. The deficit is $`(a-b)^2/16`$ when the comparison parameters $`a,b`$ and reference parameters $`c,d`$ are nonnegative. |
| Measure limits in Appendix C | `ae_on_support`, `closedSupport_of_weak`, `TestMeasure.of_smooth_summands` | To construct a `TestMeasure` for a nonsmooth test body, use a decomposition of a positive multiple of the ball measure into positive measures for smooth tests, weak convergence, and mixed-volume continuity. Support inclusion and the integral formula follow, and the multiples may be unbounded. |
| Translation bound in (16) and Appendix C | `segment_support`, `integral_abs_dot`, `WeakData.coercive_of_segment_lower` | Constructs a segment whose support function is the absolute value of a dot product. A lower bound on its mixed volume and weak convergence yield a coercivity bound common to the approximants. The projection formula for the exact coefficient is given in the paper proof. |

## Four-dimensional differential operator on actual convex bodies

In `EuclideanModel.lean`, `euclideanBall` is the actual unit ball in the coordinate model used by `mixedQ`. `sphereArea` transfers mathlib's spherical area measure from the polar decomposition to the unit-normal type `Dir`. Its total mass is $`n`$ times the volume of the open unit ball. `SphereOperator4.lean` gives three orthonormal tangent vectors on $`S^3`$ and proves that they and the normal determine any vector. Evaluating the second Fréchet derivative of the ambient support function on these vectors gives the matrix $`M_F`$, the restricted Hessian of the homogeneous extension used in Section 2 of Shenfeld and van Handel. [Mixed volumes and the Bochner method](https://arxiv.org/abs/1811.08710)

`SmoothPair4` takes two actual convex bodies. Their ambient support functions are $`C^2`$ at every point of the sphere, their tangent Hessians are positive definite, and the first reference contains the unit ball. Set $`r=h_R`$ and $`D_0=D(M_r,M_r,M_h)`$. The differential expression and weighted measure are

```math
\mathcal A F = r\,D(M_F,M_r,M_h)/D_0,\qquad d\mu = D_0\,d\omega/(4r).
```

One can use `sphereArea 4` for $`d\omega`$.

| Lean declarations | Result |
| --- | --- |
| `tangentHessian_unitBall`, `ballOperator_trace` | The support function of the unit ball is the Euclidean norm, and its tangent Hessian is the identity. With both references equal to the unit ball, the operator is one third of the tangent Hessian trace. |
| `sphereOperator_reference`, `sphereOperator_linear`, `SmoothPair4.operator_linear_combination` | The reference function satisfies $`\mathcal A r=r`$. Linear functions satisfy $`\mathcal A\ell=0`$. The differential expression is linear on all $`C^2`$ test functions. |
| `symbol_from_quadratic`, `SmoothPair4.uniform_ellipticity` | A quadratic function with zero value and first derivative at the given point computes the principal symbol there. For a fixed smooth reference pair the symbol has a positive lower bound and a finite upper bound on all unit tangent covectors. The constants depend on the pair. |
| `SmoothPair4.weighted_pairing`, `SmoothPair4.operatorL2`, `SmoothPair4.canonical_energy` | Constructs the image in $`L^2(\mu)`$, verifies $`\int f\mathcal A G\,d\mu=\tfrac14\int f D(M_G,M_r,M_h)\,d\omega`$, and proves the curvature-density integral inequality (14). Compactness of the sphere and $`C^2`$ regularity give integrability. |

## Four-dimensional volume and curvature integrals

Let $`h_K`$ be the ambient support function of a nonempty compact convex set $`K`$ in dimension four, and let $`H_K`$ be its tangent Hessian. The support function need only be $`C^2`$ at unit directions for the verified formula

```math
4\mathrm{vol}_4(K)=\int_{S^3}h_K\det H_K\,d\omega.
```

| Lean declarations | Result |
| --- | --- |
| `tangentHessian_support_posSemidef`, `supportGradient_range` | The tangent Hessian is positive semidefinite at every $`C^2`$ unit direction. For a body with interior and a support function differentiable in all unit directions, the support-gradient image covers the boundary. |
| `supportCone_jacobian_ray`, `integrate_rays4` | The Jacobian of $`F_K(ru)=r\nabla h_K(u)`$ is $`h_K(u)\det H_K(u)`$. Radial integration on the four-dimensional unit ball contributes $`1/4`$. |
| `parallel_volume_arbitrary_origin`, `realVolume_support_det` | Apply change of variables after adding a ball of positive radius, remove the origin restriction by translation, then let the radius tend to zero. The resulting one-body formula admits degenerate curvature and bodies without interior. |
| `C2Body4.actual_mixedQ_symmetrized` | Let $`T(A,B,C,D)=\int h_A D_3(H_B,H_C,H_D)\,d\omega`$. The four cyclic choices of the support-function position sum to $`16V_4(A,B,C,D)`$. |
| `C2Body4.curvature_centroid`, `C2Body4.mixedQ_add_smooth` | The mixed curvature density of three $`C^2`$ support functions has zero centroid. The same formula yields Minkowski additivity in the smooth test body. |
| `C2Body4.volume_ray_derivative`, `C2Body4.curvature_iff_geometric_first_variation` | The one-body formula and polarization give $`\frac{d}{dt}\big\vert_{0+}\mathrm{vol}_4(K+tX)=4V_4(X,K,K,K)`$. For $`C^2`$ support functions, identifying this derivative with $`\int h_X\det H_K\,d\omega`$ is equivalent to $`4V_4(A,B,C,D)=T(A,B,C,D)`$ for all four bodies. `geometric_first_variation` and `actual_mixedQ_curvature` prove the two statements. |

The precise statements are in `SmoothSupport4.lean`, `OrdinaryVolume4.lean`, `MixedCurvature4.lean`, and `VolumeVariation4.lean`. The final single-term four-body formula and its pairing are in `FirstVariation4.lean`, `ActualPairing4.lean`, and `SmoothDensity4.lean`.

## Nonsmooth limits

`realVolume_continuous` uses separation to show that interior points remain in sufficiently close Hausdorff approximants. Exterior points are also stable, and the boundary of a convex set has Lebesgue measure zero. Local uniform boundedness and dominated convergence give volume continuity, including for a limit without interior. `mixedQ_continuous` then uses Hausdorff estimates for Minkowski addition and finite differences of volume to give joint continuity of mixed volumes.

`virtualSupports_dense` obtains maxima using the support function of the closed convex hull and applies lattice Stone–Weierstrass to show that support-function differences are uniformly dense in continuous functions on the sphere. This yields uniqueness of the integral representation in `representsArea_unique`. Given finite positive representing measures for approximants, `existsUnique_area_of_hausdorff` uses Riesz representation to construct the unique measure for the limit body. `mixedArea_weak_of_hausdorff` gives weak convergence of the original sequence. `WeakData.of_hausdorff_bodies` derives uniform convergence of support-function differences from Hausdorff convergence of the input bodies and supplies `WeakData` for the limit lemma.

## Four-dimensional mixed area and the resolvent equation

| Declarations | Coverage |
| --- | --- |
| `relative_radial_volume4`, `C2Body4.firstVariation_upper` | Uses the Minkowski gauge for the upper integration limit in each direction and derives a one-sided bound on first variation of volume. |
| `C2Body4.actual_mixedQ_curvature`, `C2Body4.geometric_first_variation`, `SmoothPair4.actual_smooth_pairing` | Uses Minkowski summands and cubic finite differences to eliminate the discrepancy in the variation and prove $`4V(A,B,C,D)=\int h_A D_3(H_B,H_C,H_D)`$ and the operator pairing. |
| `outer_approximation4` | Constructs $`K\subset T_j\subset K+\epsilon_j B`$ with $`\epsilon_j\to0`$. The approximants' support functions are smooth of every order at unit directions and have positive-definite tangential Hessians. |
| `existsUnique_mixedArea4`, `mixedArea_on_ball_support4`, `equality_of_fit4` | Constructs the unique mixed area measure for arbitrary compact convex bodies in dimension four, shows it is carried by the ball measure's support, and derives AF equality from a common translation on the support. |
| `ground_state_integrand`, `smooth_shift_surjective` | Verifies cancellation by the product rule. Lax–Milgram gives surjectivity on the smooth space from a bounded coercive form, the smooth test pairing, and regularity of weak solutions. |
| `resolvent_decomposition`, `resolventReplacement`, `normalized_axis_bounds` | The exact resolvent energy decomposition gives (13). Under the stipulated form and absolute-value hypotheses, (11) and (12) hold for the same function and all translations. |
| `loritz4_of_approximation` | Connects the actual measure to the two-way criterion. The necessity direction assumes approximation data with zero initial energy. |

## Smooth approximation of the absolute value

For a smooth spherical function $`w`$, set $`p=(w^2+\varepsilon^2)^{1/2}`$. In dimension four, `roundedAbs4_hessian` computes the two Fréchet derivatives of the homogeneous extension and gives $`pH_p-wH_w=\varepsilon^2I+(\varepsilon^2/p^2)\nabla w\otimes\nabla w`$. `SmoothPair4.rounded_abs_energy` uses this identity to prove $`q(p,p)\ge q(w,w)`$ for the actual operator. Assuming Schwarz for smooth positively one-homogeneous tests, `SmoothPair4.absolute_moment_from_homogeneous` passes to the limit for the actual mixed area measure and proves (E1) in Appendix E. `SmoothPair4.virtual_signed_bochner` expresses the signed Bochner inequality for differences of smooth support functions as a comparison of actual operator pairings before and after replacement. `replacement_from_smooth_moments` derives forward and reverse bounds for the same $`g`$ from resolvent solvability and two smooth moment bounds. This route can use quadratic forms on smooth functions throughout.

## Nonsmooth limits in dimension four and at most five spherical caps

Any fixed positive upper bound on the radius is allowed. Use the continuous weight $`w_{p,r}(u)=\max(0,r-d(u,p))`$ with centers in the support of the actual mixed area measure. The following declarations can be imported from the main module.

| Lean declarations | Coverage |
| --- | --- |
| `nearby_translation_bound4`, `common_fit_limit4`, `fit_unique4` | With full-dimensional limiting references, if the integral error along a Hausdorff approximation tends to zero, the whole sequence of translations converges and the translation on the limiting support is unique. |
| `no_fit_iff_five4`, `no_fit_iff_five_caps4` | Linear relations of at most five terms can detect whether a common translation exists, using either point values or weighted integrals over spherical caps. |
| `five_caps_error_bound4`, `proportional_obstruction4` | A normalized incompatibility gives a lower bound on the error of every translation. A counterexample with proportional measures would force the defect to vanish along each approximating sequence while the fit error eventually stays above a common positive bound. |
| `fit_of_local_smooth_modulus4` | A locally uniform error bound for four smooth positive-curvature bodies implies a common translation for proportional measures. The bound is an explicit hypothesis. |

## Repeated reference bodies as the endpoint of four-dimensional replacement

Appendix G connects the one-step correction for $`V(\cdot,\cdot,C,D)`$ to $`V(\cdot,\cdot,D,D)`$. `repeated_endpoint_moment` proves scalar bound (G1) from the weighted spectral gap in Shenfeld and van Handel's Lemma 6.7, weighted Cauchy–Schwarz, and (E1). The repeated-reference spectral gap had yet to be instantiated in this proof route. The next section describes the finite spectral correction for the original operator.

## First four-dimensional replacement and joint energy

`AFEquality.SmoothPair4.first_filtered_replacement` uses the actual weighted measure, curvature operator, and differences of smooth convex support functions on the sphere. Given a complete orthogonal eigenbasis, the eigenvalue signs, and smooth representatives and diagonal pairings for a finite spectral window, it constructs one correction function and proves (H1) and (H2). The references change from $`(C,D)`$ to $`(D,D)`$ with remainder coefficient $`1/M`$. These elliptic spectral hypotheses appear in the declaration. (H3) in Appendix H also uses (E1) and (G1).

The earlier `absolute_moment_from_smooth` interface assumes Schwarz for all smooth ambient functions. `ambient_schwarz_counterexample` uses the unit ball and $`F(x)=2\|x\|_2-1`$ to show that this hypothesis fails. Spherical tests use positively one-homogeneous extensions. `absolute_moment_from_homogeneous` proves that regularization preserves homogeneity. `absolute_moment_from_rounded` needs Schwarz only along the regularization family. `absolute_moment_of_spectral_basis` gives Schwarz along any positive axis and proves (E1) from a complete spectral basis, diagonalization, and sign conditions on the homogeneous domain. `diagonal_on_virtual` restricts the same diagonal pairings to the space in (H1).

## Finite-dimensional replacement with a fixed simplex

Appendix I sketches a polytope approximation proof for arbitrary full-dimensional reference tuples. `hull_orthogonality` proves orthogonality of positive and negative parts in any dimension by inclusion–exclusion of Lebesgue volume. `areaFamily.absolute_moment_of_AF` derives a nonsmooth absolute-moment bound for actual support-function differences from ordinary AF and the standard integral representation. Its four-dimensional version `nonsmooth_abs_moment4` has measure existence already available. `areaFamily.zero_of_full_axis` shows that the entire local form vanishes if the diagonal mass of a full-dimensional test axis is zero. `facet_rows_descend`, `facet_signed_comparison`, `finite_replacement_resolvent`, and `simplex_facet_fit` treat zero rows and columns, sums of facet estimates, joint energy for the finite equation, and simplex facet coordinates, respectively. At this stage in the notes the link between actual polytope facet operators, common fans, and the local theorems was still conditional.

## Zero-weight facets and actual exposed faces

`fan_support_realization` builds a linear map from arbitrary facet coordinates to actual support-function differences using vertices and incident normals of a simple complete fan. `fan_realizes_compatible_bodies` recovers translations and polytopes with coarser fans on the sphere. `virtual_face_map` gives the unique linear extension of taking an exposed face and projecting it for arbitrary bodies in any dimension. `faceRestriction_unique` proves uniqueness. Given two facet sum formulas, ordinary AF, and mixed area representation, `exposed_facet_step` gives signed bounds and error estimates for the same correction on all facets, with exact agreement with the original function at zero weight. `facet_iteration_common_translation` gives a common translation from forward and reverse step estimates and the endpoint, with explicit dependence on the number of replacements. `classical_face_formula_step` derives two facet identities for virtual support functions and one replacement step from a classical formula on actual polytopes. The implementation realizes polytope generators from explicit vertices and uses finite differences of Lebesgue volume to interchange test and reference slots. Section 39 of the research notes lists the full hypotheses.

## Four continuous mixed volumes and uniform constants

`polytope_forward_reverse` uses the same correction for signed polytope estimates, change of axis, and absolute-moment error. `intrinsic_geometric_step` gives constant 9 for normalized energy and uses the ratio of the original and replacement masses at $`T`$ to control the reverse error. `telescoping_facet_fit` cancels the intermediate ratios, leaving the ratio of the first and last masses. Section 40 of the research notes gives the two-step constants in dimension four and the test measures to which they apply.

## Common fans and a simplex endpoint in dimension four

The proof chain can be traced backward from `loritz4_of_recentered_fan`. It derives the equivalence from positive mixed volume, full-dimensional references, ordinary AF, a fixed endpoint, and convergent common facet data. `commonFacetData4_of_vertices` constructs the shared interpolation map for both steps from vertices, facet normals, and actual facet formulas. `facetTerminal4_of_face_formula` constructs the endpoint from the classical formula for the five facets of a simplex. `generic_facet_perturbation` verifies independence and incidence under perturbation of finitely many halfspaces. `two_facet_steps4` and `fixed_axis_radical_limit4` give the mass-ratio estimate with factor 476 and the limit for the ball test measure, respectively. This route takes ordinary AF, the classical facet formula, and a full sequence of common facet data for each input as hypotheses. Sections 41 and 42 of the research notes give the geometric realization and references. Section 43 uses `fixed_simplex_all_supports` to obtain a common translation on all limiting supports in arbitrary dimensions, using the fixed simplex facet formula, containment, and approximation error for that test body. `referencewise_mono` and `common_simplex_segment_lower` supply the required segment lower bound.

## Relative proof for positive mixed volume in dimension four

The check entry point is `AFEquality.loritz4_of_AF_area_and_face_sum` in `AFEquality/FacetDirections4.lean`. For any two references with interior and positive mixed volume, it equates AF equality with a common translation on the mixed area measure support after scaling. Its four classical hypotheses are ordinary AF in dimensions three and four, the three-dimensional mixed area integral representation, and the four-dimensional polytope facet formula. The code constructs the common fan, approximants preserving a fixed simplex, the five-facet endpoint, and coverage by facet normals. Sections 44 and 45 of the research notes give the proof and its source references. `sh verify.sh` checks the relative theorem and its axiom dependencies. At this earlier stage, the all-dimensional closed target of `sh verify.sh --full` was still pending.

## Main entry points for arbitrary dimensions

Section 50 of the research notes and `AFEquality/FiniteEuclideanInputs.lean` give an entry point with two inputs. Their original definitions are in that file. The facet formula there tests against finite convex hulls. The code uses continuity to extend this to arbitrary tests.

| Derived result | Lean declaration |
| --- | --- |
| Positive mixed area representations in arbitrary dimensions | `all_area_of_polytope_faces` |
| Planar polygon area measures supported on edge normals | `polygonNormals_of_area` |
| Support inclusion in the ball measure for every test body | `area_support_subset_ball` |
| Ordinary planar AF from spatial AF using a vertical unit segment | `planar_AF_of_spatial` |

The five-input version in Section 48 records an earlier reduction. `AFEquality.paper_of_AF_and_area_formulas` concludes `PaperTheorem`. It assumes ordinary AF, the mixed area integral representation, the polytope facet formula, support on edge normals in the plane, and support inclusion for the ball test. `AFEquality.loritz_necessity_of_AF_area_facets` gives necessity for $`n\ge3`$ using the first three inputs. The positivity assumption $`Q(K,L)>0`$ gives the required self-mixed-volume positivity for full-dimensional bodies in the given and adjacent lower dimensions. The declarations and proofs are in `AFEquality/DiagonalPropagation.lean`. Section 48 gives the paper proof.

`AFEquality.paper_of_classical_inputs : ClassicalEuclideanInputs → PaperTheorem` covers $`n\ge2`$, reference tuples with interior, and positive mixed volume. Its six hypotheses in `AFEquality/ClassicalReduction.lean` are mixed area representation, ordinary AF, positivity of self-mixed volume, the polytope facet formula, support on edge normals for planar polygons, and support inclusion for the ball measure. Section 47 records the quantifiers and references. `loritz_of_classical_formulas` in `PolytopeEquality.lean` gives the equivalence for $`n\ge3`$. `loritz_all_test_supports` in `EuclideanEquality.lean` gives a translation shared by all test bodies.

`TupleFanApproximation.lean` constructs common-fan approximants. `CoordinateSimplex.lean` constructs an arbitrarily small simplex endpoint from coordinate halfspaces. The estimates in `AllFacetSteps.lean` depend only on the number of references, and `AllFacetLimits.lean` passes the single translation to the limit. `sh verify.sh` checks the relative theorems and audits their declarations. The earlier reduction still required a separate construction of `ClassicalEuclideanInputs` or another proof of the full closed theorem for `sh verify.sh --full`. The current closed entry point appears at the top of these notes.

## Scope of the earlier smooth route

For smooth positive-curvature references, the resolvent equation was reduced to form representation on the actual spherical $`H^1`$ space and smooth elliptic regularity. The Appendix E route still needed the actual smooth operator's solution or spectral projections, then a uniform estimate on approximants obtained by combining smooth Schwarz, one replacement, and the spherical-harmonic endpoint. The proven nonsmooth limit theorem would then apply. Unconditional four-dimensional sufficiency is available in `equality_of_fit4` and the two-way reduction in `loritz4_of_approximation`.

The implementation uses the product topology on the coordinate space $`\mathbb R^{\mathrm{Fin}\,n}`$ and the Euclidean sphere defined by the dot product. Translation errors in this model are bounded by $`n\|v-w\|_\infty`$. The paper uses the equivalent Euclidean norm. The code defines $`Q`$ by Minkowski finite differences of Lebesgue volume divided by $`n!`$. The measure needed for the mixed-volume integral representation is constructed separately.
