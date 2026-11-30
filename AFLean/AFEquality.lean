import AFEquality.EuclideanLoritz
import AFEquality.FacetVariationMeasure
import AFEquality.FacetAreaBalance
import AFEquality.PolarizationNormalization
import AFEquality.SpatialEquality
import AFEquality.FiniteEuclideanInputs
import AFEquality.DiagonalPropagation
import AFEquality.Reduction
import AFEquality.Rectangles
import AFEquality.FourDimensional
import AFEquality.SmoothStep
import AFEquality.CurvaturePositive
import AFEquality.TestSupport
import AFEquality.SegmentBound
import AFEquality.BodyApproximation
import AFEquality.VolumeVariation4
import AFEquality.WeakResolvent
import AFEquality.SignedBochner4
import AFEquality.MomentReplacement
import AFEquality.LoritzCriterion4
import AFEquality.OuterApproximation4
import AFEquality.CapObstruction4
import AFEquality.RepeatedEndpoint4
import AFEquality.FilteredReplacement4
import AFEquality.AmbientTest4
import AFEquality.SpectralMoment4
import AFEquality.VirtualMoment
import AFEquality.SimplexReplacement
import AFEquality.IntrinsicGeometry
import AFEquality.FacetIteration

import AFEquality.VertexCriterion4
import AFEquality.FacetDirections4
import AFEquality.SimplexSegmentBound

#print axioms AFEquality.lorentzSchwarz
#print axioms AFEquality.spectralTruncation
#print axioms AFEquality.integratedBochner
#print axioms AFEquality.absDirichletEnergy
#print axioms AFEquality.replacementEstimates
#print axioms AFEquality.commonFit
#print axioms AFEquality.movingIntegral
#print axioms AFEquality.liftSmoothChain
#print axioms AFEquality.supportFn_continuous
#print axioms AFEquality.fit_of_zero_integral
#print axioms AFEquality.conditionalEquality
#print axioms AFEquality.rect_equality_iff
#print axioms AFEquality.paper_of_realization
#print axioms AFEquality.fourDimensional_equality_iff
#check AFEquality.PaperTheorem
#check AFEquality.conditionalEquality

#print axioms AFEquality.formSchwarz
#print axioms AFEquality.radical_of_normalized
#print axioms AFEquality.oneReplacement
#print axioms AFEquality.mixedQ_point
#print axioms AFEquality.centroid_of_representation
#print axioms AFEquality.WeakData.translatedLimit
#print axioms AFEquality.estimateFromApproximation
#print axioms AFEquality.bochner3
#print axioms AFEquality.bochner4_integral
#check AFEquality.paper_of_realization
#check AFEquality.bochner3

#print axioms AFEquality.closedSupport_of_weak
#print axioms AFEquality.TestMeasure.of_smooth_summands
#print axioms AFEquality.integral_abs_dot
#print axioms AFEquality.WeakData.coercive_of_segment_lower

#print axioms AFEquality.realVolume_continuous
#print axioms AFEquality.mixedQ_continuous
#print axioms AFEquality.virtualSupports_dense
#print axioms AFEquality.representsArea_unique
#print axioms AFEquality.mixedArea_weak_of_hausdorff
#print axioms AFEquality.existsUnique_area_of_hausdorff
#print axioms AFEquality.testMeasure_of_approximating_summands
#print axioms AFEquality.WeakData.of_hausdorff_bodies
#print axioms AFEquality.frame_decomposition
#print axioms AFEquality.sphereOperator_reference
#print axioms AFEquality.sphereOperator_linear
#print axioms AFEquality.sphereOperator_bochner

#print axioms AFEquality.euclideanBall_isUnit
#print axioms AFEquality.sphereArea_mass
#print axioms AFEquality.tangentHessian_unitBall
#print axioms AFEquality.SmoothPair4.operator_linear_combination
#print axioms AFEquality.SmoothPair4.weighted_pairing
#print axioms AFEquality.SmoothPair4.operatorL2
#print axioms AFEquality.SmoothPair4.canonical_energy
#print axioms AFEquality.disc3_rankOne_pos
#print axioms AFEquality.SmoothPair4.uniform_ellipticity
#print axioms AFEquality.symbol_from_quadratic
#print axioms AFEquality.ballOperator_trace
#check AFEquality.SmoothPair4.uniform_ellipticity
#check AFEquality.SmoothPair4.canonical_energy

#print axioms AFEquality.disc3_nonneg_of_semidefinite
#print axioms AFEquality.SmoothPair4.curvatureMeasure_represents_iff
#print axioms AFEquality.SmoothPair4.pairing_eq_mixedQ

#print axioms AFEquality.support_derivative_at_contact
#print axioms AFEquality.tangentHessian_support_posSemidef
#print axioms AFEquality.SmoothPair4.finite_curvatureMeasure
#print axioms AFEquality.SmoothPair4.curvature_representation_iff
#print axioms AFEquality.supportGradient_range
#print axioms AFEquality.supportCone_jacobian_ray
#print axioms AFEquality.supportCone_image
#print axioms AFEquality.integrate_rays4
#print axioms AFEquality.realVolume_support_det_of_inj
#print axioms AFEquality.parallel_gradient_injective
#print axioms AFEquality.parallel_volume_arbitrary_origin
#print axioms AFEquality.realVolume_support_det
#print axioms AFEquality.C2Body4.actual_mixedQ_symmetrized
#print axioms AFEquality.C2Body4.curvature_centroid
#print axioms AFEquality.C2Body4.mixedQ_add_smooth
#print axioms AFEquality.C2Body4.mixedQ_of_first_variation
#check AFEquality.realVolume_support_det
#check AFEquality.C2Body4.actual_mixedQ_symmetrized
#check AFEquality.C2Body4.mixedQ_of_first_variation

#print axioms AFEquality.C2Body4.volume_ray_derivative
#print axioms AFEquality.C2Body4.curvature_iff_geometric_first_variation
#check AFEquality.C2Body4.curvature_iff_geometric_first_variation

#print axioms AFEquality.relative_radial_volume4
#print axioms AFEquality.C2Body4.firstVariation_upper
#print axioms AFEquality.C2Body4.actual_mixedQ_curvature
#print axioms AFEquality.C2Body4.geometric_first_variation
#print axioms AFEquality.SmoothPair4.actual_smooth_pairing
#print axioms AFEquality.roundedHull4_support
#print axioms AFEquality.exists_all_orders_hausdorff4
#print axioms AFEquality.outer_approximation4
#print axioms AFEquality.SmoothPair4.actual_curvatureMeasure
#print axioms AFEquality.disc3_nonneg_psd
#print axioms AFEquality.existsUnique_mixedArea4
#print axioms AFEquality.C2Body4.density_dominated
#print axioms AFEquality.mixedArea_on_ball_support4
#print axioms AFEquality.loritz_sufficiency4
#print axioms AFEquality.resolvent_decomposition
#print axioms AFEquality.resolventReplacement
#print axioms AFEquality.normalized_axis_bounds
#print axioms AFEquality.ground_state_integrand
#print axioms AFEquality.smooth_shift_surjective
#check AFEquality.loritz_sufficiency4
#check AFEquality.smooth_shift_surjective

#print axioms AFEquality.actualMixedArea4_represents
#print axioms AFEquality.equality_of_fit4
#print axioms AFEquality.loritz4_of_approximation
#check AFEquality.equality_of_fit4

#print axioms AFEquality.roundedAbs4_smooth
#print axioms AFEquality.roundedAbs4_bounds
#print axioms AFEquality.roundedAbs4_hessian
#print axioms AFEquality.roundedAbs4_density
#print axioms AFEquality.SmoothPair4.rounded_abs_energy
#print axioms AFEquality.roundedAbs4_test_limit
#print axioms AFEquality.smooth_abs_moment_bound
#print axioms AFEquality.SmoothPair4.rounded_pair_limit
#print axioms AFEquality.SmoothPair4.absolute_moment_from_smooth
#print axioms AFEquality.reverse_from_smooth_moments
#print axioms AFEquality.replacement_from_smooth_moments
#check AFEquality.SmoothPair4.absolute_moment_from_smooth

#print axioms AFEquality.SmoothPair4.virtual_signed_bochner
#check AFEquality.SmoothPair4.virtual_signed_bochner

#print axioms AFEquality.sphereArea_open_pos4
#print axioms AFEquality.translationMoment4_continuous
#print axioms AFEquality.translationMoment4_pos
#print axioms AFEquality.translationMoment4_smul
#print axioms AFEquality.sphere_uniform_translation4
#print axioms AFEquality.mixedQ_swap_pairs4
#print axioms AFEquality.mixedQ_first_mono4
#print axioms AFEquality.mixedQ_references_mono4
#print axioms AFEquality.ball_triple_area4
#print axioms AFEquality.mixedQ_homothet4
#print axioms AFEquality.contains_homothetic_ball4
#print axioms AFEquality.mixedArea_translation_lower4
#print axioms AFEquality.uniform_reference_translations4
#print axioms AFEquality.stable_core4
#print axioms AFEquality.nearby_translation_bound4
#print axioms AFEquality.fitError4_nonneg
#print axioms AFEquality.fitError4_eq_zero_iff
#print axioms AFEquality.fitError4_tendsto
#print axioms AFEquality.fitError4_gap
#print axioms AFEquality.common_fit_limit4
#print axioms AFEquality.common_fit_iff_approx4
#print axioms AFEquality.radicalDefect4_continuous
#print axioms AFEquality.radical_of_proportional_measures4
#print axioms AFEquality.radicalDefect4_eq_zero
#print axioms AFEquality.fit_of_local_smooth_modulus4
#print axioms AFEquality.no_fit_iff_five4
#print axioms AFEquality.support_no_fit_iff_five4
#print axioms AFEquality.capWeight4_continuous
#print axioms AFEquality.cap_integrals_detect4
#print axioms AFEquality.capValue4_linear
#print axioms AFEquality.no_fit_iff_five_caps4
#print axioms AFEquality.fitError_floor4
#print axioms AFEquality.five_caps_error_bound4
#print axioms AFEquality.proportional_obstruction4
#print axioms AFEquality.fit_unique4
#check AFEquality.proportional_obstruction4
#check AFEquality.fit_of_local_smooth_modulus4

#print axioms AFEquality.repeated_endpoint_moment

#print axioms AFEquality.spectral_window_on_tests
#print axioms AFEquality.SmoothPair4.nested_signed_bochner
#print axioms AFEquality.SmoothPair4.repeated_signed_bochner
#print axioms AFEquality.SmoothPair4.actual_test_inner
#print axioms AFEquality.SmoothPair4.actual_operator_norm
#print axioms AFEquality.SmoothPair4.first_filtered_replacement
#print axioms AFEquality.SmoothPair4.rounded_homogeneous
#print axioms AFEquality.SmoothPair4.absolute_moment_from_rounded
#print axioms AFEquality.SmoothPair4.absolute_moment_from_homogeneous
#print axioms AFEquality.SmoothPair4.ambient_schwarz_counterexample
#print axioms AFEquality.SmoothPair4.diagonal_on_virtual
#print axioms AFEquality.SmoothPair4.absolute_moment_of_spectral_basis

#print axioms AFEquality.hull_volume_valuation
#print axioms AFEquality.hull_orthogonality
#print axioms AFEquality.areaFamily.form_body_body
#print axioms AFEquality.areaFamily.abs_diagonal
#print axioms AFEquality.areaFamily.primitive_of_AF
#print axioms AFEquality.areaFamily.absolute_moment_of_AF
#print axioms AFEquality.nonsmooth_abs_moment4
#print axioms AFEquality.finite_replacement_resolvent
#print axioms AFEquality.simplex_facet_fit
#print axioms AFEquality.areaFamily.zero_of_full_axis
#print axioms AFEquality.facet_rows_descend
#print axioms AFEquality.facet_signed_comparison
#print axioms AFEquality.resolvent_joint_decomposition

#print axioms AFEquality.resolvent_joint_equation
#print axioms AFEquality.finite_resolvent_equation
#print axioms AFEquality.facet_correction_with_null_rows
#print axioms AFEquality.fan_support_realization
#print axioms AFEquality.mixed_facet_replacement
#print axioms AFEquality.facet_iteration_common_translation
#print axioms AFEquality.fan_realizes_compatible_bodies
#print axioms AFEquality.virtual_face_map
#print axioms AFEquality.faceRestriction_body
#print axioms AFEquality.faceRestriction_unique
#print axioms AFEquality.exposed_facet_step
#print axioms AFEquality.fan_difference_of_compatible_heights
#print axioms AFEquality.fan_body_generators
#print axioms AFEquality.mixedQ_swap_first_reference
#print axioms AFEquality.virtual_formulas_from_polytope_formula
#print axioms AFEquality.classical_face_formula_step
#print axioms AFEquality.areaFamily.atomic_abs_axis_bound
#print axioms AFEquality.areaFamily.diagonal_sub_point
#print axioms AFEquality.areaFamily.absolute_moment_triangle
#print axioms AFEquality.virtual_moment_swap
#print axioms AFEquality.facet_forward_energy
#print axioms AFEquality.facet_reverse_absolute_moment
#print axioms AFEquality.facet_interpolation_unique
#print axioms AFEquality.polytope_forward_reverse
#print axioms AFEquality.intrinsic_replacement_bounds
#print axioms AFEquality.four_mass_replacement
#print axioms AFEquality.intrinsic_geometric_step
#print axioms AFEquality.telescoping_facet_fit
#print axioms AFEquality.basis_plus_one_fit
#print axioms AFEquality.simplex_terminal_moment
#print axioms AFEquality.simplex_terminal_energy
#print axioms AFEquality.axisFit4_eq_moment
#print axioms AFEquality.tuple_form_diagonal4
#print axioms AFEquality.axisFit4_change
#print axioms AFEquality.fixed_axis_radical_limit4
#print axioms AFEquality.fixed_axis_quantitative_limit4
#print axioms AFEquality.FacetInputs4.step
#print axioms AFEquality.two_facet_steps4
#print axioms AFEquality.CommonFacetData4.estimate
#print axioms AFEquality.common_fan_radical_fit4
#print axioms AFEquality.loritz4_of_common_fan_data
#print axioms AFEquality.actual_area_of_facet_formula4
#print axioms AFEquality.actual_support_of_facet_formula4
#print axioms AFEquality.facetTerminal4_of_face_formula
#print axioms AFEquality.nearby_active_witness
#print axioms AFEquality.generic_facet_perturbation
#print axioms AFEquality.commonFacetData4_of_vertices
#print axioms AFEquality.mixedQ_translate_refs4
#print axioms AFEquality.actual_area_translate_refs4
#print axioms AFEquality.loritz4_of_recentered_fan
#print axioms AFEquality.areaFamily.zero_at_all_axes
#print axioms AFEquality.fixed_terminal_all_supports
#print axioms AFEquality.mixedQ_swap_slot
#print axioms AFEquality.referencewise_mono
#print axioms AFEquality.basis_absolute_lower
#print axioms AFEquality.common_simplex_segment_lower
#print axioms AFEquality.fixed_simplex_all_supports
#print axioms AFEquality.coordinates_of_linear
#print axioms AFEquality.eventually_feasible_direction
#print axioms AFEquality.maximizing_normal_cone
#print axioms AFEquality.facet_cover_of_descriptions
#print axioms AFEquality.active_normals_span
#print axioms AFEquality.finite_halfspace_extremes
#print axioms AFEquality.halfspace_vertices_exist
#print axioms AFEquality.commonFacetData4_from_halfspaces
#print axioms AFEquality.simple_refinement_of_halfspaces
#print axioms AFEquality.on_fan_of_incident_points
#print axioms AFEquality.common_fan_for_summands
#print axioms AFEquality.reference_fan_heights
#print axioms AFEquality.thickened_reference_on_fan
#print axioms AFEquality.facet_chart_interior
#print axioms AFEquality.thickened_facet_interior
#print axioms AFEquality.facetProjection_lift4
#print axioms AFEquality.facetLift_tangent4
#print axioms AFEquality.facetLift_projection4
#print axioms AFEquality.facetLift_isometric4
#print axioms AFEquality.simultaneous_refining_charts4
#print axioms AFEquality.common_data_of_sum_description4
#print axioms AFEquality.common_fan_sequence_of_sums4
#print axioms AFEquality.loritz4_of_sum_descriptions
#print axioms AFEquality.FiniteHull.add
#print axioms AFEquality.finite_hull_net
#print axioms AFEquality.sum_description_of_finite_hulls4
#print axioms AFEquality.inner_sum_sequence4
#print axioms AFEquality.loritz4_of_classical_facet_inputs
#print axioms AFEquality.diagonal_positive4
#print axioms AFEquality.five_facet_terminal_in4
#print axioms AFEquality.loritz4_of_classical_formulas
#print axioms AFEquality.polar_hull
#print axioms AFEquality.finite_polar_rows
#print axioms AFEquality.bipolar_body
#print axioms AFEquality.compact_polar_of_interior
#print axioms AFEquality.finite_polar_hull
#print axioms AFEquality.finite_hull_halfspaces
#print axioms AFEquality.irredundant_finite_hull
#print axioms AFEquality.finite_facet_representation4
#print axioms AFEquality.loritz4_from_mixed_volume_formulas
#print axioms AFEquality.facet_rays_injective
#print axioms AFEquality.full_facet_unique_positive_normal4
#print axioms AFEquality.covers_facet_normals4
#print axioms AFEquality.classicalFaces4_of_polytope_formula
#print axioms AFEquality.loritz4_of_AF_area_and_face_sum

#print axioms AFEquality.mixedQ_reindex
#print axioms AFEquality.moment_of_equal_mixed_forms
#print axioms AFEquality.form_of_equal_mixed_forms
#print axioms AFEquality.adjacent_reference_rows
#print axioms AFEquality.ReplacementChart.head_step
#print axioms AFEquality.all_references_facet_estimate
#print axioms AFEquality.terminal_energy_radical_limit
#print axioms AFEquality.all_dimensions_radical_of_fan_sequence
#print axioms AFEquality.positive_equality_radical
#print axioms AFEquality.equality_of_two_test_supports
#print axioms AFEquality.facet_frame_exists
#print axioms AFEquality.thicken_finite_tuple
#print axioms AFEquality.simultaneous_fan_sequence
#print axioms AFEquality.radical_of_common_simplex
#print axioms AFEquality.mixedQ_translate_tuple
#print axioms AFEquality.area_translate_tuple
#print axioms AFEquality.positive_equality_of_small_simplices
#print axioms AFEquality.coordinate_simplex_in
#print axioms AFEquality.support_of_finite_face_formula
#print axioms AFEquality.simplex_axis_in_every_neighborhood
#print axioms AFEquality.loritz_all_test_supports
#print axioms AFEquality.loritz_ball_support
#print axioms AFEquality.full_facet_unique_normal
#print axioms AFEquality.covers_facet_normals
#print axioms AFEquality.fan_face_sum_of_polytopes
#print axioms AFEquality.loritz_of_classical_formulas
#print axioms AFEquality.planar_loritz_of_polygon_normals
#print axioms AFEquality.paper_of_classical_inputs
#print axioms AFEquality.positive_diagonal_of_mixed
#print axioms AFEquality.positive_diagonal_of_upper_facet
#print axioms AFEquality.loritz_necessity_of_AF_area_facets
#print axioms AFEquality.paper_of_AF_and_area_formulas
#print axioms AFEquality.point_cap_separates
#print axioms AFEquality.area_support_subset_ball
#print axioms AFEquality.planar_polarization
#print axioms AFEquality.planar_mixed_nonnegative
#print axioms AFEquality.form_zero_of_disjoint
#print axioms AFEquality.outside_area_of_locally_point
#print axioms AFEquality.polygonNormals_of_area
#print axioms AFEquality.area_of_weighted_normals
#print axioms AFEquality.areaFamily_of_lower_nonnegative_and_fan
#print axioms AFEquality.higher_area_of_facets
#print axioms AFEquality.finiteHull_sequence
#print axioms AFEquality.ordinaryAF_of_finite_hulls
#print axioms AFEquality.planarCylinder_volume
#print axioms AFEquality.vertical_segment_mixed
#print axioms AFEquality.planar_area_of_spatial
#print axioms AFEquality.faces_extend_test
#print axioms AFEquality.all_area_of_polytope_faces
#print axioms AFEquality.planar_AF_of_spatial
#print axioms AFEquality.paper_of_finite_AF_and_faces
#print axioms AFEquality.polytope_agrees_near_face
#print axioms AFEquality.local_moment_on_exposed_faces
#print axioms AFEquality.local_mixed_area_on_faces4
#print axioms AFEquality.atom_eq_of_local_virtual_tests
#print axioms AFEquality.exposed_face_atom4
#print axioms AFEquality.realVolume_zero_of_level
#print axioms AFEquality.face_measure_two_normals
#print axioms AFEquality.parallel_face_atom
#print axioms AFEquality.polytope_atom_normal_segment4
#print axioms AFEquality.facet_frame_measurePreserving
#print axioms AFEquality.normal_prism_volume
#print axioms AFEquality.mixed_normal_prism4
#print axioms AFEquality.polytope_atom_is_mixed_face_volume4
#print axioms AFEquality.polytopeFaceSum_four_unconditional
#print axioms AFEquality.spatial_area_unconditional
#print axioms AFEquality.planar_area_unconditional
#print axioms AFEquality.loritz_four_of_finite_AF

#print axioms AFEquality.chart_subsum
#print axioms AFEquality.mixed_normal_prism
#print axioms AFEquality.polytope_support_atom_ne_zero
#print axioms AFEquality.polytope_mixed_face_atom
#print axioms AFEquality.polytopeFaceSum_of_ambient_area
#print axioms AFEquality.polytopeFaceSum_three_unconditional
#print axioms AFEquality.PlanarSlices.area_div_width
#print axioms AFEquality.PlanarSlices.planar_self
#print axioms AFEquality.PlanarSlices.ordinary_planar_AF
#print axioms AFEquality.loritz_planar_unconditional
#print axioms AFEquality.area_of_finite_area
#print axioms AFEquality.loritz_three_of_finite_AF
#print axioms AFEquality.paper_of_finite_AF_and_high_area

#print axioms AFEquality.SpatialSlices.spatial_midpoint_volume
#print axioms AFEquality.SpatialCubic.trilinear_body
#print axioms AFEquality.SpatialCubic.swap_left
#print axioms AFEquality.SpatialCubic.swap_right
#print axioms AFEquality.SpatialCubic.diagonal
#print axioms AFEquality.SpatialCubic.diagonal_line
#print axioms AFEquality.SpatialCubic.spatial_ordinary_AF
#print axioms AFEquality.loritz_three_unconditional
#print axioms AFEquality.paper_of_finite_AF_from_four_and_area_from_five
#print axioms AFEquality.FanBochnerFour.fan_square
#print axioms AFEquality.FanBochnerFour.fan_modes
#print axioms AFEquality.fan_incidence_connected
#print axioms AFEquality.fan_fixed_space
#print axioms AFEquality.FanBochnerFour.row_primitive
#print axioms AFEquality.FanBochnerFour.ordinary_on_fan
#print axioms AFEquality.FanBochnerFour.incident_direction
#print axioms AFEquality.FanBochnerFour.ridge_height
#print axioms AFEquality.FanBochnerFour.support_forces_increase
#print axioms AFEquality.FanBochnerFour.ordinary_of_ridge_support
#print axioms AFEquality.FiniteHull.exposed
#print axioms AFEquality.FiniteHull.chart
#print axioms AFEquality.FanBochnerFour.positive_facet_mass
#print axioms AFEquality.FanBochnerFour.positive_ridge_atom
#print axioms AFEquality.FanBochnerFour.model_ridge_interior
#print axioms AFEquality.FanBochnerFour.finite_AF
#print axioms AFEquality.FanBochnerFour.four_ordinary_AF
#print axioms AFEquality.loritz_four_actual
#print axioms AFEquality.loritz_four_unconditional
#print axioms AFEquality.paper_of_finite_AF_and_area_from_five
#print axioms AFEquality.positive_mixed_seed
#print axioms AFEquality.positive_full_mixed
#print axioms AFEquality.InductiveAF.fan_square
#print axioms AFEquality.InductiveAF.positive_ridge
#print axioms AFEquality.InductiveAF.ordinary_next
#print axioms AFEquality.bodyDifference_cons
#print axioms AFEquality.mixedQ_inversion
#print axioms AFEquality.paper_of_finite_area_from_five
#print axioms AFEquality.facet_pyramid_volume
#print axioms AFEquality.polytope_pyramid_sum
#print axioms AFEquality.finite_hull_diagonal_facets
#print axioms AFEquality.mixedQ_diagonal_volume
#print axioms AFEquality.mixedQ_diagonal_facet_measure
#print axioms AFEquality.mixedQ_diagonal_dilation
#print axioms AFEquality.polytope_facet_balance
#print axioms AFEquality.mixedQ_translate_test
#print axioms AFEquality.finite_hull_homothetic_facet_measure
#print axioms AFEquality.radial_facet_parameter
#print axioms AFEquality.facet_volume_majorant
#print axioms AFEquality.contracted_facet_motion
#print axioms AFEquality.facet_shell_lower
#print axioms AFEquality.polytope_first_variation_at_facets
#print axioms AFEquality.first_variation_arbitrary_test
#print axioms AFEquality.finite_hull_first_variation_measure
#print axioms AFEquality.anchored_top_difference
#print axioms AFEquality.summand_halfspaces
#print axioms AFEquality.shared_rows_variation
#print axioms AFEquality.polarized_facet_rows
#print axioms AFEquality.mixed_increment_on_shared_rows
#print axioms AFEquality.joint_polytope_area_moments
#print axioms AFEquality.finite_area_next
#print axioms AFEquality.all_euclidean_area_families
#print axioms AFEquality.euclideanMixedArea_spec
#print axioms AFEquality.euclideanMixedArea_unique
#print axioms AFEquality.loritz_positive_actual
#print axioms AFEquality.ball_point_zero_branch
#print axioms AFEquality.paper_unconditional
