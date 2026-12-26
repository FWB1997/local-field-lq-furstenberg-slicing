module

public import LocalFieldLqSlicing.UltrametricRenyi
public import LocalFieldLqSlicing.ZModLocalFourierKVM
public import LocalFieldLqSlicing.CharpLqPFRAndPolyDigits
public import LocalFieldLqSlicing.PadicErdosKahaneAndPisot
public import LocalFieldLqSlicing.PadicOdometerAndSlicing
public import LocalFieldLqSlicing.CharpFrobeniusAndAffine
public import LocalFieldLqSlicing.V2QuotientJensenAndCharpNonClosure
public import LocalFieldLqSlicing.V2NonHomogeneousAndPadicIntBridge
public import LocalFieldLqSlicing.V2CharpSFTAndUpperTriangular
public import LocalFieldLqSlicing.V3Rank1CharpDisproof
public import LocalFieldLqSlicing.V3DiophantineNonHomogSlicing
public import LocalFieldLqSlicing.V4CharpFlagship
public import LocalFieldLqSlicing.V4PadicZeroSepProjection
public import LocalFieldLqSlicing.V5HigherDimLqInverse
public import LocalFieldLqSlicing.V5CharpToeplitzAndSubmodule

/-!
# LocalFieldLqSlicing — Root Module & Flagship Axiom Audit

Umbrella module importing all fifteen Lean 4.36.0 formalization modules for the
v5.0 local-field $L^q$-dimension, higher-degree $K/\mathbb{Q}_p$ Galois-non-conjugate
slicing, and characteristic-$p$ Toeplitz / submodule dichotomy manuscripts.

Every flagship theorem across all fifteen modules is audited below via `#print axioms`
to certify zero `sorry`, zero custom axioms, and strict confinement to the three
standard Lean 4 foundational axioms `{propext, Classical.choice, Quot.sound}`.
-/

-- Module 1: UltrametricRenyi (Section 2 & Theorem A1(b)(i) / Theorem A2(b))
#print axioms LocalFieldLqSlicing.ultrametric_renyi_superadditive
#print axioms LocalFieldLqSlicing.ultrametric_shannon_superadditive
#print axioms LocalFieldLqSlicing.ultrametric_minEntropy_superadditive
#print axioms LocalFieldLqSlicing.subgroup_quotient_renyi_identity
#print axioms LocalFieldLqSlicing.exact_lq_graded_filtration_contraction
#print axioms LocalFieldLqSlicing.jensen_gibbs_lq_step_bound1
#print axioms LocalFieldLqSlicing.jensen_gibbs_lq_step_bound2
#print axioms LocalFieldLqSlicing.theoremA1b_jensen_gibbs_lq_telescoping

-- Module 2: ZModLocalFourierKVM (Section 3 & Theorem A1(a) Finite-Scale Core)
#print axioms LocalFieldLqSlicing.dyadic_level_set_lq_extract
#print axioms LocalFieldLqSlicing.lq_conv_to_popular_sum_graph
#print axioms LocalFieldLqSlicing.lq_conv_to_additive_energy
#print axioms LocalFieldLqSlicing.zmod_local_fourier_spectral_gap
#print axioms LocalFieldLqSlicing.zmod_conv_pow_l2_haar_gap
#print axioms LocalFieldLqSlicing.zmod_multiscale_entropy_lower_bound
#print axioms LocalFieldLqSlicing.greedy_disjoint_interval_cover_bound
#print axioms LocalFieldLqSlicing.fubini_high_entropy_good_y_exists
#print axioms LocalFieldLqSlicing.fubini_greedy_y_dependent_scale_selection

-- Module 3: CharpLqPFRAndPolyDigits (Section 4 & Theorem A2(a) / Proposition A2')
#print axioms LocalFieldLqSlicing.lq_subspace_saturation_transfer
#print axioms LocalFieldLqSlicing.charp_lq_to_pfr_subspace_bridge
#print axioms LocalFieldLqSlicing.uniform_coset_saturation_of_rdist
#print axioms LocalFieldLqSlicing.charp_lq_level_set_pfr_transfer
#print axioms LocalFieldLqSlicing.poly_digit_fiber_card_le
#print axioms LocalFieldLqSlicing.poly_digit_no_exact_overlaps_lq_lower
#print axioms LocalFieldLqSlicing.submodule_exists_pivot_graph
#print axioms LocalFieldLqSlicing.pivot_block_thinning_B_plus_one
#print axioms LocalFieldLqSlicing.charp_markov_pivot_l2_subspace_expansion
#print axioms LocalFieldLqSlicing.charp_poly_digit_singularity_ceiling

-- Module 4: PadicErdosKahaneAndPisot (Section 5 & Theorem A3)
#print axioms LocalFieldLqSlicing.hensel_two_by_two_det_isUnit
#print axioms LocalFieldLqSlicing.hensel_linear_map_bijective
#print axioms LocalFieldLqSlicing.hensel_uv_linearization_mod_pEj
#print axioms LocalFieldLqSlicing.erdos_kahane_good_block_lift_card_le_four
#print axioms LocalFieldLqSlicing.erdos_kahane_bad_units_card_bound
#print axioms LocalFieldLqSlicing.erdos_kahane_concrete_bad_units_tree_card_bound
#print axioms LocalFieldLqSlicing.erdos_kahane_covering_exponent_bound
#print axioms LocalFieldLqSlicing.erdos_kahane_binomial_covering_exponent_bound
#print axioms LocalFieldLqSlicing.padic_pisot_exact_overlap_pigeonhole
#print axioms LocalFieldLqSlicing.padic_pisot_exact_overlap_pigeonhole_int
#print axioms LocalFieldLqSlicing.padic_pisot_archimedean_tail_bound
#print axioms LocalFieldLqSlicing.strassmann_poly_tail_truncation_mod

-- Module 5: PadicOdometerAndSlicing (Section 6 & Proposition B1 / Theorems B2-B3)
#print axioms LocalFieldLqSlicing.odd_prime_principal_unit_exact_order
#print axioms LocalFieldLqSlicing.two_adic_unit_exact_order
#print axioms LocalFieldLqSlicing.zmod_odometer_open_subgroup_card
#print axioms LocalFieldLqSlicing.dynamical_projection_equivariance_iter
#print axioms LocalFieldLqSlicing.finite_zmod_marstrand_l2_integral
#print axioms LocalFieldLqSlicing.lq_norm_to_slice_card_bound

-- Module 6: CharpFrobeniusAndAffine (Section 7 & Proposition C)
#print axioms LocalFieldLqSlicing.frobenius_one_unit_pow_eq_one
#print axioms LocalFieldLqSlicing.frobenius_one_plus_t_exact_order
#print axioms LocalFieldLqSlicing.frobenius_r_gen_card_lt_pm
#print axioms LocalFieldLqSlicing.frobenius_general_units_r_gen_card_lt
#print axioms LocalFieldLqSlicing.u_one_plus_t2_exact_order
#print axioms LocalFieldLqSlicing.even_subring_ifs_invariant
#print axioms LocalFieldLqSlicing.even_subring_full_slice_counterexample
#print axioms LocalFieldLqSlicing.affine_skew_projection_equivariance
#print axioms LocalFieldLqSlicing.affine_powers_span_dim_eq_ceil_div
#print axioms LocalFieldLqSlicing.affine_walk_exact_m_step_haar_mixing
#print axioms LocalFieldLqSlicing.affine_walk_not_haar_mixing_of_val_ge_two
#print axioms LocalFieldLqSlicing.affine_walk_exact_m_step_haar_mixing_iff

-- Module 7: V2QuotientJensenAndCharpNonClosure (Section 2 & Section 4 v2.0.0)
#print axioms LocalFieldLqSlicing.subgroup_quotient_shannon_identity
#print axioms LocalFieldLqSlicing.quotient_jensen_gibbs_inequality
#print axioms LocalFieldLqSlicing.quotient_jensen_gibbs_level_set_transfer
#print axioms LocalFieldLqSlicing.lq_backward_hom_pullback
#print axioms LocalFieldLqSlicing.lq_backward_hom_pullback_subadditive
#print axioms LocalFieldLqSlicing.rank2_f4_shift_triangular_linear_indep

-- Module 8: V2NonHomogeneousAndPadicIntBridge (Section 3.6 & Section 6 v2.0.0 + Genuine PadicInt Bridge)
#print axioms LocalFieldLqSlicing.padicInt_one_add_pow_ball_isOpen
#print axioms LocalFieldLqSlicing.padicInt_odometer_closure_contains_congruence_ball
#print axioms LocalFieldLqSlicing.padicInt_odometer_closure_isOpen
#print axioms LocalFieldLqSlicing.q_tilted_convexity_trajectory_step
#print axioms LocalFieldLqSlicing.adversarial_monotone_drift_pigeonhole
#print axioms LocalFieldLqSlicing.adversarial_monotone_drift_pigeonhole_pos
#print axioms LocalFieldLqSlicing.affine_hull_return_loop_span_eq
#print axioms LocalFieldLqSlicing.card_zmodOneUnits
#print axioms LocalFieldLqSlicing.coprime_pow_bijective_on_zmod_one_units

-- Module 9: V2CharpSFTAndUpperTriangular (Section 7 v2.0.0 Uniformizer-SFT & Self-Affine Upper-Triangular)
#print axioms LocalFieldLqSlicing.frobenius_uniformizer_pow_in_subring
#print axioms LocalFieldLqSlicing.frobenius_uniformizer_subring_eq_mod_tm
#print axioms LocalFieldLqSlicing.upper_triangular_val_one_basis_equiv
#print axioms LocalFieldLqSlicing.upper_triangular_inv_val_one_basis_equiv
#print axioms LocalFieldLqSlicing.upper_triangular_self_affine_exact_N_step_mixing
#print axioms LocalFieldLqSlicing.three_map_u_one_plus_t_mass_lower
#print axioms LocalFieldLqSlicing.three_map_u_one_plus_t_renyi_ceiling

-- Module 10: V3Rank1CharpDisproof (Section 4.4 / Theorem thm:A2-rank1-disproof + Concrete TruncPolyRing Π₀ Splitting)
#print axioms LocalFieldLqSlicing.coarse_partition_rpow_sum_ge
#print axioms LocalFieldLqSlicing.frobenius_even_odd_fiber_renyi_upper
#print axioms LocalFieldLqSlicing.truncPolyEvenProj_odd_tVar_pow_eq_zero
#print axioms LocalFieldLqSlicing.truncPolyRing_frobenius_even_fiber_renyi_upper
#print axioms LocalFieldLqSlicing.rank1_charp_am_gm_window_nonempty
#print axioms LocalFieldLqSlicing.artin_schreier_norm_poly_nonzero
#print axioms LocalFieldLqSlicing.artin_schreier_norm_natDegree_le
#print axioms LocalFieldLqSlicing.artin_schreier_three_map_log_gap
#print axioms LocalFieldLqSlicing.uniform_weight_k_fold_frobenius_ceiling

-- Module 11: V3DiophantineNonHomogSlicing (Section 6.6 / Theorem thm:B-diophantine + Mathlib PadicInt Rank-2 Diophantine)
#print axioms LocalFieldLqSlicing.finite_horizon_ultrametric_ball_pigeonhole
#print axioms LocalFieldLqSlicing.universal_rank2_subseq_padic_diophantine_noncollinear
#print axioms LocalFieldLqSlicing.universal_rank2_subseq_padic_diophantine_collinear
#print axioms LocalFieldLqSlicing.rank3_interleaved_liouville_breaks_poly_bound

-- Module 12: V4CharpFlagship (Paper I Theorems C & D: Compositional-Inversion Isometry, SL_2 All Primes p >= 2, Parseval)
#print axioms LocalFieldLqSlicing.height_one_case3_global_isometry
#print axioms LocalFieldLqSlicing.uniformizer_comp_isometry_coeff
#print axioms LocalFieldLqSlicing.sl2_odd_prime_level1_basis_linIndep
#print axioms LocalFieldLqSlicing.sl2_char2_diag_commutator_exact_shift
#print axioms LocalFieldLqSlicing.sl2_char2_commutator_EF_gives_scalar
#print axioms LocalFieldLqSlicing.uniform_height1_parseval_k_fold_bound
#print axioms LocalFieldLqSlicing.sl2_subring_heavy_jensen_renyi_ceiling

-- Module 13: V4PadicZeroSepProjection (Paper II Theorem F: 5-Line Zero-Sep L^q Bound, Exact Offset Submultiplicativity, Type Cancel)
#print axioms LocalFieldLqSlicing.discrete_separated_ultrametric_lq_projection_bound
#print axioms LocalFieldLqSlicing.ultrametric_convex_submult_step
#print axioms LocalFieldLqSlicing.two_sided_type_domination_cancel

-- Module 14: V5HigherDimLqInverse (Paper II v5.0 Engine A Helpers: Nakayama Iteration, Pair-Mass Averaging, Transition-Block Pigeonhole, Quotient-Fiber JG, All-q Near/Far)
#print axioms LocalFieldLqSlicing.elementary_nakayama_p_torsion_eq
#print axioms LocalFieldLqSlicing.pair_mass_coset_concentration_avg
#print axioms LocalFieldLqSlicing.interval_transition_block_count_le_d
#print axioms LocalFieldLqSlicing.quotient_fiber_jensen_gibbs_step
#print axioms LocalFieldLqSlicing.near_far_all_q_rpow_ineq

-- Module 15: V5CharpToeplitzAndSubmodule (Paper I v5.0 Upgrade B: Toeplitz Spec/Bijection/Moment Factorization, Subcritical & Supercritical V_a/R_k Submodules + Cardinality Guards, Finite-Ring Haar L2 & Congruence Bound)
#print axioms LocalFieldLqSlicing.toeplitzMap_apply
#print axioms LocalFieldLqSlicing.lower_triangular_toeplitz_bijective
#print axioms LocalFieldLqSlicing.lower_triangular_toeplitz_top_nonzero_iff
#print axioms LocalFieldLqSlicing.toeplitz_fourier_moment_exact_factorization
#print axioms LocalFieldLqSlicing.truncPolyRing_submodule_Va_mul_Rk_mem
#print axioms LocalFieldLqSlicing.truncPolyRing_submodule_Vb_mul_Va_mem
#print axioms LocalFieldLqSlicing.truncPolyRing_submodule_Rk_eq_Va_one
#print axioms LocalFieldLqSlicing.truncPolyRing_submodule_Rk_card
#print axioms LocalFieldLqSlicing.truncPolyRing_submodule_Va_card
#print axioms LocalFieldLqSlicing.finite_ring_haar_avg_proj_l2_identity
#print axioms LocalFieldLqSlicing.truncPolyRing_linear_congruence_card_le
