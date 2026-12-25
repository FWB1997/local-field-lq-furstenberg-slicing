module

public import LocalFieldLqSlicing.UltrametricRenyi
public import LocalFieldLqSlicing.ZModLocalFourierKVM
public import LocalFieldLqSlicing.CharpLqPFRAndPolyDigits
public import LocalFieldLqSlicing.PadicErdosKahaneAndPisot
public import LocalFieldLqSlicing.PadicOdometerAndSlicing
public import LocalFieldLqSlicing.CharpFrobeniusAndAffine

/-!
# LocalFieldLqSlicing — Root Module & Flagship Axiom Audit

Umbrella module importing all six Lean 4.36.0 formalization modules for:
*Ultrametric $L^q$-Dimension Formulas Without Tree Regularization, Local-Field
Bernoulli Convolutions, and the $\mathbb{Z}_p^\times$-Odometer versus
$\mathbb{F}_Q[[t]]^\times$ Frobenius-Collapse Slicing Dichotomy*.

Every flagship theorem across all six modules is audited below via `#print axioms`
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
