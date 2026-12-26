module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic
public import LocalFieldLqSlicing.PadicOdometerAndSlicing

@[expose] public section

namespace LocalFieldLqSlicing

/-!
# V2 Non-Homogeneous Engines & Genuine `ℤ_[p]` Topological Odometer Open-Subgroup Bridge

This module provides:
- **Part A**: Topological open-subgroup bridge in Mathlib's genuine `p`-adic integers `ℤ_[p]`
  (`PadicInt p`), lifting our verified finite-ring `ZMod (p ^ m)` odometer exact-order theorems
  via `PadicInt.toZModPow` to prove that the closure of a non-torsion odometer subgroup contains
  a congruence ball and is an open subgroup of `ℤ_[p]ˣ`.
- **Part B**: Algebraic and analytic engines for non-homogeneous `ℤ_p` and `K / ℚ_p` slicing:
  polynomial type-class cardinality bound, one-step `q`-tilted convexity trajectory recursion,
  adversarial monotone-drift pigeonhole lemma, affine-hull return-loop span identity, and
  bijectivity of coprime power maps on finite `p`-group congruence subgroups.
-/

/-! ## Part A: Genuine Mathlib `PadicInt` (`ℤ_[p]`) Topological Odometer Open-Subgroup Bridge -/

/-- Every congruence ball `{x : ℤ_[p] | ‖x - 1‖ ≤ p ^ (-r)}` around `1` in `ℤ_[p]` is open. -/
theorem padicInt_one_add_pow_ball_isOpen (p : ℕ) [Fact p.Prime] (r : ℕ) :
    IsOpen {x : ℤ_[p] | ‖x - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ))} := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hset :
      {x : ℤ_[p] | ‖x - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ))} =
        Metric.ball (1 : ℤ_[p]) ((p : ℝ) ^ (1 - (r : ℤ))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    by_cases h0 : x - 1 = 0
    · rw [h0, norm_zero]
      exact ⟨fun _ => zpow_pos hp_pos _, fun _ => le_of_lt (zpow_pos hp_pos _)⟩
    · rw [PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr h0)]
      rw [zpow_le_zpow_iff_right₀ hp_gt1, zpow_lt_zpow_iff_right₀ hp_gt1]
      omega
  rw [hset]
  exact Metric.isOpen_ball

private lemma ideal_span_pow_sub_one_pow {p r : ℕ} [Fact p.Prime]
    {u : ℤ_[p]} (hu : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r}) (n : ℕ) :
    u ^ n - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r} := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hEq : u ^ (n + 1) - 1 = (u ^ n - 1) * u + (u - 1) := by ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right u _ ih) hu

/-- Lifting finite-ring exact orders (`odd_prime_principal_unit_exact_order` and
`two_adic_unit_exact_order`) via `PadicInt.toZModPow`: if `u : ℤ_[p]ˣ` satisfies
`v_p(u - 1) = r` (with `r ≥ 1`, and `r ≥ 2` if `p = 2`), then the closure of the cyclic
semigroup `{u ^ n | n : ℕ}` in `ℤ_[p]` contains the entire congruence ball
`{y : ℤ_[p] | ‖y - 1‖ ≤ p ^ (-r)}`. -/
theorem padicInt_odometer_closure_contains_congruence_ball
    (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (r : ℕ)
    (hr : 1 ≤ r) (hp2 : p = 2 → 2 ≤ r)
    (hmem : (u : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r})
    (hnotmem : (u : ℤ_[p]) - 1 ∉ Ideal.span {(p : ℤ_[p]) ^ (r + 1)}) :
    ∀ y : ℤ_[p], ‖y - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ)) →
      y ∈ closure (Set.range (fun n : ℕ => ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Choose `m ≥ r + 1` with `p ^ (-m) < ε`.
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hinv_lt1
  set m := max (r + 1) M with hm_def
  have hrm : r ≤ m := le_trans (Nat.le_succ r) (le_max_left _ _)
  have hm1 : 1 ≤ m := le_trans hr hrm
  have hpm_lt : (p : ℝ) ^ (-(m : ℤ)) < ε := by
    have hpow : (p : ℝ) ^ (-(m : ℤ)) = ((p : ℝ)⁻¹) ^ m := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) hinv_lt1.le (le_max_right _ _)) hM
  -- Decompose `(u : ℤ_[p]) - 1 = a * p ^ r`.
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  -- Project to `ZMod (p ^ m)`.
  let φ : ℤ_[p] →+* ZMod (p ^ m) := PadicInt.toZModPow m
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  set c : ℕ := (φ a).val with hc_def
  have hφa : φ a = (c : ZMod (p ^ m)) := (ZMod.natCast_zmod_val (φ a)).symm
  have hφu : φ (u : ℤ_[p]) = ((1 + c * p ^ r : ℕ) : ZMod (p ^ m)) := by
    have hu_eq : (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ r * a := by
      linear_combination ha
    rw [hu_eq, map_add, map_one, map_mul, map_pow, map_natCast, hφa]
    push_cast
    ring
  -- Show `¬ p ∣ c` from `(u : ℤ_[p]) - 1 ∉ Ideal.span {p ^ (r + 1)}`.
  have hpc : ¬ p ∣ c := by
    intro hdiv
    obtain ⟨q, hq⟩ := hdiv
    have hker : a - (p : ℤ_[p]) * (q : ℤ_[p]) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, hφa, hq]
      push_cast
      exact sub_self _
    rw [PadicInt.ker_toZModPow] at hker
    have hmem_p : a - (p : ℤ_[p]) * (q : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := by
      have hle : Ideal.span {(p : ℤ_[p]) ^ m} ≤ Ideal.span {(p : ℤ_[p])} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact dvd_pow_self (p : ℤ_[p]) (by omega)
      exact hle hker
    have ha_mem : a ∈ Ideal.span {(p : ℤ_[p])} := by
      have h1 : (p : ℤ_[p]) * (q : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have h2 := Ideal.add_mem _ hmem_p h1
      simpa using h2
    rw [Ideal.mem_span_singleton] at ha_mem
    obtain ⟨b, hb⟩ := ha_mem
    apply hnotmem
    rw [Ideal.mem_span_singleton]
    refine ⟨b, ?_⟩
    rw [ha, hb, pow_succ]
    ring
  -- Compute the exact multiplicative order of `φ u` in `ZMod (p ^ m)`.
  have hord : orderOf (φ (u : ℤ_[p])) = p ^ (m - r) := by
    rw [hφu]
    by_cases hp_eq2 : p = 2
    · subst hp_eq2
      exact two_adic_unit_exact_order (hp2 rfl) hpc hrm
    · exact odd_prime_principal_unit_exact_order hp hp_eq2 hr hpc hrm
  -- Define the congruence image finset `T` and power finset `P` in `ZMod (p ^ m)`.
  let T : Finset (ZMod (p ^ m)) :=
    (Finset.range (p ^ (m - r))).image (fun k => ((1 + k * p ^ r : ℕ) : ZMod (p ^ m)))
  let P : Finset (ZMod (p ^ m)) :=
    (Finset.range (p ^ (m - r))).image (fun n => (φ (u : ℤ_[p])) ^ n)
  have hmem_T : ∀ z : ℤ_[p], z - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r} → φ z ∈ T := by
    intro z hz
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨d, hd⟩ := hz
    set k := (φ d).val % p ^ (m - r)
    have hk_lt : k < p ^ (m - r) := Nat.mod_lt _ (pow_pos hp.pos _)
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hz_eq : z = 1 + (p : ℤ_[p]) ^ r * d := by linear_combination hd
    rw [hz_eq, map_add, map_one, map_mul, map_pow, map_natCast, ← ZMod.natCast_zmod_val (φ d)]
    have hmod : (1 + k * p ^ r : ℕ) ≡ 1 + (φ d).val * p ^ r [MOD p ^ m] := by
      have hmod_k : k ≡ (φ d).val [MOD p ^ (m - r)] := Nat.mod_modEq _ _
      have hmul : k * p ^ r ≡ (φ d).val * p ^ r [MOD p ^ (m - r) * p ^ r] := by
        change (k * p ^ r) % (p ^ (m - r) * p ^ r) = ((φ d).val * p ^ r) % (p ^ (m - r) * p ^ r)
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hmod_k]
      have hpow_eq : p ^ (m - r) * p ^ r = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hrm]
      rw [hpow_eq] at hmul
      exact hmul.add_left 1
    have hcast : ((1 + k * p ^ r : ℕ) : ZMod (p ^ m)) =
        ((1 + (φ d).val * p ^ r : ℕ) : ZMod (p ^ m)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [hcast]
    push_cast
    ring
  have hP_sub_T : P ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, _, rfl⟩ := hx
    rw [← map_pow]
    exact hmem_T ((u : ℤ_[p]) ^ n) (ideal_span_pow_sub_one_pow (Ideal.mem_span_singleton.mpr ⟨a, ha⟩) n)
  have hP_card : P.card = p ^ (m - r) := by
    let u_m_unit : (ZMod (p ^ m))ˣ := Units.map φ.toMonoidHom u
    have hu_m_val : (u_m_unit : ZMod (p ^ m)) = φ (u : ℤ_[p]) := rfl
    have hord_u : orderOf u_m_unit = p ^ (m - r) := by
      rw [← orderOf_units, hu_m_val, hord]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hij_u : u_m_unit ^ i = u_m_unit ^ j := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, hu_m_val] using hij
    rw [← hord_u] at hi hj
    have hmod := (pow_eq_pow_iff_modEq (x := u_m_unit)).mp hij_u
    have h1 : i % orderOf u_m_unit = i := Nat.mod_eq_of_lt hi
    have h2 : j % orderOf u_m_unit = j := Nat.mod_eq_of_lt hj
    rw [Nat.ModEq, h1, h2] at hmod
    exact hmod
  have hT_card : T.card ≤ p ^ (m - r) :=
    Finset.card_image_le.trans (by simp)
  have hPT : P = T :=
    Finset.eq_of_subset_of_card_le hP_sub_T (by omega)
  -- Since `‖y - 1‖ ≤ p ^ (-r)`, we have `y - 1 ∈ Ideal.span {p ^ r}`, so `φ y ∈ T = P`.
  have hy_span : y - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (y - 1) r).mp hy
  have hφy_P : φ y ∈ P := hPT ▸ hmem_T y hy_span
  rw [Finset.mem_image] at hφy_P
  obtain ⟨n, _, hn⟩ := hφy_P
  refine ⟨((u ^ n : ℤ_[p]ˣ) : ℤ_[p]), ⟨n, rfl⟩, ?_⟩
  rw [dist_eq_norm, Units.val_pow_eq_pow_val]
  have hker_y : y - (u : ℤ_[p]) ^ n ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_pow, hn, sub_self]
  rw [PadicInt.ker_toZModPow] at hker_y
  have hnorm_le : ‖y - (u : ℤ_[p]) ^ n‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (y - (u : ℤ_[p]) ^ n) m).mpr hker_y
  exact lt_of_le_of_lt hnorm_le hpm_lt

/-- Open-subgroup theorem in `ℤ_[p]` and `ℤ_[p]ˣ`: if `u : ℤ_[p]ˣ` has a positive power
`u ^ t` with `v_p(u ^ t - 1) = r` (`r ≥ 1`, and `r ≥ 2` if `p = 2`), then
`G := closure (Set.range (fun n : ℕ => (u : ℤ_[p]) ^ n))` is an open subset of `ℤ_[p]`,
and its pullback `{v : ℤ_[p]ˣ | (v : ℤ_[p]) ∈ G}` is an open subset of `ℤ_[p]ˣ`. -/
theorem padicInt_odometer_closure_isOpen
    (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (t r : ℕ)
    (hr : 1 ≤ r) (hp2 : p = 2 → 2 ≤ r)
    (hmem : ((u ^ t : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r})
    (hnotmem : ((u ^ t : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∉ Ideal.span {(p : ℤ_[p]) ^ (r + 1)}) :
    let G : Set ℤ_[p] := closure (Set.range (fun n : ℕ => (u : ℤ_[p]) ^ n))
    IsOpen G ∧ IsOpen {v : ℤ_[p]ˣ | (v : ℤ_[p]) ∈ G} := by
  intro G
  let S : Set ℤ_[p] := Set.range (fun n : ℕ => (u : ℤ_[p]) ^ n)
  let B : Set ℤ_[p] := {x : ℤ_[p] | ‖x - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ))}
  -- Step 1: `B ⊆ G`.
  have hB_sub_G : B ⊆ G := by
    intro y hy
    have hmem_t : y ∈ closure (Set.range (fun k : ℕ => (((u ^ t) ^ k : ℤ_[p]ˣ) : ℤ_[p]))) :=
      padicInt_odometer_closure_contains_congruence_ball p (u ^ t) r hr hp2 hmem hnotmem y hy
    have hsub : Set.range (fun k : ℕ => (((u ^ t) ^ k : ℤ_[p]ˣ) : ℤ_[p])) ⊆ S := by
      rintro _ ⟨k, rfl⟩
      refine ⟨t * k, ?_⟩
      simp [Units.val_pow_eq_pow_val, pow_mul]
    exact closure_mono hsub hmem_t
  -- Step 2: `G` is closed under multiplication.
  have hG_mul : ∀ g ∈ G, ∀ b ∈ G, g * b ∈ G := by
    have hS_mul_G : ∀ s ∈ S, ∀ b ∈ G, s * b ∈ G := by
      rintro _ ⟨n, rfl⟩ b hb
      have hcont : Continuous (fun z : ℤ_[p] => (u : ℤ_[p]) ^ n * z) :=
        continuous_const.mul continuous_id
      have himg : (fun z : ℤ_[p] => (u : ℤ_[p]) ^ n * z) '' S ⊆ S := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨n + k, by dsimp; rw [pow_add]⟩
      have hcl := image_closure_subset_closure_image (s := S) hcont
      exact closure_mono himg (hcl ⟨b, hb, rfl⟩)
    intro g hg b hb
    have hcont : Continuous (fun z : ℤ_[p] => z * b) :=
      continuous_id.mul continuous_const
    have himg : (fun z : ℤ_[p] => z * b) '' S ⊆ G := by
      rintro _ ⟨s, hs, rfl⟩
      exact hS_mul_G s hs b hb
    have hcl := image_closure_subset_closure_image (s := S) hcont
    have hcl2 : closure ((fun z : ℤ_[p] => z * b) '' S) ⊆ G := by
      calc closure ((fun z : ℤ_[p] => z * b) '' S)
          ⊆ closure G := closure_mono himg
        _ = G := closure_closure
    exact hcl2 (hcl ⟨g, hg, rfl⟩)
  -- Step 3: Every `g ∈ G` has `‖g‖ = 1`, hence is a unit in `ℤ_[p]`.
  have hG_norm : ∀ g ∈ G, ‖g‖ = 1 := by
    have hclosed : IsClosed {z : ℤ_[p] | ‖z‖ = 1} :=
      isClosed_eq continuous_norm continuous_const
    have hS_sub : S ⊆ {z : ℤ_[p] | ‖z‖ = 1} := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, norm_pow]
      have hu1 : ‖(u : ℤ_[p])‖ = 1 := PadicInt.norm_units u
      rw [hu1, one_pow]
    exact fun g hg => closure_minimal hS_sub hclosed hg
  -- Step 4: `G` is open in `ℤ_[p]`.
  have hG_open : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hg_unit : IsUnit g := PadicInt.isUnit_iff.mpr (hG_norm g hg)
    obtain ⟨gu, rfl⟩ := hg_unit
    have hpre_open : IsOpen ((fun x : ℤ_[p] => ((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x) ⁻¹' B) :=
      (padicInt_one_add_pow_ball_isOpen p r).preimage (continuous_const.mul continuous_id)
    have hg_mem : (gu : ℤ_[p]) ∈ (fun x : ℤ_[p] => ((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x) ⁻¹' B := by
      show ‖((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (gu : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(r : ℤ))
      have hmul : ((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (gu : ℤ_[p]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hmul, sub_self, norm_zero]
      exact le_of_lt (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)
    have hpre_sub : (fun x : ℤ_[p] => ((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x) ⁻¹' B ⊆ G := by
      intro x hx
      have hxG : ((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x ∈ G := hB_sub_G hx
      have hmul := hG_mul (gu : ℤ_[p]) hg (((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x) hxG
      have hcancel : (gu : ℤ_[p]) * (((gu⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x) = x := by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rwa [hcancel] at hmul
    exact Filter.mem_of_superset (hpre_open.mem_nhds hg_mem) hpre_sub
  -- Step 5: Pullback to `ℤ_[p]ˣ` is open.
  have hG_units_open : IsOpen {v : ℤ_[p]ˣ | (v : ℤ_[p]) ∈ G} :=
    hG_open.preimage Units.continuous_val
  exact ⟨hG_open, hG_units_open⟩

/-! ## Part B: Non-Homogeneous `ℤ_p` & `K / ℚ_p` Algebraic Engines -/

/-- Auxiliary polynomial upper bound on the number of `r`-letter count types of total length at most `m`:
`|{k : Fin r → ℕ | ∑ i, k i ≤ m}| ≤ (m + 1) ^ r`. -/
private theorem type_class_card_poly_bound (r m : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).filter
      (fun k : Fin r → ℕ => ∑ i : Fin r, k i ≤ m)).card ≤ (m + 1) ^ r := by
  calc ((Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).filter
          (fun k : Fin r → ℕ => ∑ i : Fin r, k i ≤ m)).card
      ≤ (Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).card :=
        Finset.card_filter_le _ _
    _ = ∏ _ : Fin r, (Finset.range (m + 1)).card := Fintype.card_piFinset _
    _ = (m + 1) ^ r := by simp

/-- One-step `q`-tilted convexity trajectory recursion: for `1 ≤ q`, probability weights
`α : ι → ℝ` (`α i ≥ 0`, `∑ i, α i = 1`), and nonnegative vectors `v : ι → J → ℝ`,
`∑ j, (∑ i, α i * v i j) ^ q ≤ ∑ i, α i * ∑ j, (v i j) ^ q`. -/
theorem q_tilted_convexity_trajectory_step
    {ι J : Type*} [Fintype ι] [Fintype J]
    {q : ℝ} (hq : 1 ≤ q)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : ι, α i = 1)
    {v : ι → J → ℝ} (hv_nonneg : ∀ i j, 0 ≤ v i j) :
    ∑ j : J, (∑ i : ι, α i * v i j) ^ q ≤ ∑ i : ι, α i * (∑ j : J, (v i j) ^ q) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ q) := convexOn_rpow hq
  calc ∑ j : J, (∑ i : ι, α i * v i j) ^ q
      ≤ ∑ j : J, ∑ i : ι, α i * (v i j) ^ q := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := hconv.map_sum_le (t := Finset.univ) (w := α) (p := fun i => v i j)
          (fun i _ => hα_nonneg i) hα_sum (fun i _ => hv_nonneg i j)
        simpa [smul_eq_mul] using hj
    _ = ∑ i : ι, ∑ j : J, α i * (v i j) ^ q := Finset.sum_comm
    _ = ∑ i : ι, α i * (∑ j : J, (v i j) ^ q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- Adversarial Monotone-Drift Pigeonhole Lemma: for `0 < P`, any strictly increasing sequence
`S : Fin N → ℕ` bounded in `[S_lo, S_hi]`, and any residue subset `B : Finset (ZMod P)`,
the number of hitting indices `j` with `(S j : ZMod P) ∈ B` is at most
`((S_hi - S_lo) / P + 1) * B.card`. -/
theorem adversarial_monotone_drift_pigeonhole
    {N P S_lo S_hi : ℕ} (hP : 0 < P)
    {S : Fin N → ℕ} (hS : StrictMono S)
    (hlo : ∀ j, S_lo ≤ S j) (hhi : ∀ j, S j ≤ S_hi)
    (B : Finset (ZMod P)) :
    ((Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) ∈ B)).card ≤
      ((S_hi - S_lo) / P + 1) * B.card := by
  have hfib :
      ((Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) ∈ B)).card =
        ∑ b ∈ B,
          ((Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) = b)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun j : Fin N => ((S j : ℕ) : ZMod P))
      (s := (Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) ∈ B))
      (t := B) (fun j hj => (Finset.mem_filter.mp hj).2)
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [hfib]
  calc ∑ b ∈ B,
          ((Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) = b)).card
      ≤ ∑ _b ∈ B, ((S_hi - S_lo) / P + 1) := by
        refine Finset.sum_le_sum fun b _ => ?_
        let Fb := (Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) = b)
        have hinj : Set.InjOn (fun j : Fin N => (S j - S_lo) / P) (Fb : Set (Fin N)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [Fb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          by_contra hne
          have hstep : ∀ a c : Fin N, a < c →
              ((S a : ℕ) : ZMod P) = ((S c : ℕ) : ZMod P) →
              (S a - S_lo) / P < (S c - S_lo) / P := by
            intro a c hac hmod_z
            have hlt : S a < S c := hS hac
            have hmod : S a ≡ S c [MOD P] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod_z
            have hdvd : P ∣ S c - S a := (Nat.modEq_iff_dvd' hlt.le).mp hmod
            have hpos_sub : 0 < S c - S a := Nat.sub_pos_of_lt hlt
            have hPle : P ≤ S c - S a := Nat.le_of_dvd hpos_sub hdvd
            have hlo_a : S_lo ≤ S a := hlo a
            have hadd_le : (S a - S_lo) + P ≤ S c - S_lo := by omega
            have hdiv_le : ((S a - S_lo) + P) / P ≤ (S c - S_lo) / P :=
              Nat.div_le_div_right hadd_le
            rw [Nat.add_div_right _ hP] at hdiv_le
            omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd heq (ne_of_lt (hstep j₁ j₂ hlt (hj₁.trans hj₂.symm)))
          · exact absurd heq.symm (ne_of_lt (hstep j₂ j₁ hgt (hj₂.trans hj₁.symm)))
        have hmaps : Set.MapsTo (fun j : Fin N => (S j - S_lo) / P)
            (Fb : Set (Fin N)) (Finset.range ((S_hi - S_lo) / P + 1) : Set ℕ) := by
          intro j _
          simp only [Finset.mem_coe, Finset.mem_range]
          have hle : S j - S_lo ≤ S_hi - S_lo := Nat.sub_le_sub_right (hhi j) S_lo
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
        calc Fb.card
            ≤ (Finset.range ((S_hi - S_lo) / P + 1)).card :=
              Finset.card_le_card_of_injOn _ hmaps hinj
          _ = (S_hi - S_lo) / P + 1 := Finset.card_range _
    _ = ((S_hi - S_lo) / P + 1) * B.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Endpoint corollary of `adversarial_monotone_drift_pigeonhole` for `0 < N`. -/
theorem adversarial_monotone_drift_pigeonhole_pos
    {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    {S : Fin N → ℕ} (hS : StrictMono S)
    (B : Finset (ZMod P)) :
    ((Finset.univ : Finset (Fin N)).filter (fun j => ((S j : ℕ) : ZMod P) ∈ B)).card ≤
      ((S ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ - S ⟨0, hN⟩) / P + 1) * B.card := by
  refine adversarial_monotone_drift_pigeonhole hP hS ?_ ?_ B
  · intro j
    exact hS.monotone (show (⟨0, hN⟩ : Fin N) ≤ j from Nat.zero_le j.1)
  · intro j
    exact hS.monotone (show j ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ by
      show j.1 ≤ N - 1
      omega)

/-- Affine-hull return-loop span identity: for any finite subset `X : Finset V` of a module `V`
over a commutative ring `F` (in particular any field of characteristic `0`), and any affine
combination `v₀ = ∑ x ∈ X, t x • x` with `∑ x ∈ X, t x = 1`, the span of `X` equals the span of
`{v₀} ∪ {x - y | x, y ∈ X}`. -/
theorem affine_hull_return_loop_span_eq
    {F : Type*} [CommRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (X : Finset V) (t : V → F) (ht : ∑ x ∈ X, t x = 1) :
    let v₀ : V := ∑ x ∈ X, t x • x
    Submodule.span F (X : Set V) =
      Submodule.span F ({v₀} ∪ {w : V | ∃ x ∈ X, ∃ y ∈ X, w = x - y}) := by
  intro v₀
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hv₀_mem : v₀ ∈ Submodule.span F ({v₀} ∪ {w : V | ∃ a ∈ X, ∃ b ∈ X, w = a - b}) :=
      Submodule.subset_span (Or.inl rfl)
    have hdiff_mem :
        x - v₀ ∈ Submodule.span F ({v₀} ∪ {w : V | ∃ a ∈ X, ∃ b ∈ X, w = a - b}) := by
      have hdiff_eq : x - v₀ = ∑ y ∈ X, t y • (x - y) := by
        calc x - v₀
            = (1 : F) • x - ∑ y ∈ X, t y • y := by rw [one_smul]
          _ = (∑ y ∈ X, t y) • x - ∑ y ∈ X, t y • y := by rw [ht]
          _ = (∑ y ∈ X, t y • x) - ∑ y ∈ X, t y • y := by rw [Finset.sum_smul]
          _ = ∑ y ∈ X, (t y • x - t y • y) := by rw [Finset.sum_sub_distrib]
          _ = ∑ y ∈ X, t y • (x - y) := by
              refine Finset.sum_congr rfl fun y _ => (smul_sub (t y) x y).symm
      rw [hdiff_eq]
      refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ (t y) ?_
      exact Submodule.subset_span (Or.inr ⟨x, hx, y, hy, rfl⟩)
    have hx_eq : x = v₀ + (x - v₀) := by abel
    rw [hx_eq]
    exact Submodule.add_mem _ hv₀_mem hdiff_mem
  · rw [Submodule.span_le]
    rintro w (rfl | ⟨x, hx, y, hy, rfl⟩)
    · exact Submodule.sum_mem _ fun x hx =>
        Submodule.smul_mem _ (t x) (Submodule.subset_span hx)
    · exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

/-- The congruence subgroup `U₁(p ^ m, p ^ r) ≤ (ZMod (p ^ m))ˣ` of units congruent to `1`
modulo `p ^ r`. -/
def zmodOneUnits (p m r : ℕ) (hm : r ≤ m) : Subgroup (ZMod (p ^ m))ˣ :=
  (Units.map (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r))).toMonoidHom).ker

/-- Exact cardinality of the finite `p`-group `zmodOneUnits p m r hm`:
`Nat.card (zmodOneUnits p m r hm) = p ^ (m - r)`. -/
theorem card_zmodOneUnits (p m r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (hm : r ≤ m) :
    Nat.card (zmodOneUnits p m r hm) = p ^ (m - r) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcop : ∀ k : ℕ, Nat.Coprime (1 + k * p ^ r) (p ^ m) := by
    intro k
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right m
    intro hdiv
    have hpr : p ∣ k * p ^ r := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
    have h1 : p ∣ 1 := (Nat.dvd_add_left hpr).mp hdiv
    exact hp.not_dvd_one h1
  let f : Fin (p ^ (m - r)) → zmodOneUnits p m r hm := fun k =>
    ⟨ZMod.unitOfCoprime (1 + k.1 * p ^ r) (hcop k.1), by
      change Units.map (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r))).toMonoidHom
          (ZMod.unitOfCoprime (1 + k.1 * p ^ r) (hcop k.1)) = 1
      apply Units.ext
      change ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r))
          ((ZMod.unitOfCoprime (1 + k.1 * p ^ r) (hcop k.1) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1
      rw [ZMod.coe_unitOfCoprime, map_natCast]
      push_cast
      rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro k₁ k₂ hk
      have hval : ((1 + k₁.1 * p ^ r : ℕ) : ZMod (p ^ m)) =
          ((1 + k₂.1 * p ^ r : ℕ) : ZMod (p ^ m)) := by
        have h1 : (((f k₁ : zmodOneUnits p m r hm) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            (((f k₂ : zmodOneUnits p m r hm) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
          rw [hk]
        simpa [f, ZMod.coe_unitOfCoprime] using h1
      have hmod : 1 + k₁.1 * p ^ r ≡ 1 + k₂.1 * p ^ r [MOD p ^ m] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
      have hmod' : k₁.1 * p ^ r ≡ k₂.1 * p ^ r [MOD p ^ (m - r) * p ^ r] := by
        have hpow_eq : p ^ (m - r) * p ^ r = p ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        rw [hpow_eq]
        exact Nat.ModEq.add_left_cancel' 1 hmod
      have hmod_k : k₁.1 ≡ k₂.1 [MOD p ^ (m - r)] := by
        change k₁.1 % p ^ (m - r) = k₂.1 % p ^ (m - r)
        have hmul_eq : (k₁.1 * p ^ r) % (p ^ (m - r) * p ^ r) =
            (k₂.1 * p ^ r) % (p ^ (m - r) * p ^ r) := hmod'
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmul_eq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) hmul_eq
      apply Fin.ext
      rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hmod_k
      exact hmod_k
    · rintro ⟨u, hu⟩
      set v : ℕ := ((u : ZMod (p ^ m))).val with hv_def
      have hv_lt : v < p ^ m := ZMod.val_lt _
      have hv_cast : (v : ZMod (p ^ m)) = (u : ZMod (p ^ m)) := ZMod.natCast_zmod_val _
      have hu_cast : ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r)) (u : ZMod (p ^ m)) = 1 := by
        have h1 : ((Units.map (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r))).toMonoidHom u :
            (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1 := by
          rw [hu, Units.val_one]
        exact h1
      have hv_mod_r : v ≡ 1 [MOD p ^ r] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ r))) v, hv_cast, hu_cast]
        simp
      have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
      have hv_rem : v % p ^ r = 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hpr_gt1] at hv_mod_r
        exact hv_mod_r
      set k : ℕ := v / p ^ r
      have hk_lt : k < p ^ (m - r) := by
        have hpow_eq : p ^ m = p ^ (m - r) * p ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        rw [hpow_eq, mul_comm] at hv_lt
        exact Nat.div_lt_of_lt_mul hv_lt
      have hv_eq : 1 + k * p ^ r = v := by
        have hdiv := Nat.mod_add_div v (p ^ r)
        rw [hv_rem, mul_comm (p ^ r) k] at hdiv
        exact hdiv
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change ((ZMod.unitOfCoprime (1 + k * p ^ r) (hcop k) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        (u : ZMod (p ^ m))
      rw [ZMod.coe_unitOfCoprime, hv_eq, hv_cast]
  have hcard_eq : Nat.card (Fin (p ^ (m - r))) = Nat.card (zmodOneUnits p m r hm) :=
    Nat.card_congr (Equiv.ofBijective f hbij)
  rw [← hcard_eq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Bijectivity of the coprime power map `x ↦ x ^ B` on the finite `p`-group
`zmodOneUnits p m r hm = {x : (ZMod (p ^ m))ˣ | x ≡ 1 mod p ^ r}`. -/
theorem coprime_pow_bijective_on_zmod_one_units
    (p m r B : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (hm : r ≤ m) (hB : Nat.Coprime B p) :
    Function.Bijective (fun x : zmodOneUnits p m r hm => x ^ B) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hcard : Nat.card (zmodOneUnits p m r hm) = p ^ (m - r) :=
    card_zmodOneUnits p m r hr hm
  have hpow_one : ∀ x : zmodOneUnits p m r hm, x ^ (p ^ (m - r)) = 1 := by
    have : Fintype (zmodOneUnits p m r hm) := Fintype.ofFinite _
    intro x
    rw [← hcard, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  by_cases hmr : m = r
  · subst hmr
    have htriv : ∀ x : zmodOneUnits p m m hm, x = 1 := by
      intro x
      have hx := hpow_one x
      simpa using hx
    refine ⟨fun x y _ => (htriv x).trans (htriv y).symm, fun y => ⟨1, ?_⟩⟩
    dsimp
    rw [one_pow, htriv y]
  · have hlt : r < m := lt_of_le_of_ne hm (Ne.symm hmr)
    have hgt1 : 1 < p ^ (m - r) := one_lt_pow₀ hp.one_lt (by omega)
    have : NeZero (p ^ (m - r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcop_pow : Nat.Coprime B (p ^ (m - r)) := hB.pow_right (m - r)
    let uB : (ZMod (p ^ (m - r)))ˣ := ZMod.unitOfCoprime B hcop_pow
    let d : ℕ := ((uB⁻¹ : (ZMod (p ^ (m - r)))ˣ) : ZMod (p ^ (m - r))).val
    have hBd_mod : B * d ≡ 1 [MOD p ^ (m - r)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have h1 : (B : ZMod (p ^ (m - r))) = (uB : ZMod (p ^ (m - r))) :=
        (ZMod.coe_unitOfCoprime B hcop_pow).symm
      have h2 : (d : ZMod (p ^ (m - r))) = ((uB⁻¹ : (ZMod (p ^ (m - r)))ˣ) : ZMod (p ^ (m - r))) :=
        ZMod.natCast_zmod_val _
      rw [h1, h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hBd_rem : (B * d) % p ^ (m - r) = 1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at hBd_mod
      exact hBd_mod
    have hBd_eq : B * d = 1 + (B * d / p ^ (m - r)) * p ^ (m - r) := by
      have hdiv := Nat.mod_add_div (B * d) (p ^ (m - r))
      rw [hBd_rem, mul_comm (p ^ (m - r))] at hdiv
      exact hdiv.symm
    have hleft : Function.LeftInverse (fun y : zmodOneUnits p m r hm => y ^ d)
        (fun x : zmodOneUnits p m r hm => x ^ B) := by
      intro x
      dsimp
      rw [← pow_mul, hBd_eq, pow_add, pow_one, mul_comm (_ / _), pow_mul, hpow_one x, one_pow,
        mul_one]
    have hright : Function.RightInverse (fun y : zmodOneUnits p m r hm => y ^ d)
        (fun x : zmodOneUnits p m r hm => x ^ B) := by
      intro y
      dsimp
      rw [← pow_mul, mul_comm d B, hBd_eq, pow_add, pow_one, mul_comm (_ / _), pow_mul,
        hpow_one y, one_pow, mul_one]
    exact ⟨hleft.injective, hright.surjective⟩

end LocalFieldLqSlicing
