module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PFR.TorsionEndgame

/-!
# Characteristic-p L^q-PFR Bridge, Polynomial-Digit Lower Bound & Markov-Pivot Expansion

Finite-scale formalization of the engines for Theorem A2(a) and Proposition A2'(i)-(ii):
1. `lq_subspace_saturation_transfer`: 3-line L^q transfer from a subgroup-saturated
   factor-2 constant level set `A` to `μ * U_H`.
2. `charp_lq_to_pfr_subspace_bridge`: live `teorth/pfr` wiring via `dist_of_X_U_H_le`.
3. `poly_digit_fiber_card_le` & `poly_digit_no_exact_overlaps_lq_lower`: exact linear-kernel
   pigeonhole + Jensen/Hölder L^q lower bound for degree-`≤ B` polynomial digits.
4. `charp_markov_pivot_l2_subspace_expansion` & `charp_poly_digit_singularity_ceiling`:
   sharp `(B + 1)`-separated Markov-pivot subspace-convolution expansion and singularity ceiling.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace LocalFieldLqSlicing

universe uΩ uV

section Section1_LqSubspaceSaturationTransfer

/-- Additive convolution of real-valued functions on a finite abelian group `G`. -/
noncomputable def pfrAddConv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ ν : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, μ y * ν (x - y)

/-- Uniform probability distribution on a subgroup `H ≤ G`. -/
noncomputable def pfrUniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : G → ℝ :=
  letI := Classical.decPred (· ∈ H)
  fun x ↦ if x ∈ H then (Nat.card H : ℝ)⁻¹ else 0

lemma addConv_uniformSubgroup_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (μ : G → ℝ) (H : AddSubgroup G) (x : G) :
    letI := Classical.decPred (· ∈ H)
    pfrAddConv μ (pfrUniformSubgroup H) x =
      (Nat.card H : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : G ↦ y - x ∈ H), μ y := by
  classical
  dsimp only [pfrAddConv, pfrUniformSubgroup]
  have hterm : ∀ y : G,
      μ y * (if x - y ∈ H then (Nat.card H : ℝ)⁻¹ else 0) =
        if y - x ∈ H then (Nat.card H : ℝ)⁻¹ * μ y else 0 := by
    intro y
    have hiff : x - y ∈ H ↔ y - x ∈ H := by
      have hneg : -(x - y) = y - x := by abel
      exact ⟨fun h ↦ hneg ▸ H.neg_mem h, fun h ↦ by
        have : -(y - x) = x - y := by abel
        exact this ▸ H.neg_mem h⟩
    by_cases hy : y - x ∈ H
    · simp [hiff.mpr hy, hy, mul_comm]
    · simp [mt hiff.mp hy, hy]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]

lemma addConv_uniformSubgroup_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (H : AddSubgroup G) (x : G) :
    0 ≤ pfrAddConv μ (pfrUniformSubgroup H) x := by
  classical
  rw [addConv_uniformSubgroup_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun y _ ↦ hμ y)

/-- **Theorem A2(a)(iii) Finite-Scale Engine (3-Line `L^q` Saturation Transfer)**:
On any finite abelian group `G`, if `μ : G → ℝ` is nonnegative, `A : Finset G` is a factor-2
constant level set (`∀ x ∈ A, c / 2 < μ x ∧ μ x ≤ c`), and on a subset of `A` of cardinality
at least `|A| / 2` the coset intersections satisfy `|A ∩ (x + H)| ≥ α * |H|`, then for every
`q > 1` (in fact `0 ≤ q`),
`∑ x : G, (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q ≥ (1 / 2) * (α / 2) ^ q * ∑ x ∈ A, (μ x) ^ q`. -/
theorem lq_subspace_saturation_transfer {G : Type*} [AddCommGroup G] [Fintype G]
    {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (H : AddSubgroup G) (A : Finset G) {c α q : ℝ}
    (hα : 0 ≤ α) (hq : 0 ≤ q)
    (hA_level : ∀ x ∈ A, c / 2 < μ x ∧ μ x ≤ c)
    (hA_sat :
      letI := Classical.decPred (· ∈ H)
      ((A.card : ℝ) / 2) ≤
        ((A.filter (fun x ↦
          α * (Nat.card H : ℝ) ≤ ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ))).card : ℝ)) :
    (1 / 2 : ℝ) * (α / 2) ^ q * (∑ x ∈ A, (μ x) ^ q) ≤
      ∑ x : G, (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q := by
  classical
  by_cases hA_empty : A = ∅
  · subst hA_empty
    simp only [Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun x _ ↦
      Real.rpow_nonneg (addConv_uniformSubgroup_nonneg hμ H x) q
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hc_nonneg : 0 ≤ c := le_trans (hμ x₀) (hA_level x₀ hx₀).2
  have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let Agood : Finset G := A.filter (fun x ↦
    α * (Nat.card H : ℝ) ≤ ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ))
  -- Line 1: pointwise lower bound on Agood
  have hpt : ∀ x ∈ Agood, ((α / 2) * c) ^ q ≤ (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q := by
    intro x hx
    have hsat_x : α * (Nat.card H : ℝ) ≤ ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) :=
      (Finset.mem_filter.mp hx).2
    have hconv_ge : (α / 2) * c ≤ pfrAddConv μ (pfrUniformSubgroup H) x := by
      rw [addConv_uniformSubgroup_eq]
      have hsub : A.filter (fun y ↦ y - x ∈ H) ⊆ Finset.univ.filter (fun y ↦ y - x ∈ H) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
      have hsum1 : ∑ y ∈ A.filter (fun y ↦ y - x ∈ H), μ y ≤
          ∑ y ∈ Finset.univ.filter (fun y ↦ y - x ∈ H), μ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ ↦ hμ y)
      have hsum2 : ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) * (c / 2) ≤
          ∑ y ∈ A.filter (fun y ↦ y - x ∈ H), μ y := by
        calc
          ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) * (c / 2)
            = ∑ _y ∈ A.filter (fun y ↦ y - x ∈ H), (c / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ A.filter (fun y ↦ y - x ∈ H), μ y :=
                Finset.sum_le_sum fun y hy ↦ (hA_level y (Finset.mem_filter.mp hy).1).1.le
      have hmul : (Nat.card H : ℝ)⁻¹ * (α * (Nat.card H : ℝ) * (c / 2)) ≤
          (Nat.card H : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y ↦ y - x ∈ H), μ y := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH_pos.le)
        exact le_trans (mul_le_mul_of_nonneg_right hsat_x (by linarith)) (le_trans hsum2 hsum1)
      have hsimp : (Nat.card H : ℝ)⁻¹ * (α * (Nat.card H : ℝ) * (c / 2)) = (α / 2) * c := by
        field_simp [hH_pos.ne']
      linarith
    exact Real.rpow_le_rpow (by positivity) hconv_ge hq
  -- Line 2: sum over Agood ⊆ univ
  have hsum_good : (Agood.card : ℝ) * ((α / 2) ^ q * c ^ q) ≤
      ∑ x : G, (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q := by
    calc
      (Agood.card : ℝ) * ((α / 2) ^ q * c ^ q)
        = ∑ _x ∈ Agood, ((α / 2) * c) ^ q := by
            rw [Finset.sum_const, nsmul_eq_mul, Real.mul_rpow (by positivity) hc_nonneg]
      _ ≤ ∑ x ∈ Agood, (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q :=
            Finset.sum_le_sum hpt
      _ ≤ ∑ x : G, (pfrAddConv μ (pfrUniformSubgroup H) x) ^ q :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              Real.rpow_nonneg (addConv_uniformSubgroup_nonneg hμ H x) q
  -- Line 3: compare Agood.card ≥ A.card / 2 and ∑_{x ∈ A} μ(x)^q ≤ |A| c^q
  have hsum_A : ∑ x ∈ A, (μ x) ^ q ≤ (A.card : ℝ) * c ^ q := by
    calc
      ∑ x ∈ A, (μ x) ^ q
        ≤ ∑ _x ∈ A, c ^ q :=
            Finset.sum_le_sum fun x hx ↦ Real.rpow_le_rpow (hμ x) (hA_level x hx).2 hq
      _ = (A.card : ℝ) * c ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
  have hgood_ge : (A.card : ℝ) / 2 ≤ (Agood.card : ℝ) := by
    simpa only [Agood] using hA_sat
  have hstep : (1 / 2 : ℝ) * (α / 2) ^ q * ((A.card : ℝ) * c ^ q) ≤
      (Agood.card : ℝ) * ((α / 2) ^ q * c ^ q) := by
    have hcoeff : 0 ≤ (α / 2) ^ q * c ^ q :=
      mul_nonneg (Real.rpow_nonneg (by positivity) q) (Real.rpow_nonneg hc_nonneg q)
    calc
      (1 / 2 : ℝ) * (α / 2) ^ q * ((A.card : ℝ) * c ^ q)
        = ((A.card : ℝ) / 2) * ((α / 2) ^ q * c ^ q) := by ring
      _ ≤ (Agood.card : ℝ) * ((α / 2) ^ q * c ^ q) :=
            mul_le_mul_of_nonneg_right hgood_ge hcoeff
  have hstep0 : (1 / 2 : ℝ) * (α / 2) ^ q * (∑ x ∈ A, (μ x) ^ q) ≤
      (1 / 2 : ℝ) * (α / 2) ^ q * ((A.card : ℝ) * c ^ q) :=
    mul_le_mul_of_nonneg_left hsum_A (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) q))
  exact le_trans (le_trans hstep0 hstep) hsum_good

end Section1_LqSubspaceSaturationTransfer

section Section2_LivePFRBridge

/-- **Theorem A2(a) Live `teorth/pfr` Subspace Bridge**:
Directly invokes `PFR.TorsionEndgame.dist_of_X_U_H_le` (`C_p = 64 * p^3`) on any finite
`p`-torsion abelian group `V` (`p ≥ 2`). Given measurable `V`-valued random variables `X, Y`
with Ruzsa distance `d[X # Y] ≤ δ`, there exists a subgroup `H ≤ V` and a uniform random variable
`U_H` on `H` with explicit Ruzsa distance, quotient entropy concentration, entropy-size, and
heavy-coset lower bounds. -/
theorem charp_lq_to_pfr_subspace_bridge {Ω : Type uΩ} {V : Type uV}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} (hp : 2 ≤ p) (htorsion : ∀ x : V, p • x = 0)
    {X Y : Ω → V} (hX : Measurable X) (hY : Measurable Y)
    {δ : ℝ} (hdist : d[X ; μ # Y ; μ] ≤ δ) :
    ∃ (H : AddSubgroup V) (ΩU : Type uV) (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → V),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set V) U μU ∧
      d[X ; μ # U ; μU] ≤ 64 * (p : ℝ) ^ 3 * d[X ; μ # X ; μ] ∧
      d[X ; μ # U ; μU] ≤ 128 * (p : ℝ) ^ 3 * δ ∧
      d[Y ; μ # U ; μU] ≤ (128 * (p : ℝ) ^ 3 + 1) * δ ∧
      H[(QuotientAddGroup.mk' H) ∘ X ; μ] ≤ 256 * (p : ℝ) ^ 3 * δ ∧
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * (128 * (p : ℝ) ^ 3 + 1) * δ ∧
      |H[X ; μ] - log (Nat.card H)| ≤ 256 * (p : ℝ) ^ 3 * δ ∧
      |H[Y ; μ] - log (Nat.card H)| ≤ 2 * (128 * (p : ℝ) ^ 3 + 1) * δ ∧
      (∃ c : V ⧸ H, rexp (-(256 * (p : ℝ) ^ 3 * δ)) ≤
        (μ.map ((QuotientAddGroup.mk' H) ∘ X)).real {c}) ∧
      (∃ c : V ⧸ H, rexp (-(2 * (128 * (p : ℝ) ^ 3 + 1) * δ)) ≤
        (μ.map ((QuotientAddGroup.mk' H) ∘ Y)).real {c}) := by
  let μX : Measure V := μ.map X
  have hμX_prob : IsProbabilityMeasure μX :=
    ⟨by simp [μX, Measure.map_apply hX MeasurableSet.univ]⟩
  let : MeasureSpace V := ⟨μX⟩
  obtain ⟨H, ΩU, mΩU, hμU, U, hUnif, hU_meas, hd_id_U⟩ :=
    dist_of_X_U_H_le (G := V) hp htorsion (Ω := V) (X := id) measurable_id
  let μU : Measure ΩU := mΩU.volume
  have hId_idX : IdentDistrib (id : V → V) X μX μ :=
    ⟨measurable_id.aemeasurable, hX.aemeasurable, Measure.map_id⟩
  have hd_XU_self : d[X ; μ # U ; μU] ≤ 64 * (p : ℝ) ^ 3 * d[X ; μ # X ; μ] := by
    have h1 : d[(id : V → V) ; μX # U ; μU] = d[X ; μ # U ; μU] :=
      hId_idX.rdist_congr_left hU_meas.aemeasurable
    have h2 : d[(id : V → V) ; μX # (id : V → V) ; μX] = d[X ; μ # X ; μ] :=
      hId_idX.rdist_congr hId_idX
    rw [← h1, ← h2]
    exact hd_id_U
  have hd_XX : d[X ; μ # X ; μ] ≤ 2 * δ := by
    have htri : d[X ; μ # X ; μ] ≤ d[X ; μ # Y ; μ] + d[Y ; μ # X ; μ] :=
      rdist_triangle hX hY hX
    have hsym : d[Y ; μ # X ; μ] = d[X ; μ # Y ; μ] := rdist_symm
    linarith
  have hd_XU : d[X ; μ # U ; μU] ≤ 128 * (p : ℝ) ^ 3 * δ := by
    have hC : (0 : ℝ) ≤ 64 * (p : ℝ) ^ 3 := by positivity
    calc
      d[X ; μ # U ; μU] ≤ 64 * (p : ℝ) ^ 3 * d[X ; μ # X ; μ] := hd_XU_self
      _ ≤ 64 * (p : ℝ) ^ 3 * (2 * δ) := mul_le_mul_of_nonneg_left hd_XX hC
      _ = 128 * (p : ℝ) ^ 3 * δ := by ring
  have hd_YU : d[Y ; μ # U ; μU] ≤ (128 * (p : ℝ) ^ 3 + 1) * δ := by
    have htri : d[Y ; μ # U ; μU] ≤ d[Y ; μ # X ; μ] + d[X ; μ # U ; μU] :=
      rdist_triangle hY hX hU_meas
    have hsym : d[Y ; μ # X ; μ] = d[X ; μ # Y ; μ] := rdist_symm
    linarith
  have hprojX : H[(QuotientAddGroup.mk' H) ∘ X ; μ] ≤ 256 * (p : ℝ) ^ 3 * δ := by
    have h1 := ent_of_proj_le (μ := μ) hX hU_meas (Set.toFinite _) hUnif
    linarith
  have hprojY : H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * (128 * (p : ℝ) ^ 3 + 1) * δ := by
    have h1 := ent_of_proj_le (μ := μ) hY hU_meas (Set.toFinite _) hUnif
    linarith
  have hU_ent : H[U ; μU] = log (Nat.card H) := by
    rw [hUnif.entropy_eq' (Set.toFinite _) hU_meas, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
  have habsX : |H[X ; μ] - log (Nat.card H)| ≤ 256 * (p : ℝ) ^ 3 * δ := by
    rw [← hU_ent]
    exact (diff_ent_le_rdist (μ := μ) (μ' := μU) hX hU_meas).trans (by linarith)
  have habsY : |H[Y ; μ] - log (Nat.card H)| ≤ 2 * (128 * (p : ℝ) ^ 3 + 1) * δ := by
    rw [← hU_ent]
    exact (diff_ent_le_rdist (μ := μ) (μ' := μU) hY hU_meas).trans (by linarith)
  have : MeasurableSingletonClass (V ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hheavyX : ∃ c : V ⧸ H, rexp (-(256 * (p : ℝ) ^ 3 * δ)) ≤
      (μ.map ((QuotientAddGroup.mk' H) ∘ X)).real {c} := by
    have hqX : Measurable ((QuotientAddGroup.mk' H) ∘ X) := .comp .of_discrete hX
    obtain ⟨c, hc⟩ := prob_ge_exp_neg_entropy' (μ := μ) (QuotientAddGroup.mk' H ∘ X) hqX
    have hle : -(256 * (p : ℝ) ^ 3 * δ) ≤ -H[(QuotientAddGroup.mk' H) ∘ X ; μ] := by linarith
    refine ⟨c, le_trans (Real.exp_monotone hle) ?_⟩
    rw [map_measureReal_apply hqX (.singleton c)]
    exact hc
  have hheavyY : ∃ c : V ⧸ H, rexp (-(2 * (128 * (p : ℝ) ^ 3 + 1) * δ)) ≤
      (μ.map ((QuotientAddGroup.mk' H) ∘ Y)).real {c} := by
    have hqY : Measurable ((QuotientAddGroup.mk' H) ∘ Y) := .comp .of_discrete hY
    obtain ⟨c, hc⟩ := prob_ge_exp_neg_entropy' (μ := μ) (QuotientAddGroup.mk' H ∘ Y) hqY
    have hle : -(2 * (128 * (p : ℝ) ^ 3 + 1) * δ) ≤ -H[(QuotientAddGroup.mk' H) ∘ Y ; μ] := by
      linarith
    refine ⟨c, le_trans (Real.exp_monotone hle) ?_⟩
    rw [map_measureReal_apply hqY (.singleton c)]
    exact hc
  exact ⟨H, ΩU, mΩU.toMeasurableSpace, μU, U, hμU, hU_meas, hUnif,
    hd_XU_self, hd_XU, hd_YU, hprojX, hprojY, habsX, habsY, hheavyX, hheavyY⟩

/-- Exact quotient-projection probability mass for a uniform random variable on a finite set `A`. -/
private lemma real_map_quot_uniform_finset {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup V] [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V]
    (H : AddSubgroup V) [DecidableEq (V ⧸ H)] {A : Finset V} {X : Ω → V}
    (hX : Measurable X) (hUnifA : IsUniform A X μ) (c : V ⧸ H) :
    (μ.map ((QuotientAddGroup.mk' H) ∘ X)).real {c} =
      ((A.filter (fun x : V ↦ QuotientAddGroup.mk' H x = c)).card : ℝ) / (A.card : ℝ) := by
  let q := QuotientAddGroup.mk' H
  have : MeasurableSingletonClass (V ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hqX : Measurable (q ∘ X) := .comp .of_discrete hX
  let F : Finset V := A.filter (fun x : V ↦ q x = c)
  have hsub : ⋃ x ∈ F, X ⁻¹' {x} ⊆ (q ∘ X) ⁻¹' {c} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at hω
    rcases hω with ⟨x, hxF, hxω⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, hxω]
    exact (Finset.mem_filter.mp hxF).2
  have hcov : (q ∘ X) ⁻¹' {c} ⊆ (⋃ x ∈ F, X ⁻¹' {x}) ∪ X ⁻¹' (A : Set V)ᶜ := by
    intro ω hωq
    by_cases hmemA : X ω ∈ A
    · left
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      exact ⟨X ω, Finset.mem_filter.mpr ⟨hmemA, hωq⟩, rfl⟩
    · right
      exact hmemA
  have hmeas_union_eq : μ ((q ∘ X) ⁻¹' {c}) = μ (⋃ x ∈ F, X ⁻¹' {x}) := by
    apply le_antisymm
    · calc
        μ ((q ∘ X) ⁻¹' {c})
          ≤ μ ((⋃ x ∈ F, X ⁻¹' {x}) ∪ X ⁻¹' (A : Set V)ᶜ) := measure_mono hcov
        _ ≤ μ (⋃ x ∈ F, X ⁻¹' {x}) + μ (X ⁻¹' (A : Set V)ᶜ) := measure_union_le _ _
        _ = μ (⋃ x ∈ F, X ⁻¹' {x}) := by rw [hUnifA.measure_preimage_compl, add_zero]
    · exact measure_mono hsub
  have hdisj : Set.PairwiseDisjoint (F : Set V) (fun x ↦ X ⁻¹' {x}) := by
    intro x₁ _ x₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [map_measureReal_apply hqX (.singleton c), measureReal_def, hmeas_union_eq,
    measure_biUnion_finset hdisj (fun x _ ↦ hX (.singleton x)),
    ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
  have hterm : ∀ x ∈ F, (μ (X ⁻¹' {x})).toReal = 1 / (A.card : ℝ) := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    simpa [measureReal_def] using hUnifA.measureReal_preimage_of_mem hX hxA
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- **Coset Saturation from Ruzsa Distance to `U_H`**:
If `X` is uniform on a nonempty `A : Finset V`, `U` is uniform on `H : AddSubgroup V`, and
`d[X # U] ≤ D`, then on at least half of `A` the coset intersections satisfy
`|A ∩ (x + H)| ≥ exp(-6 * D) * |H|`. -/
theorem uniform_coset_saturation_of_rdist {Ω ΩU V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩU] {μ : Measure Ω} {μU : Measure ΩU}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [AddCommGroup V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {H : AddSubgroup V} {A : Finset V} (hA : A.Nonempty)
    {X : Ω → V} {U : ΩU → V} (hX : Measurable X) (hU : Measurable U)
    (hUnifA : IsUniform A X μ) (hUnifH : IsUniform (H : Set V) U μU)
    {D : ℝ} (hd : d[X ; μ # U ; μU] ≤ D) :
    letI := Classical.decPred (· ∈ H)
    ((A.card : ℝ) / 2) ≤
      ((A.filter (fun x ↦
        rexp (-6 * D) * (Nat.card H : ℝ) ≤
          ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ))).card : ℝ) := by
  classical
  let q := QuotientAddGroup.mk' H
  let : Fintype (V ⧸ H) := Quotient.fintype _
  have : MeasurableSingletonClass (V ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hD_nonneg : 0 ≤ D := le_trans (rdist_nonneg hX hU) hd
  -- Step 1: Quotient entropy bound and |A| ≥ exp(-2 D) |H|
  have hproj : H[q ∘ X ; μ] ≤ 2 * D :=
    (ent_of_proj_le hX hU (Set.toFinite _) hUnifH).trans (by linarith)
  have hcard_AH : rexp (-2 * D) * (Nat.card H : ℝ) ≤ (A.card : ℝ) := by
    have hX_ent : H[X ; μ] = log (A.card : ℝ) := by
      simpa using hUnifA.entropy_eq' (Set.toFinite (A : Set V)) hX
    have hU_ent : H[U ; μU] = log (Nat.card H) := by
      rw [hUnifH.entropy_eq' (Set.toFinite _) hU, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    have habs : |log (A.card : ℝ) - log (Nat.card H)| ≤ 2 * D := by
      rw [← hX_ent, ← hU_ent]
      exact (diff_ent_le_rdist hX hU).trans (by linarith)
    have hlog_le : -2 * D + log (Nat.card H) ≤ log (A.card : ℝ) := by
      linarith [(neg_le_abs _).trans habs]
    have hexp := Real.exp_monotone hlog_le
    rwa [Real.exp_add, Real.exp_log hH_pos, Real.exp_log hA_pos] at hexp
  -- Step 2: Fiberwise identity ∑_{x ∈ A} g(x) = |A| * H[q ∘ X]
  have hfilt_eq : ∀ x : V,
      A.filter (fun y ↦ y - x ∈ H) = A.filter (fun y ↦ q y = q x) := by
    intro x
    ext y
    simp only [Finset.mem_filter, q, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    constructor
    · rintro ⟨hy, hmem⟩
      refine ⟨hy, ?_⟩
      have : -y + x = -(y - x) := by abel
      rw [this]
      exact H.neg_mem hmem
    · rintro ⟨hy, hmem⟩
      refine ⟨hy, ?_⟩
      have : y - x = -(-y + x) := by abel
      rw [this]
      exact H.neg_mem hmem
  let g : V → ℝ := fun x ↦ -log (((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) / (A.card : ℝ))
  have hg_nonneg : ∀ x ∈ A, 0 ≤ g x := by
    intro x hx
    dsimp only [g]
    have hpos : (0 : ℝ) < ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) := by
      have hmem : x ∈ A.filter (fun y ↦ y - x ∈ H) :=
        Finset.mem_filter.mpr ⟨hx, by simp⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
    have hle : ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le A _
    have hdiv_le : ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) / (A.card : ℝ) ≤ 1 :=
      (div_le_one hA_pos).mpr hle
    have hdiv_pos : 0 < ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) / (A.card : ℝ) :=
      div_pos hpos hA_pos
    linarith [Real.log_nonpos hdiv_pos.le hdiv_le]
  have hsum_g : ∑ x ∈ A, g x = (A.card : ℝ) * H[q ∘ X ; μ] := by
    have h1 : (A.card : ℝ)⁻¹ * ∑ x ∈ A, g x = H[q ∘ X ; μ] := by
      rw [entropy_eq_sum, tsum_fintype, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : V ↦ q x) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [real_map_quot_uniform_finset H hX hUnifA c]
      set Fc := A.filter (fun y : V ↦ q y = c)
      have hcongr : ∀ x ∈ Fc, (A.card : ℝ)⁻¹ * g x =
          (A.card : ℝ)⁻¹ * (-log ((Fc.card : ℝ) / (A.card : ℝ))) := by
        intro x hx
        have hqx : q x = c := (Finset.mem_filter.mp hx).2
        simp only [g, hfilt_eq x, hqx, Fc]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, negMulLog]
      dsimp only [Fc, q]
      ring
    calc
      ∑ x ∈ A, g x = (A.card : ℝ) * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, g x) := by
          field_simp [hA_pos.ne']
      _ = (A.card : ℝ) * H[q ∘ X ; μ] := by rw [h1]
  -- Step 3: Markov inequality on A for Agood := {x ∈ A | g x ≤ 4 * D}
  let Agood : Finset V := A.filter (fun x ↦ g x ≤ 4 * D)
  let Abad : Finset V := A.filter (fun x ↦ ¬(g x ≤ 4 * D))
  have hcard_split : Agood.card + Abad.card = A.card := by
    have hdisj : Disjoint Agood Abad := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
    have hunion : Agood ∪ Abad = A := Finset.filter_union_filter_not_eq (fun x ↦ g x ≤ 4 * D) A
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hgood_half : (A.card : ℝ) / 2 ≤ (Agood.card : ℝ) := by
    rcases eq_or_lt_of_le hD_nonneg with rfl | hD_pos
    · have hsum_le : ∑ x ∈ A, g x ≤ 0 := by
        rw [hsum_g]
        exact mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by linarith)
      have hbad_empty : Abad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
        have hgt : 0 < g x := by simpa [Abad] using (Finset.mem_filter.mp hx).2
        have hle_sum : g x ≤ ∑ y ∈ A, g y :=
          Finset.single_le_sum (fun y hy ↦ hg_nonneg y hy) hxA
        linarith
      have hcard_eq : Agood.card = A.card := by
        rw [hbad_empty, Finset.card_empty, add_zero] at hcard_split
        exact hcard_split
      rw [hcard_eq]
      linarith
    · have hbad_bound : (Abad.card : ℝ) * (4 * D) ≤ (A.card : ℝ) * (2 * D) := by
        calc
          (Abad.card : ℝ) * (4 * D)
            = ∑ _x ∈ Abad, (4 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ Abad, g x := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have := (Finset.mem_filter.mp hx).2
                linarith
          _ ≤ ∑ x ∈ A, g x :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
                  (fun y hy _ ↦ hg_nonneg y hy)
          _ = (A.card : ℝ) * H[q ∘ X ; μ] := hsum_g
          _ ≤ (A.card : ℝ) * (2 * D) := mul_le_mul_of_nonneg_left hproj hA_pos.le
      have hbad_half : (Abad.card : ℝ) ≤ (A.card : ℝ) / 2 := by
        nlinarith
      have hcast : (Agood.card : ℝ) + (Abad.card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast hcard_split
      linarith
  -- Step 4: Every x ∈ Agood has |A ∩ (x + H)| ≥ exp(-6 * D) * |H|
  have hsub : Agood ⊆ A.filter (fun x ↦
      rexp (-6 * D) * (Nat.card H : ℝ) ≤ ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ)) := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hgx : g x ≤ 4 * D := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
    have hpos : (0 : ℝ) < ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) := by
      have hmem : x ∈ A.filter (fun y ↦ y - x ∈ H) := Finset.mem_filter.mpr ⟨hxA, by simp⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
    have hdiv_pos : 0 < ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) / (A.card : ℝ) :=
      div_pos hpos hA_pos
    have hlog : -4 * D ≤ log (((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) / (A.card : ℝ)) := by
      dsimp only [g] at hgx
      linarith
    have hexp := Real.exp_monotone hlog
    rw [Real.exp_log hdiv_pos, le_div_iff₀ hA_pos] at hexp
    calc
      rexp (-6 * D) * (Nat.card H : ℝ)
        = rexp (-4 * D) * (rexp (-2 * D) * (Nat.card H : ℝ)) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; ring
      _ ≤ rexp (-4 * D) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_AH (Real.exp_pos _).le
      _ ≤ ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ) := hexp
  have hcard_mono : (Agood.card : ℝ) ≤
      ((A.filter (fun x ↦
        rexp (-6 * D) * (Nat.card H : ℝ) ≤
          ((A.filter (fun y ↦ y - x ∈ H)).card : ℝ))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hgood_half hcard_mono

/-- **End-to-End Theorem A2(a) Finite-Scale Bridge**:
Combines `charp_lq_to_pfr_subspace_bridge` (live `teorth/pfr`), `uniform_coset_saturation_of_rdist`,
and `lq_subspace_saturation_transfer`: if `μf : V → ℝ` is nonnegative, `A` is a nonempty factor-2
constant level set, `X` is uniform on `A`, and `d[X # Y] ≤ δ`, then there exists a subgroup
`H ≤ V` such that for every `q ≥ 0`,
`∑ x : V, (pfrAddConv μf (pfrUniformSubgroup H) x) ^ q ≥ (1 / 2) * (rexp (-768 * p^3 * δ) / 2) ^ q * ∑ x ∈ A, (μf x) ^ q`. -/
theorem charp_lq_level_set_pfr_transfer {Ω : Type uΩ} {V : Type uV}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} (hp : 2 ≤ p) (htorsion : ∀ x : V, p • x = 0)
    {μf : V → ℝ} (hμf : ∀ x, 0 ≤ μf x)
    {A : Finset V} (hA : A.Nonempty) {c : ℝ}
    (hA_level : ∀ x ∈ A, c / 2 < μf x ∧ μf x ≤ c)
    {X Y : Ω → V} (hX : Measurable X) (hY : Measurable Y)
    (hUnifA : IsUniform A X μ)
    {δ : ℝ} (hdist : d[X ; μ # Y ; μ] ≤ δ) :
    ∃ H : AddSubgroup V, ∀ {q : ℝ}, 0 ≤ q →
      (1 / 2 : ℝ) * (rexp (-768 * (p : ℝ) ^ 3 * δ) / 2) ^ q * (∑ x ∈ A, (μf x) ^ q) ≤
        ∑ x : V, (pfrAddConv μf (pfrUniformSubgroup H) x) ^ q := by
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnifH, _, hd_XU, _⟩ :=
    charp_lq_to_pfr_subspace_bridge hp htorsion hX hY hdist
  refine ⟨H, fun {q} hq ↦ ?_⟩
  have hsat := uniform_coset_saturation_of_rdist hA hX hU_meas hUnifA hUnifH hd_XU
  have heq : -6 * (128 * (p : ℝ) ^ 3 * δ) = -768 * (p : ℝ) ^ 3 * δ := by ring
  rw [heq] at hsat
  exact lq_subspace_saturation_transfer hμf H A (Real.exp_pos _).le hq hA_level hsat

end Section2_LivePFRBridge

section Section3_PolyDigitNoExactOverlaps

/-- Coordinate truncation from `Fin (n + B) → Fin d → ZMod p` to `Fin n → Fin d → ZMod p`. -/
def polyTrunc (n B d p : ℕ) (f : Fin (n + B) → Fin d → ZMod p) : Fin n → Fin d → ZMod p :=
  fun i j ↦ f (Fin.castAdd B i) j

/-- Exact fiber cardinality of `polyTrunc n B d p`: every fiber has cardinality `p ^ (d * B)`. -/
lemma polyTrunc_fiber_card (n B d p : ℕ) [NeZero p]
    (x : Fin n → Fin d → ZMod p) :
    (Finset.univ.filter (fun y : Fin (n + B) → Fin d → ZMod p ↦ polyTrunc n B d p y = x)).card =
      p ^ (d * B) := by
  classical
  have hbij : (Finset.univ.filter (fun y : Fin (n + B) → Fin d → ZMod p ↦
      polyTrunc n B d p y = x)).card = Fintype.card (Fin B → Fin d → ZMod p) := by
    refine Finset.card_bij
      (fun y _ k j ↦ y (Fin.natAdd n k) j)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ htail
      have h1 : polyTrunc n B d p y₁ = x := (Finset.mem_filter.mp hy₁).2
      have h2 : polyTrunc n B d p y₂ = x := (Finset.mem_filter.mp hy₂).2
      ext idx j
      refine Fin.addCases (m := n) (n := B) (fun i ↦ ?_) (fun k ↦ ?_) idx
      · have := congrFun (congrFun (h1.trans h2.symm) i) j
        simpa [polyTrunc] using this
      · exact congrFun (congrFun htail k) j
    · intro z _
      refine ⟨Fin.addCases x z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i j
        simp [polyTrunc]
      · ext k j
        simp
  rw [hbij]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

/-- **Proposition A2'(i) Pigeonhole Lemma**: For any injective coding map
`φ : W → (Fin (n + B) → Fin d → ZMod p)` (no exact overlaps for degree-`≤ B` polynomial digits),
every truncation fiber `{i ∈ W | polyTrunc n B d p (φ i) = x}` has cardinality `≤ p ^ (d * B)`. -/
theorem poly_digit_fiber_card_le {W : Type*} [Fintype W]
    (n B d p : ℕ) [NeZero p]
    (φ : W → (Fin (n + B) → Fin d → ZMod p)) (hφ : Function.Injective φ)
    (x : Fin n → Fin d → ZMod p) :
    (Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x)).card ≤ p ^ (d * B) := by
  have hsub : (Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x)).image φ ⊆
      Finset.univ.filter (fun y : Fin (n + B) → Fin d → ZMod p ↦ polyTrunc n B d p y = x) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  calc
    (Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x)).card
      = ((Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x)).image φ).card :=
          (Finset.card_image_of_injective _ hφ).symm
    _ ≤ (Finset.univ.filter (fun y : Fin (n + B) → Fin d → ZMod p ↦
          polyTrunc n B d p y = x)).card := Finset.card_le_card hsub
    _ = p ^ (d * B) := polyTrunc_fiber_card n B d p x

/-- Finite Hölder/Jensen power-sum inequality: for `q ≥ 1` and nonnegative weights `w` on `S`,
`(∑ i ∈ S, w i) ^ q ≤ |S| ^ (q - 1) * ∑ i ∈ S, (w i) ^ q`. -/
lemma finset_sum_rpow_le_card_rpow_mul_sum {ι : Type*} (S : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ S, w i) ^ q ≤ (S.card : ℝ) ^ (q - 1) * ∑ i ∈ S, (w i) ^ q := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [Real.zero_rpow (by linarith)]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_rpow hq
  have hjensen := hconv.map_sum_le
    (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := w)
    (fun _ _ ↦ inv_nonneg.mpr hS_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne'])
    (fun i hi ↦ hw i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  rw [Real.mul_rpow (inv_nonneg.mpr hS_pos.le) hsum_nonneg] at hjensen
  have hpow_pos : (0 : ℝ) < (S.card : ℝ) ^ q := Real.rpow_pos_of_pos hS_pos q
  have hmul := mul_le_mul_of_nonneg_left hjensen hpow_pos.le
  have hlhs : (S.card : ℝ) ^ q * ((S.card : ℝ)⁻¹ ^ q * (∑ i ∈ S, w i) ^ q) =
      (∑ i ∈ S, w i) ^ q := by
    rw [← mul_assoc, ← Real.mul_rpow hS_pos.le (inv_nonneg.mpr hS_pos.le),
      mul_inv_cancel₀ hS_pos.ne', Real.one_rpow, one_mul]
  have hrhs : (S.card : ℝ) ^ q * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (w i) ^ q) =
      (S.card : ℝ) ^ (q - 1) * ∑ i ∈ S, (w i) ^ q := by
    rw [← mul_assoc, Real.rpow_sub hS_pos, Real.rpow_one, div_eq_mul_inv]
  rwa [hlhs, hrhs] at hmul

/-- **Proposition A2'(i) Exact `L^q` Lower Bound (Zero `ψ_min` Hypothesis)**:
For any injective coding map `φ : W → (Fin (n + B) → Fin d → ZMod p)`, nonnegative weights
`w : W → ℝ`, and `q ≥ 1`,
`∑ x, (∑_{i : polyTrunc (φ i) = x} w i) ^ q ≤ (p ^ (d * B)) ^ (q - 1) * ∑ i : W, (w i) ^ q`. -/
theorem poly_digit_no_exact_overlaps_lq_lower {W : Type*} [Fintype W]
    (n B d p : ℕ) [NeZero p]
    (φ : W → (Fin (n + B) → Fin d → ZMod p)) (hφ : Function.Injective φ)
    {w : W → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ x : Fin n → Fin d → ZMod p,
      (∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), w i) ^ q ≤
        ((p : ℝ) ^ (d * B)) ^ (q - 1) * ∑ i : W, (w i) ^ q := by
  have hfiber : ∀ x : Fin n → Fin d → ZMod p,
      (∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), w i) ^ q ≤
        ((p : ℝ) ^ (d * B)) ^ (q - 1) *
          ∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), (w i) ^ q := by
    intro x
    let S : Finset W := Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x)
    have hcard : (S.card : ℝ) ≤ (p : ℝ) ^ (d * B) := by
      exact_mod_cast poly_digit_fiber_card_le n B d p φ hφ x
    have hpow : (S.card : ℝ) ^ (q - 1) ≤ ((p : ℝ) ^ (d * B)) ^ (q - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, (w i) ^ q :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hw i) q
    exact le_trans (finset_sum_rpow_le_card_rpow_mul_sum S (fun i _ ↦ hw i) hq)
      (mul_le_mul_of_nonneg_right hpow hsum_nonneg)
  calc
    ∑ x : Fin n → Fin d → ZMod p,
        (∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), w i) ^ q
      ≤ ∑ x : Fin n → Fin d → ZMod p,
          ((p : ℝ) ^ (d * B)) ^ (q - 1) *
            ∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), (w i) ^ q :=
        Finset.sum_le_sum fun x _ ↦ hfiber x
    _ = ((p : ℝ) ^ (d * B)) ^ (q - 1) *
          ∑ x : Fin n → Fin d → ZMod p,
            ∑ i ∈ Finset.univ.filter (fun i : W ↦ polyTrunc n B d p (φ i) = x), (w i) ^ q := by
        rw [Finset.mul_sum]
    _ = ((p : ℝ) ^ (d * B)) ^ (q - 1) * ∑ i : W, (w i) ^ q := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

end Section3_PolyDigitNoExactOverlaps

section Section4_MarkovPivotExpansion

/-- Standard coordinate basis vector at `a = (k, l) : Fin m × Fin d` in `Fin m → Fin d → ZMod p`. -/
def coordVec (m d p : ℕ) (a : Fin m × Fin d) : Fin m → Fin d → ZMod p :=
  fun k l ↦ if k = a.1 ∧ l = a.2 then 1 else 0

/-- Coordinate subspace spanned by `{coordVec a | a ∈ S}`. -/
def coordSubspace (m d p : ℕ) (S : Finset (Fin m × Fin d)) :
    Submodule (ZMod p) (Fin m → Fin d → ZMod p) :=
  Submodule.span (ZMod p) ((coordVec m d p) '' (S : Set (Fin m × Fin d)))

private lemma coordVec_sum_apply {m d p : ℕ} (S : Finset (Fin m × Fin d))
    (c : Fin m × Fin d → ZMod p) (k : Fin m) (l : Fin d) :
    (∑ a ∈ S, c a • coordVec m d p a) k l = if (k, l) ∈ S then c (k, l) else 0 := by
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases h : (k, l) ∈ S
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (k, l)]
    · simp [coordVec]
    · intro a _ hne
      have hne' : ¬(k = a.1 ∧ l = a.2) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm h2.symm)
      simp [coordVec, hne']
    · intro hnot; exact (hnot h).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hne' : ¬(k = a.1 ∧ l = a.2) := by
      rintro ⟨h1, h2⟩
      exact h (by rwa [h1, h2])
    simp [coordVec, hne']

private lemma eq_sum_coordVec {m d p : ℕ} (ξ : Fin m → Fin d → ZMod p) :
    ξ = ∑ a : Fin m × Fin d, ξ a.1 a.2 • coordVec m d p a := by
  ext k l
  rw [coordVec_sum_apply]
  simp

private lemma mem_coordSubspace_iff {m d p : ℕ} [Fact p.Prime]
    (S : Finset (Fin m × Fin d)) (v : Fin m → Fin d → ZMod p) :
    v ∈ coordSubspace m d p S ↔ ∀ k l, (k, l) ∉ S → v k l = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun w _ ↦ ∀ k l, (k, l) ∉ S → w k l = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, ha, rfl⟩ k l hnot
      have hne : ¬(k = a.1 ∧ l = a.2) := by
        rintro ⟨rfl, rfl⟩; exact hnot ha
      simp [coordVec, hne]
    · intro _ _ _; rfl
    · intro x y _ _ hx hy k l hnot
      simp [hx k l hnot, hy k l hnot]
    · intro c x _ hx k l hnot
      simp [hx k l hnot]
  · intro hv
    have heq : v = ∑ a ∈ S, v a.1 a.2 • coordVec m d p a := by
      ext k l
      rw [coordVec_sum_apply]
      by_cases h : (k, l) ∈ S
      · simp [h]
      · simp [h, hv k l h]
    rw [heq]
    refine Submodule.sum_mem _ fun a ha ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

private lemma finrank_coordSubspace (m d p : ℕ) [Fact p.Prime]
    (S : Finset (Fin m × Fin d)) :
    Module.finrank (ZMod p) (coordSubspace m d p S) = S.card := by
  let toCoord : coordSubspace m d p S →ₗ[ZMod p] (↥S → ZMod p) := {
    toFun := fun v a ↦ v.1 a.1.1 a.1.2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }
  have hinj : Function.Injective toCoord := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    ext k l
    by_cases h : (k, l) ∈ S
    · exact congrFun hEq ⟨(k, l), h⟩
    · rw [(mem_coordSubspace_iff S v₁.1).mp v₁.2 k l h,
        (mem_coordSubspace_iff S v₂.1).mp v₂.2 k l h]
  have hsurj : Function.Surjective toCoord := by
    intro u
    let v : Fin m → Fin d → ZMod p := fun k l ↦ if h : (k, l) ∈ S then u ⟨(k, l), h⟩ else 0
    have hv : v ∈ coordSubspace m d p S := by
      rw [mem_coordSubspace_iff]
      intro k l hnot
      simp [v, hnot]
    refine ⟨⟨v, hv⟩, ?_⟩
    ext a
    simp [toCoord, v, a.2]
  let equiv := LinearEquiv.ofBijective toCoord ⟨hinj, hsurj⟩
  rw [equiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- **RREF Pivot Graph Existence**:
For any `𝔽_p`-subspace `W ≤ (Fin m → Fin d → ZMod p)` (`p` prime), there exists a set of pivot
coordinates `P : Finset (Fin m × Fin d)` of cardinality `m * d - finrank W` (the codimension of `W`)
such that `W` is complementary to `coordSubspace m d p P` and is the graph of a linear map
`L_map : (↥Pᶜ → ZMod p) →ₗ[ZMod p] (Fin m → Fin d → ZMod p)` determining all coordinates from `Pᶜ`. -/
theorem submodule_exists_pivot_graph (m d p : ℕ) [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → Fin d → ZMod p)) :
    ∃ (P : Finset (Fin m × Fin d))
      (L_map : (↥(Pᶜ : Finset (Fin m × Fin d)) → ZMod p) →ₗ[ZMod p] (Fin m → Fin d → ZMod p)),
      P.card + Module.finrank (ZMod p) W = m * d ∧
      W ⊓ coordSubspace m d p P = ⊥ ∧
      W ⊔ coordSubspace m d p P = ⊤ ∧
      (∀ u, L_map u ∈ W) ∧
      (∀ u (a : ↥(Pᶜ : Finset (Fin m × Fin d))), L_map u a.1.1 a.1.2 = u a) ∧
      (∀ w ∈ W, L_map (fun a ↦ w a.1.1 a.1.2) = w) := by
  classical
  let good : Finset (Finset (Fin m × Fin d)) :=
    Finset.univ.filter (fun S ↦ W ⊓ coordSubspace m d p S = ⊥)
  have hgood_ne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [coordSubspace]
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image good Finset.card hgood_ne
  have hP_inf : W ⊓ coordSubspace m d p P = ⊥ := (Finset.mem_filter.mp hP_mem).2
  have hP_sup : W ⊔ coordSubspace m d p P = ⊤ := by
    rw [eq_top_iff]
    intro ξ _
    rw [eq_sum_coordVec ξ]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
    by_cases ha : a ∈ P
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, ha, rfl⟩)
    · have hnot_good : insert a P ∉ good := by
        intro hmem
        have hle := hP_max (insert a P) hmem
        rw [Finset.card_insert_of_notMem ha] at hle
        omega
      have hne_bot : W ⊓ coordSubspace m d p (insert a P) ≠ ⊥ := by
        intro hbot
        exact hnot_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩)
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hwW : w ∈ W := hw_mem.1
      have hwE : w ∈ coordSubspace m d p (insert a P) := hw_mem.2
      have hw_split : w = w a.1 a.2 • coordVec m d p a +
          ∑ b ∈ P, w b.1 b.2 • coordVec m d p b := by
        ext k l
        have hzero := (mem_coordSubspace_iff (insert a P) w).mp hwE k l
        rw [Pi.add_apply, Pi.add_apply, coordVec_sum_apply]
        by_cases hkl : (k, l) = a
        · subst hkl
          have hnot : (k, l) ∉ P := ha
          simp [coordVec, hnot]
        · have hne' : ¬(k = a.1 ∧ l = a.2) := by
            rintro ⟨h1, h2⟩; exact hkl (Prod.ext h1 h2)
          by_cases hmemP : (k, l) ∈ P
          · simp [coordVec, hne', hmemP]
          · have hnotin : (k, l) ∉ insert a P := by
              simp [Finset.mem_insert, hkl, hmemP]
            simp [coordVec, hne', hmemP, hzero hnotin]
      let u : Fin m → Fin d → ZMod p := ∑ b ∈ P, w b.1 b.2 • coordVec m d p b
      have huE : u ∈ coordSubspace m d p P :=
        Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hc_ne : w a.1 a.2 ≠ 0 := by
        intro hc0
        have hwu : w = u := by simpa [u, hc0] using hw_split
        have hw_bot : w ∈ W ⊓ coordSubspace m d p P := ⟨hwW, hwu ▸ huE⟩
        rw [hP_inf, Submodule.mem_bot] at hw_bot
        exact hw_ne hw_bot
      have hcoord_eq : coordVec m d p a = (w a.1 a.2)⁻¹ • w + (-(w a.1 a.2)⁻¹) • u := by
        have h1 : w - u = w a.1 a.2 • coordVec m d p a := by
          nth_rw 1 [hw_split]
          dsimp only [u]
          abel
        have h2 := congrArg (fun x ↦ (w a.1 a.2)⁻¹ • x) h1
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
        rw [← h2, smul_sub, sub_eq_add_neg, neg_smul]
      rw [hcoord_eq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hwW) (Submodule.smul_mem _ _ huE)
  have hfinrank : P.card + Module.finrank (ZMod p) W = m * d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (coordSubspace m d p P)
    rw [hP_sup, hP_inf, finrank_top, finrank_bot, add_zero, finrank_coordSubspace] at hsum
    have htop : Module.finrank (ZMod p) (Fin m → Fin d → ZMod p) = m * d := by
      simp [Module.finrank_pi_fintype]
    omega
  -- Construct L_map via bijection W ≃ₗ[ZMod p] (Pᶜ → ZMod p)
  let res : W →ₗ[ZMod p] (↥(Pᶜ : Finset (Fin m × Fin d)) → ZMod p) := {
    toFun := fun w a ↦ w.1 a.1.1 a.1.2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_zero : ∀ k l, (k, l) ∉ P → w.1 k l = 0 := by
      intro k l hnot
      have hmemc : (k, l) ∈ (Pᶜ : Finset (Fin m × Fin d)) := Finset.mem_compl.mpr hnot
      exact congrFun hw ⟨(k, l), hmemc⟩
    have hwE : w.1 ∈ coordSubspace m d p P := (mem_coordSubspace_iff P w.1).mpr hw_zero
    have hw_bot : w.1 ∈ W ⊓ coordSubspace m d p P := ⟨w.2, hwE⟩
    rw [hP_inf, Submodule.mem_bot] at hw_bot
    exact Subtype.ext hw_bot
  have hres_surj : Function.Surjective res := by
    intro u
    let v : Fin m → Fin d → ZMod p :=
      ∑ a : ↥(Pᶜ : Finset (Fin m × Fin d)), u a • coordVec m d p a.1
    have hv_mem : v ∈ W ⊔ coordSubspace m d p P := hP_sup ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv_mem with ⟨w, hwW, y, hyE, hwvy⟩
    refine ⟨⟨w, hwW⟩, ?_⟩
    ext a
    have hy0 : y a.1.1 a.1.2 = 0 :=
      (mem_coordSubspace_iff P y).mp hyE a.1.1 a.1.2 (Finset.mem_compl.mp a.2)
    have hv_a : v a.1.1 a.1.2 = u a := by
      dsimp only [v]
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
      · simp [coordVec]
      · intro b _ hne
        have hne' : ¬(a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := by
          rintro ⟨h1, h2⟩
          exact hne (Subtype.ext (Prod.ext h1.symm h2.symm))
        simp [coordVec, hne']
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    have hsum_a := congrFun (congrFun hwvy a.1.1) a.1.2
    simp only [Pi.add_apply, hy0, add_zero] at hsum_a
    exact hsum_a.trans hv_a
  let e : W ≃ₗ[ZMod p] (↥(Pᶜ : Finset (Fin m × Fin d)) → ZMod p) :=
    LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let L_map : (↥(Pᶜ : Finset (Fin m × Fin d)) → ZMod p) →ₗ[ZMod p] (Fin m → Fin d → ZMod p) :=
    W.subtype.comp e.symm.toLinearMap
  refine ⟨P, L_map, hfinrank, hP_inf, hP_sup, ?_, ?_, ?_⟩
  · intro u; exact (e.symm u).2
  · intro u a
    have h1 : res (e.symm u) = u := e.apply_symm_apply u
    exact congrFun h1 a
  · intro w hw
    have h1 : e.symm (res ⟨w, hw⟩) = ⟨w, hw⟩ := e.symm_apply_apply ⟨w, hw⟩
    exact congrArg Subtype.val h1

/-- **`(B + 1)`-Separated Block Thinning**:
From any set of pivot coordinates `P : Finset (Fin m × Fin d)`, extract a subset `P' ⊆ P` with
`P.card ≤ (B + 1) * d * P'.card` whose block indices are pairwise at distance `≥ B + 1`
(obtained by pigeonhole on `(k mod (B + 1), l)`). -/
theorem pivot_block_thinning_B_plus_one (m d B : ℕ) (P : Finset (Fin m × Fin d)) :
    ∃ P' ⊆ P,
      P.card ≤ (B + 1) * d * P'.card ∧
      ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
        a.1.val + (B + 1) ≤ b.1.val ∨ b.1.val + (B + 1) ≤ a.1.val := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨∅, Finset.empty_subset P, ?_, by simp⟩
    have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a _ ↦ Fin.elim0 a.2
    simp [hP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let col : Fin m × Fin d → Fin (B + 1) × Fin d :=
    fun a ↦ (⟨a.1.val % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩, a.2)
  have huniv_ne : (Finset.univ : Finset (Fin (B + 1) × Fin d)).Nonempty :=
    ⟨(⟨0, Nat.succ_pos B⟩, ⟨0, hd_pos⟩), Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (B + 1) × Fin d))
    (fun c ↦ (P.filter (fun a ↦ col a = c)).card) huniv_ne
  let P' : Finset (Fin m × Fin d) := P.filter (fun a ↦ col a = c₀)
  refine ⟨P', Finset.filter_subset _ P, ?_, ?_⟩
  · have hsum : ∑ c : Fin (B + 1) × Fin d, (P.filter (fun a ↦ col a = c)).card = P.card := by
      have h := Finset.sum_fiberwise_of_maps_to (s := P)
        (t := (Finset.univ : Finset (Fin (B + 1) × Fin d)))
        (g := col) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
      simpa using h
    have hle : ∑ c : Fin (B + 1) × Fin d, (P.filter (fun a ↦ col a = c)).card ≤
        ∑ _c : Fin (B + 1) × Fin d, P'.card :=
      Finset.sum_le_sum fun c hc ↦ hc₀_max c hc
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul] at hle
    exact hle
  · intro a ha b hb hne
    have hca : col a = c₀ := (Finset.mem_filter.mp ha).2
    have hcb : col b = c₀ := (Finset.mem_filter.mp hb).2
    have hcol_eq : col a = col b := hca.trans hcb.symm
    have hl_eq : a.2 = b.2 := congrArg (fun x : Fin (B + 1) × Fin d ↦ x.2) hcol_eq
    have hk_ne : a.1.val ≠ b.1.val := by
      intro hval
      exact hne (Prod.ext (Fin.ext hval) hl_eq)
    have hmod : a.1.val % (B + 1) = b.1.val % (B + 1) :=
      congrArg (fun x ↦ x.1.val) hcol_eq
    have ha_div := Nat.div_add_mod a.1.val (B + 1)
    have hb_div := Nat.div_add_mod b.1.val (B + 1)
    have hq_ne : a.1.val / (B + 1) ≠ b.1.val / (B + 1) := by
      intro hq
      apply hk_ne
      rw [← ha_div, ← hb_div, hq, hmod]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · left
      have hmul : (B + 1) * (a.1.val / (B + 1) + 1) ≤ (B + 1) * (b.1.val / (B + 1)) :=
        Nat.mul_le_mul_left (B + 1) hlt
      rw [mul_add, mul_one] at hmul
      omega
    · right
      have hmul : (B + 1) * (b.1.val / (B + 1) + 1) ≤ (B + 1) * (a.1.val / (B + 1)) :=
        Nat.mul_le_mul_left (B + 1) hgt
      rw [mul_add, mul_one] at hmul
      omega

/-- Width-`(B + 1)` polynomial-digit Fourier window at index `j : Fin m`. -/
def polyWindow (m d p B : ℕ) (ξ : Fin m → Fin d → ZMod p) (j : Fin m) :
    Fin (B + 1) → Fin d → ZMod p :=
  fun r l ↦ if h : j.val + r.val < m then ξ ⟨j.val + r.val, h⟩ l else 0

/-- Factorized product weight `Φ(ξ) = ∏ j : Fin m, ψ j (polyWindow m d p B ξ j)`. -/
def polyProdWeight (m d p B : ℕ)
    (ψ : Fin m → (Fin (B + 1) → Fin d → ZMod p) → ℝ)
    (ξ : Fin m → Fin d → ZMod p) : ℝ :=
  ∏ j : Fin m, ψ j (polyWindow m d p B ξ j)

/-- Window influence neighborhood `J(k) = {j : Fin m | j ≤ k ≤ j + B}` of coordinate block `k`. -/
private def winNbr (m B : ℕ) (k : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val ∧ k.val ≤ j.val + B)

private lemma winNbr_card_le (m B : ℕ) (k : Fin m) : (winNbr m B k).card ≤ B + 1 := by
  have hcard : (winNbr m B k).card =
      ((winNbr m B k).image (fun j : Fin m ↦ k.val - j.val)).card := by
    symm
    refine Finset.card_image_of_injOn ?_
    intro j₁ hj₁ j₂ hj₂ hEq
    dsimp only at hEq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by omega)
  have hsub : (winNbr m B k).image (fun j : Fin m ↦ k.val - j.val) ⊆ Finset.range (B + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  rw [hcard]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (B + 1))

private lemma winNbr_disjoint_of_sep {m B : ℕ} {k₁ k₂ : Fin m}
    (hsep : k₁.val + (B + 1) ≤ k₂.val ∨ k₂.val + (B + 1) ≤ k₁.val) :
    Disjoint (winNbr m B k₁) (winNbr m B k₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 := (Finset.mem_filter.mp hj₁).2
  have h2 := (Finset.mem_filter.mp hj₂).2
  omega

private lemma polyWindow_congr_of_notMem {m d p B : ℕ}
    {ξ₁ ξ₂ : Fin m → Fin d → ZMod p} {j : Fin m}
    (hagree : ∀ k : Fin m, j ∈ winNbr m B k → ∀ l : Fin d, ξ₁ k l = ξ₂ k l) :
    polyWindow m d p B ξ₁ j = polyWindow m d p B ξ₂ j := by
  ext r l
  dsimp only [polyWindow]
  split_ifs with h
  · refine hagree ⟨j.val + r.val, h⟩ ?_ l
    simp only [winNbr, Finset.mem_filter, Finset.mem_univ, true_and]
    have := r.isLt
    omega
  · rfl

private lemma finset_prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hps hga

private lemma markov_pivot_addMap_inj {m d p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → Fin d → ZMod p))
    (P' : Finset (Fin m × Fin d))
    (hinf : W ⊓ coordSubspace m d p P' = ⊥) :
    Function.Injective (fun x : ↥W × (↥P' → ZMod p) ↦
      x.1.1 + ∑ a : ↥P', x.2 a • coordVec m d p a.1) := by
  rintro ⟨w₁, δ₁⟩ ⟨w₂, δ₂⟩ hEq
  dsimp only at hEq
  let u : Fin m → Fin d → ZMod p := ∑ a : ↥P', (δ₂ a - δ₁ a) • coordVec m d p a.1
  have hdiff : w₁.1 - w₂.1 = u := by
    have : w₁.1 - w₂.1 = (∑ a : ↥P', δ₂ a • coordVec m d p a.1) -
        (∑ a : ↥P', δ₁ a • coordVec m d p a.1) :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hEq)
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ (sub_smul (δ₂ a) (δ₁ a) _).symm
  have huE : u ∈ coordSubspace m d p P' :=
    Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, a.2, rfl⟩)
  have hbot : w₁.1 - w₂.1 ∈ W ⊓ coordSubspace m d p P' := ⟨W.sub_mem w₁.2 w₂.2, hdiff ▸ huE⟩
  rw [hinf, Submodule.mem_bot] at hbot
  have hw_eq : w₁ = w₂ := Subtype.ext (sub_eq_zero.mp hbot)
  have hu0 : u = 0 := hdiff.symm.trans hbot
  have hδ_eq : δ₁ = δ₂ := by
    ext a
    have hval := congrFun (congrFun hu0 a.1.1) a.1.2
    have hsum_a : u a.1.1 a.1.2 = δ₂ a - δ₁ a := by
      dsimp only [u]
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
      · simp [coordVec]
      · intro b _ hne
        have hne' : ¬(a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := by
          rintro ⟨h1, h2⟩
          exact hne (Subtype.ext (Prod.ext h1.symm h2.symm))
        simp [coordVec, hne']
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    exact (sub_eq_zero.mp (hsum_a.symm.trans hval)).symm
  exact Prod.ext hw_eq hδ_eq

private lemma markov_pivot_per_point_bound {m d p B : ℕ} [Fact p.Prime]
    (P' : Finset (Fin m × Fin d))
    (hsep : ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
      a.1.val + (B + 1) ≤ b.1.val ∨ b.1.val + (B + 1) ≤ a.1.val)
    (ψ : Fin m → (Fin (B + 1) → Fin d → ZMod p) → ℝ)
    {ψ_min : ℝ} (hψ_min0 : 0 ≤ ψ_min) (hψ_min1 : ψ_min ≤ 1)
    (hψ : ∀ j u, ψ_min ≤ ψ j u ∧ ψ j u ≤ 1)
    (w : Fin m → Fin d → ZMod p) :
    (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card * polyProdWeight m d p B ψ w ≤
      ∑ δ : ↥P' → ZMod p,
        polyProdWeight m d p B ψ (w + ∑ a : ↥P', δ a • coordVec m d p a.1) := by
  have hp_ge1 : 1 ≤ p := Nat.Prime.one_le (Fact.out : Nat.Prime p)
  have hdisj : Set.PairwiseDisjoint (P' : Set (Fin m × Fin d)) (fun a ↦ winNbr m B a.1) := by
    intro a ha b hb hne
    exact winNbr_disjoint_of_sep (hsep a ha b hb hne)
  let J_all : Finset (Fin m) := P'.biUnion (fun a ↦ winNbr m B a.1)
  let J_rest : Finset (Fin m) := Finset.univ \ J_all
  have hpart_disj : Disjoint J_rest J_all := Finset.sdiff_disjoint
  have hpart_union : J_rest ∪ J_all = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  let restProd : ℝ := ∏ j ∈ J_rest, ψ j (polyWindow m d p B w j)
  have hrest_nonneg : 0 ≤ restProd :=
    Finset.prod_nonneg fun j _ ↦ le_trans hψ_min0 (hψ j _).1
  let g : ↥P' → ZMod p → ℝ := fun a t ↦
    ∏ j ∈ winNbr m B a.1.1, ψ j (polyWindow m d p B (w + t • coordVec m d p a.1) j)
  have hfactor : ∀ δ : ↥P' → ZMod p,
      polyProdWeight m d p B ψ (w + ∑ a : ↥P', δ a • coordVec m d p a.1) =
        restProd * ∏ a : ↥P', g a (δ a) := by
    intro δ
    dsimp only [polyProdWeight]
    rw [← hpart_union, Finset.prod_union hpart_disj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      congr 1
      refine polyWindow_congr_of_notMem fun k hjk l ↦ ?_
      rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      have hzero : ∑ a : ↥P', (δ a • coordVec m d p a.1) k l = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : ¬(k = a.1.1 ∧ l = a.1.2) := by
          rintro ⟨rfl, rfl⟩
          have hj_in : j ∈ J_all := Finset.mem_biUnion.mpr ⟨a.1, a.2, hjk⟩
          exact (Finset.mem_sdiff.mp hj).2 hj_in
        simp [coordVec, hne]
      rw [hzero, add_zero]
    · rw [Finset.prod_biUnion hdisj, ← Finset.prod_coe_sort P']
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      congr 1
      refine polyWindow_congr_of_notMem fun k hjk l ↦ ?_
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
      congr 1
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
      · intro b _ hne
        have hne' : ¬(k = b.1.1 ∧ l = b.1.2) := by
          rintro ⟨rfl, rfl⟩
          have hdisj_ab := hdisj a.2 b.2 (fun h ↦ hne (Subtype.ext h.symm))
          exact (Finset.disjoint_left.mp hdisj_ab) hj hjk
        simp [coordVec, hne']
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  have hsum_eq : ∑ δ : ↥P' → ZMod p,
      polyProdWeight m d p B ψ (w + ∑ a : ↥P', δ a • coordVec m d p a.1) =
        restProd * ∏ a : ↥P', ∑ t : ZMod p, g a t := by
    simp_rw [hfactor, ← Finset.mul_sum, Fintype.prod_sum]
  have hsingle : ∀ a : ↥P',
      (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) * g a 0 ≤ ∑ t : ZMod p, g a t := by
    intro a
    have hg0_le1 : g a 0 ≤ 1 :=
      (finset_prod_le_prod_nonneg (winNbr m B a.1.1)
        (fun j _ ↦ le_trans hψ_min0 (hψ j _).1)
        (fun j _ ↦ (hψ j _).2)).trans_eq (by simp)
    have hg_ge : ∀ t : ZMod p, ψ_min ^ (B + 1) ≤ g a t := by
      intro t
      calc
        ψ_min ^ (B + 1)
          ≤ ψ_min ^ (winNbr m B a.1.1).card :=
            pow_le_pow_of_le_one hψ_min0 hψ_min1 (winNbr_card_le m B a.1.1)
        _ = ∏ _j ∈ winNbr m B a.1.1, ψ_min := by rw [Finset.prod_const]
        _ ≤ ∏ j ∈ winNbr m B a.1.1,
              ψ j (polyWindow m d p B (w + t • coordVec m d p a.1) j) :=
            finset_prod_le_prod_nonneg (winNbr m B a.1.1)
              (fun _ _ ↦ hψ_min0) (fun j _ ↦ (hψ j _).1)
    have hsplit : ∑ t : ZMod p, g a t = g a 0 + ∑ t ∈ Finset.univ.erase (0 : ZMod p), g a t :=
      (Finset.add_sum_erase Finset.univ (g a) (Finset.mem_univ 0)).symm
    rw [hsplit]
    have hrest_ge : ((p : ℝ) - 1) * (ψ_min ^ (B + 1) * g a 0) ≤
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), g a t := by
      have hcard_erase : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) = (p : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
          Nat.cast_sub hp_ge1, Nat.cast_one]
      calc
        ((p : ℝ) - 1) * (ψ_min ^ (B + 1) * g a 0)
          = ∑ _t ∈ Finset.univ.erase (0 : ZMod p), (ψ_min ^ (B + 1) * g a 0) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
        _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), g a t := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hmul : ψ_min ^ (B + 1) * g a 0 ≤ ψ_min ^ (B + 1) * 1 :=
                mul_le_mul_of_nonneg_left hg0_le1 (pow_nonneg hψ_min0 _)
              linarith [hg_ge t]
    linarith
  have hprod_le : (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card *
      ∏ a : ↥P', g a 0 ≤ ∏ a : ↥P', ∑ t : ZMod p, g a t := by
    have hconst : (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card =
        ∏ _a : ↥P', (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_nonneg Finset.univ ?_ (fun a _ ↦ hsingle a)
    intro a _
    have hp_sub : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
      linarith
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ ↦ le_trans hψ_min0 (hψ j _).1)
  have h0 : w + ∑ a : ↥P', (0 : ZMod p) • coordVec m d p a.1 = w := by simp
  have hΦw : polyProdWeight m d p B ψ w = restProd * ∏ a : ↥P', g a 0 := by
    rw [← h0]
    exact hfactor (fun _ ↦ 0)
  rw [hsum_eq, hΦw]
  calc
    (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card * (restProd * ∏ a : ↥P', g a 0)
      = restProd * ((1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card * ∏ a : ↥P', g a 0) := by
          ring
    _ ≤ restProd * ∏ a : ↥P', ∑ t : ZMod p, g a t :=
          mul_le_mul_of_nonneg_left hprod_le hrest_nonneg

/-- Core Markov-pivot expansion for ANY `(B + 1)`-separated subset `P'` complementary to `W`. -/
lemma markov_pivot_expansion_of_separated {m d p B : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → Fin d → ZMod p)) [Fintype ↥W]
    (P' : Finset (Fin m × Fin d))
    (hinf : W ⊓ coordSubspace m d p P' = ⊥)
    (hsep : ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
      a.1.val + (B + 1) ≤ b.1.val ∨ b.1.val + (B + 1) ≤ a.1.val)
    (ψ : Fin m → (Fin (B + 1) → Fin d → ZMod p) → ℝ)
    {ψ_min : ℝ} (hψ_min0 : 0 ≤ ψ_min) (hψ_min1 : ψ_min ≤ 1)
    (hψ : ∀ j u, ψ_min ≤ ψ j u ∧ ψ j u ≤ 1) :
    (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card *
        ∑ w : W, polyProdWeight m d p B ψ w.1 ≤
      ∑ ξ : Fin m → Fin d → ZMod p, polyProdWeight m d p B ψ ξ := by
  have hΦ_nonneg : ∀ ξ, 0 ≤ polyProdWeight m d p B ψ ξ := fun ξ ↦
    Finset.prod_nonneg fun j _ ↦ le_trans hψ_min0 (hψ j _).1
  let addMap : ↥W × (↥P' → ZMod p) → (Fin m → Fin d → ZMod p) :=
    fun x ↦ x.1.1 + ∑ a : ↥P', x.2 a • coordVec m d p a.1
  have hadd_inj : Function.Injective addMap := markov_pivot_addMap_inj W P' hinf
  have hstep1 :
      (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card *
          ∑ w : W, polyProdWeight m d p B ψ w.1 ≤
        ∑ w : W, ∑ δ : ↥P' → ZMod p, polyProdWeight m d p B ψ (addMap (w, δ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦
      markov_pivot_per_point_bound P' hsep ψ hψ_min0 hψ_min1 hψ w.1
  have hstep2 :
      ∑ w : W, ∑ δ : ↥P' → ZMod p, polyProdWeight m d p B ψ (addMap (w, δ)) =
        ∑ ξ ∈ Finset.univ.map ⟨addMap, hadd_inj⟩, polyProdWeight m d p B ψ ξ := by
    rw [← Fintype.sum_prod_type (fun x : ↥W × (↥P' → ZMod p) ↦ polyProdWeight m d p B ψ (addMap x)),
      Finset.sum_map]
    rfl
  exact le_trans hstep1 (hstep2 ▸ Finset.sum_le_univ_sum_of_nonneg hΦ_nonneg)

/-- **Proposition A2'(ii) Sharp `(B + 1)` Markov-Pivot `L²` Subspace-Convolution Expansion**:
For any `𝔽_p`-subspace `W ≤ (Fin m → Fin d → ZMod p)` (`p` prime) of codimension
`r_H = m * d - finrank W`, and any factorized product weight `Φ(ξ) = ∏ j, ψ j (polyWindow B ξ j)`
with `0 ≤ ψ_min ≤ ψ j u ≤ 1` (`ψ_min ≤ 1`), there exists a `(B + 1)`-separated pivot set `P'`
with `r_H ≤ (B + 1) * d * P'.card` such that
`(1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card * ∑ w : W, Φ w ≤ ∑ ξ, Φ ξ`,
and (when `0 < d`) equivalently
`(1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ ((r_H : ℝ) / ((B + 1) * d)) * ∑ w : W, Φ w ≤ ∑ ξ, Φ ξ`. -/
theorem charp_markov_pivot_l2_subspace_expansion {m d p B : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → Fin d → ZMod p)) [Fintype ↥W]
    (ψ : Fin m → (Fin (B + 1) → Fin d → ZMod p) → ℝ)
    {ψ_min : ℝ} (hψ_min0 : 0 ≤ ψ_min) (hψ_min1 : ψ_min ≤ 1)
    (hψ : ∀ j u, ψ_min ≤ ψ j u ∧ ψ j u ≤ 1) :
    ∃ P' : Finset (Fin m × Fin d),
      (m * d - Module.finrank (ZMod p) W) ≤ (B + 1) * d * P'.card ∧
      (∀ a ∈ P', ∀ b ∈ P', a ≠ b →
        a.1.val + (B + 1) ≤ b.1.val ∨ b.1.val + (B + 1) ≤ a.1.val) ∧
      (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card *
          ∑ w : W, polyProdWeight m d p B ψ w.1 ≤
        ∑ ξ : Fin m → Fin d → ZMod p, polyProdWeight m d p B ψ ξ ∧
      (0 < d →
        (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^
            (((m * d - Module.finrank (ZMod p) W : ℕ) : ℝ) / (((B + 1) * d : ℕ) : ℝ)) *
          ∑ w : W, polyProdWeight m d p B ψ w.1 ≤
        ∑ ξ : Fin m → Fin d → ZMod p, polyProdWeight m d p B ψ ξ) := by
  obtain ⟨P, _, hP_codim, hP_inf, _, _, _, _⟩ := submodule_exists_pivot_graph m d p W
  obtain ⟨P', hP'_sub, hP'_card, hP'_sep⟩ := pivot_block_thinning_B_plus_one m d B P
  have hinf' : W ⊓ coordSubspace m d p P' = ⊥ := by
    rw [eq_bot_iff]
    refine le_trans ?_ hP_inf.le
    exact inf_le_inf_left W (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hP'_sub)))
  have hexp := markov_pivot_expansion_of_separated W P' hinf' hP'_sep ψ hψ_min0 hψ_min1 hψ
  have hcodim_le : m * d - Module.finrank (ZMod p) W ≤ (B + 1) * d * P'.card := by
    have : m * d - Module.finrank (ZMod p) W = P.card := by omega
    rwa [this]
  refine ⟨P', hcodim_le, hP'_sep, hexp, fun hd ↦ ?_⟩
  have hbase_ge1 : (1 : ℝ) ≤ 1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.Prime.one_le (Fact.out : Nat.Prime p)
    have : (0 : ℝ) ≤ ((p : ℝ) - 1) * ψ_min ^ (B + 1) := mul_nonneg (by linarith) (pow_nonneg hψ_min0 _)
    linarith
  have hden_pos : (0 : ℝ) < (((B + 1) * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos B) hd)
  have hexp_le : (((m * d - Module.finrank (ZMod p) W : ℕ) : ℝ) / (((B + 1) * d : ℕ) : ℝ)) ≤
      (P'.card : ℝ) := by
    rw [div_le_iff₀ hden_pos, mul_comm (P'.card : ℝ)]
    exact_mod_cast hcodim_le
  have hrpow_le : (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^
      (((m * d - Module.finrank (ZMod p) W : ℕ) : ℝ) / (((B + 1) * d : ℕ) : ℝ)) ≤
      (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ P'.card := by
    rw [← Real.rpow_natCast (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) P'.card]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
  have hsum_nonneg : 0 ≤ ∑ w : W, polyProdWeight m d p B ψ w.1 :=
    Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun j _ ↦ le_trans hψ_min0 (hψ j _).1
  exact le_trans (mul_le_mul_of_nonneg_right hrpow_le hsum_nonneg) hexp

/-- **Proposition A2'(ii) Sharp Singularity Ceiling at `W = ⊥`**:
Instantiating the `(B + 1)` Markov-pivot expansion at `W = ⊥` with the residue-0 block subset
`{((B + 1) * q, 0) | q < (m + B) / (B + 1)}` (of exact cardinality `⌈m / (B + 1)⌉`) yields
`(1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ ((m + B) / (B + 1)) * Φ 0 ≤ ∑ ξ, Φ ξ`. -/
theorem charp_poly_digit_singularity_ceiling {m d p B : ℕ} [Fact p.Prime] (hd : 0 < d)
    (ψ : Fin m → (Fin (B + 1) → Fin d → ZMod p) → ℝ)
    {ψ_min : ℝ} (hψ_min0 : 0 ≤ ψ_min) (hψ_min1 : ψ_min ≤ 1)
    (hψ : ∀ j u, ψ_min ≤ ψ j u ∧ ψ j u ≤ 1) :
    (1 + ((p : ℝ) - 1) * ψ_min ^ (B + 1)) ^ ((m + B) / (B + 1)) *
        polyProdWeight m d p B ψ 0 ≤
      ∑ ξ : Fin m → Fin d → ZMod p, polyProdWeight m d p B ψ ξ := by
  let N : ℕ := (m + B) / (B + 1)
  have hlt_m : ∀ q : Fin N, (B + 1) * q.val < m := by
    intro q
    have hq_le : (q.val + 1) * (B + 1) ≤ m + B := by
      have h1 : q.val + 1 ≤ N := q.isLt
      have h2 := Nat.mul_le_mul_right (B + 1) h1
      have h3 := Nat.div_mul_le_self (m + B) (B + 1)
      exact le_trans h2 h3
    nlinarith
  let emb : Fin N → Fin m × Fin d :=
    fun q ↦ (⟨(B + 1) * q.val, hlt_m q⟩, ⟨0, hd⟩)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ hEq
    have hv : (B + 1) * q₁.val = (B + 1) * q₂.val := congrArg (fun x ↦ x.1.val) hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos B) hv)
  let P' : Finset (Fin m × Fin d) := Finset.univ.image emb
  have hP'_card : P'.card = N := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  have hP'_sep : ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
      a.1.val + (B + 1) ≤ b.1.val ∨ b.1.val + (B + 1) ≤ a.1.val := by
    intro a ha b hb hne
    rcases Finset.mem_image.mp ha with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q₂, _, rfl⟩
    have hq_ne : q₁.val ≠ q₂.val := fun hv ↦ hne (congrArg emb (Fin.ext hv))
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · left
      dsimp only [emb]
      nlinarith
    · right
      dsimp only [emb]
      nlinarith
  have hexp := markov_pivot_expansion_of_separated
    (⊥ : Submodule (ZMod p) (Fin m → Fin d → ZMod p)) P'
    (by simp) hP'_sep ψ hψ_min0 hψ_min1 hψ
  have hsum_bot : ∑ w : (⊥ : Submodule (ZMod p) (Fin m → Fin d → ZMod p)),
      polyProdWeight m d p B ψ w.1 = polyProdWeight m d p B ψ 0 := by
    rw [Fintype.sum_unique]; rfl
  simpa only [hP'_card, hsum_bot, N] using hexp

end Section4_MarkovPivotExpansion

end LocalFieldLqSlicing
