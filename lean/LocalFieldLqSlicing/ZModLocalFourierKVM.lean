module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Tree-Free `ZMod (p^n)` Local Fourier, KVM, and Theorem A1(a) Core

Self-contained Lean 4.36.0 formalization of the combinatorial and finite-scale analytic core
of Theorem A1(a) matching the repaired additive bound `(|S| / k - 2 * ε) * L₀`:
1. Dyadic weight level-set extraction (`dyadic_level_set_lq_extract`).
2. Popular-sum graph & additive energy bound (`lq_conv_to_popular_sum_graph`,
   `lq_conv_to_additive_energy`).
3. 4-line local Fourier spectral gap & Parseval Haar convergence on `ZMod (p ^ L)`
   (`zmod_local_fourier_spectral_gap`, `zmod_conv_pow_l2_haar_gap`).
4. Exact zero-error multiscale Shannon entropy decomposition on quotient chains
   (`zmod_multiscale_entropy_lower_bound`).
5. Greedy disjoint interval covering & Fubini high-entropy good-`y*` extraction
   (`greedy_disjoint_interval_cover_bound`, `fubini_high_entropy_good_y_exists`).
6. Crowning finite-scale assembly (`theoremA1a_tree_free_lq_inverse_core`).
-/

@[expose] public section

open scoped BigOperators
open Finset Real

namespace LocalFieldLqSlicing

/-! ### Section 1: Dyadic Weight Level-Set Extraction -/

section DyadicLevelSet

private lemma dyadic_shell_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      (Finset.univ.filter (fun x => ((2 : ℝ) ^ (r₁ + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r₁)⁻¹))
      (Finset.univ.filter (fun x => ((2 : ℝ) ^ (r₂ + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r₂)⁻¹)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ (r₁ + 1) ≤ (2 : ℝ) ^ r₂ :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have hinv : ((2 : ℝ) ^ r₂)⁻¹ ≤ ((2 : ℝ) ^ (r₁ + 1))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    linarith
  · have hpow : (2 : ℝ) ^ (r₂ + 1) ≤ (2 : ℝ) ^ r₁ :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    have hinv : ((2 : ℝ) ^ r₁)⁻¹ ≤ ((2 : ℝ) ^ (r₂ + 1))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    linarith

private lemma dyadic_filter_eq_biUnion {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (hμ_le : ∀ x, μ x ≤ 1) :
    ∀ R : ℕ,
      Finset.univ.filter (fun x => ((2 : ℝ) ^ R)⁻¹ < μ x) =
        (Finset.range R).biUnion
          (fun r => Finset.univ.filter
            (fun x => ((2 : ℝ) ^ (r + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r)⁻¹))
  | 0 => by
      ext x
      simp only [pow_zero, inv_one, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.range_zero, Finset.biUnion_empty, Finset.notMem_empty, iff_false, not_lt]
      exact hμ_le x
  | R + 1 => by
      rw [Finset.range_add_one, Finset.biUnion_insert, ← dyadic_filter_eq_biUnion μ hμ_le R]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hstep : ((2 : ℝ) ^ (R + 1))⁻¹ < ((2 : ℝ) ^ R)⁻¹ := by
        apply inv_strictAnti₀ (by positivity)
        exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self R)
      constructor
      · intro hx
        by_cases hle : μ x ≤ ((2 : ℝ) ^ R)⁻¹
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_trans hstep hx

/-- **Dyadic Weight Level-Set Extraction**:
For a probability weight `μ : α → ℝ` (`0 ≤ μ x`, `∑ x, μ x = 1`) on a finite type `α`,
`q > 1`, and `R ≥ 1`, partitioning into `R` dyadic shells `2^{-(r+1)} < μ x ≤ 2^{-r}` plus
the tail `μ x ≤ 2^{-R}` yields a single shell `A₀` on which `μ` is factor-2 constant and
`∑ x ∈ A₀, (μ x) ^ q ≥ (∑ x, (μ x) ^ q - 2 ^ (-(q - 1) * R)) / R`. -/
theorem dyadic_level_set_lq_extract {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1)
    {q : ℝ} (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R) :
    ∃ r < R,
      let A₀ : Finset α :=
        Finset.univ.filter (fun x => ((2 : ℝ) ^ (r + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r)⁻¹)
      (∀ x ∈ A₀, ((2 : ℝ) ^ (r + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r)⁻¹) ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, μ x ≤ 2 * μ y) ∧
      (∑ x, (μ x) ^ q - (2 : ℝ) ^ (-(q - 1) * (R : ℝ))) / (R : ℝ) ≤ ∑ x ∈ A₀, (μ x) ^ q := by
  have hμ_le : ∀ x, μ x ≤ 1 := fun x => by
    calc μ x ≤ ∑ y, μ y :=
          Finset.single_le_sum (fun y _ => hμ_nonneg y) (Finset.mem_univ x)
      _ = 1 := hμ_sum
  let S : ℕ → Finset α := fun r =>
    Finset.univ.filter (fun x => ((2 : ℝ) ^ (r + 1))⁻¹ < μ x ∧ μ x ≤ ((2 : ℝ) ^ r)⁻¹)
  let H : Finset α := Finset.univ.filter (fun x => ((2 : ℝ) ^ R)⁻¹ < μ x)
  let T : Finset α := Finset.univ.filter (fun x => ¬ (((2 : ℝ) ^ R)⁻¹ < μ x))
  have hsplit : ∑ x, (μ x) ^ q = ∑ x ∈ H, (μ x) ^ q + ∑ x ∈ T, (μ x) ^ q := by
    simpa [H, T] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => ((2 : ℝ) ^ R)⁻¹ < μ x) (fun x => (μ x) ^ q)).symm
  have hH_eq : ∑ x ∈ H, (μ x) ^ q = ∑ r ∈ Finset.range R, ∑ x ∈ S r, (μ x) ^ q := by
    dsimp only [H, S]
    rw [dyadic_filter_eq_biUnion μ hμ_le R, Finset.sum_biUnion]
    intro r₁ _ r₂ _ hne
    exact dyadic_shell_disjoint μ hne
  have htail_pow : (((2 : ℝ) ^ R)⁻¹) ^ (q - 1) = (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [← Real.rpow_natCast (2 : ℝ) R, ← Real.rpow_neg h2.le, ← Real.rpow_mul h2.le]
    congr 1
    ring
  have hT_bound : ∑ x ∈ T, (μ x) ^ q ≤ (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := by
    have hq0 : (0 : ℝ) < q := by linarith
    have hq1 : (0 : ℝ) < q - 1 := by linarith
    have hterm : ∀ x ∈ T, (μ x) ^ q ≤ μ x * (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      by_cases hx0 : μ x = 0
      · rw [hx0, Real.zero_rpow hq0.ne', zero_mul]
      · have hxpos : 0 < μ x := lt_of_le_of_ne (hμ_nonneg x) (Ne.symm hx0)
        have hdecomp : (μ x) ^ q = μ x * (μ x) ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring]
          rw [Real.rpow_add hxpos, Real.rpow_one]
        rw [hdecomp, ← htail_pow]
        gcongr
    calc ∑ x ∈ T, (μ x) ^ q
        ≤ ∑ x ∈ T, μ x * (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := Finset.sum_le_sum hterm
      _ = (∑ x ∈ T, μ x) * (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := by
          gcongr
          calc ∑ x ∈ T, μ x ≤ ∑ x, μ x :=
                Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
            _ = 1 := hμ_sum
      _ = (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) := one_mul _
  have hsum_shells :
      ∑ x, (μ x) ^ q - (2 : ℝ) ^ (-(q - 1) * (R : ℝ)) ≤
        ∑ r ∈ Finset.range R, ∑ x ∈ S r, (μ x) ^ q := by
    linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex : ∃ r ∈ Finset.range R,
      (∑ x, (μ x) ^ q - (2 : ℝ) ^ (-(q - 1) * (R : ℝ))) / (R : ℝ) ≤ ∑ x ∈ S r, (μ x) ^ q := by
    by_contra! hlt
    have hstrict :
        ∑ r ∈ Finset.range R, ∑ x ∈ S r, (μ x) ^ q <
          ∑ _r ∈ Finset.range R, (∑ x, (μ x) ^ q - (2 : ℝ) ^ (-(q - 1) * (R : ℝ))) / (R : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hR_pos.ne'] at hstrict
    linarith
  obtain ⟨r, hr_mem, hr_bound⟩ := hex
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_, ?_, hr_bound⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hpow2 : 2 * ((2 : ℝ) ^ (r + 1))⁻¹ = ((2 : ℝ) ^ r)⁻¹ := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    linarith

end DyadicLevelSet

/-! ### Section 2: Popular-Sum Graph & Additive Energy Bound -/

section PopularSumGraph

/-- Representation count `r_{A,B}(z) = #{a ∈ A | z - a ∈ B}` on a finite `AddCommGroup G`. -/
def repCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) : ℕ :=
  (A.filter (fun a => z - a ∈ B)).card

lemma sum_repCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    ∑ z : G, (repCount A B z : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
  have hnat : ∑ z : G, repCount A B z = A.card * B.card := by
    simp only [repCount, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A, ∑ z : G, (if z - a ∈ B then 1 else 0)
        = ∑ a ∈ A, B.card := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.card_filter]
          have hbij : (Finset.univ.filter (fun z : G => z - a ∈ B)).card = B.card := by
            apply Finset.card_bij (fun z _ => z - a)
            · intro z hz
              exact (Finset.mem_filter.mp hz).2
            · intro z₁ _ z₂ _ h
              exact sub_left_inj.mp h
            · intro b hb
              exact ⟨b + a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by abel⟩
          exact hbij
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hnat

lemma repCount_le_card_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) :
    repCount A B z ≤ B.card := by
  unfold repCount
  apply Finset.card_le_card_of_injOn (fun a => z - a)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a₁ _ a₂ _ h
    exact sub_right_inj.mp h

/-- **Popular-Sum Graph Extraction from `ℓ^q` Convolution Lower Bound**:
On any finite `AddCommGroup G`, for nonempty `A, B : Finset G`, `q > 1`, `K > 0`,
if `∑ z, (repCount A B z : ℝ) ^ q ≥ K⁻¹ * |A| * |B| ^ q`, then the popular sumset
`E := {z | (repCount A B z : ℝ) ≥ (2 * K) ^ (-(1 / (q - 1))) * |B|}` satisfies:
1. Dense graph: `∑ z ∈ E, (repCount A B z : ℝ) ≥ (2 * K)⁻¹ * |A| * |B|`.
2. Bounded size: `(E.card : ℝ) ≤ (2 * K) ^ (1 / (q - 1)) * |A|`. -/
theorem lq_conv_to_popular_sum_graph {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hB : B.Nonempty) {q K : ℝ} (hq : 1 < q) (hK : 0 < K)
    (hlq : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q ≤ ∑ z : G, (repCount A B z : ℝ) ^ q) :
    let E : Finset G := Finset.univ.filter
      (fun z => (2 * K) ^ (-(1 / (q - 1))) * (B.card : ℝ) ≤ (repCount A B z : ℝ))
    (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ z ∈ E, (repCount A B z : ℝ) ∧
    (E.card : ℝ) ≤ (2 * K) ^ (1 / (q - 1)) * (A.card : ℝ) := by
  intro E
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have h2Kpos : (0 : ℝ) < 2 * K := by positivity
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  let τ : ℝ := (2 * K) ^ (-(1 / (q - 1))) * (B.card : ℝ)
  have hτ_pos : 0 < τ := by positivity
  have hcard : (E.card : ℝ) ≤ (2 * K) ^ (1 / (q - 1)) * (A.card : ℝ) := by
    have hsumE : (E.card : ℝ) * τ ≤ (A.card : ℝ) * (B.card : ℝ) := by
      calc (E.card : ℝ) * τ
          = ∑ _z ∈ E, τ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ E, (repCount A B z : ℝ) := by
            apply Finset.sum_le_sum
            intro z hz
            exact (Finset.mem_filter.mp hz).2
        _ ≤ ∑ z : G, (repCount A B z : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun z => Nat.cast_nonneg _)
        _ = (A.card : ℝ) * (B.card : ℝ) := sum_repCount A B
    have hmul : (2 * K) ^ (1 / (q - 1)) * ((2 * K) ^ (-(1 / (q - 1)))) = 1 := by
      rw [← Real.rpow_add h2Kpos, add_neg_cancel, Real.rpow_zero]
    have h1 : (E.card : ℝ) * (2 * K) ^ (-(1 / (q - 1))) ≤ (A.card : ℝ) := by
      have : (E.card : ℝ) * (2 * K) ^ (-(1 / (q - 1))) * (B.card : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) := by
        simpa [τ, mul_assoc] using hsumE
      exact le_of_mul_le_mul_right this hBpos
    calc (E.card : ℝ)
        = (2 * K) ^ (1 / (q - 1)) * ((E.card : ℝ) * (2 * K) ^ (-(1 / (q - 1)))) := by
          have : (2 * K) ^ (1 / (q - 1)) * ((E.card : ℝ) * (2 * K) ^ (-(1 / (q - 1)))) =
              (E.card : ℝ) * ((2 * K) ^ (1 / (q - 1)) * (2 * K) ^ (-(1 / (q - 1)))) := by ring
          rw [this, hmul, mul_one]
      _ ≤ (2 * K) ^ (1 / (q - 1)) * (A.card : ℝ) := by gcongr
  have hdense : (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ z ∈ E, (repCount A B z : ℝ) := by
    let Ec : Finset G := Finset.univ.filter
      (fun z => ¬ (τ ≤ (repCount A B z : ℝ)))
    have hsplit : ∑ z : G, (repCount A B z : ℝ) ^ q =
        ∑ z ∈ E, (repCount A B z : ℝ) ^ q + ∑ z ∈ Ec, (repCount A B z : ℝ) ^ q := by
      simpa [E, Ec, τ] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z => τ ≤ (repCount A B z : ℝ)) (fun z => (repCount A B z : ℝ) ^ q)).symm
    have hτpow : τ ^ (q - 1) = (2 * K)⁻¹ * (B.card : ℝ) ^ (q - 1) := by
      dsimp only [τ]
      rw [Real.mul_rpow (by positivity) hBpos.le, ← Real.rpow_mul h2Kpos.le]
      have hexp : -(1 / (q - 1)) * (q - 1) = -1 := by field_simp [hq1.ne']
      rw [hexp, Real.rpow_neg_one]
    have hEc_bound : ∑ z ∈ Ec, (repCount A B z : ℝ) ^ q ≤
        (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q := by
      have hterm : ∀ z ∈ Ec, (repCount A B z : ℝ) ^ q ≤ (repCount A B z : ℝ) * τ ^ (q - 1) := by
        intro z hz
        have hlt : (repCount A B z : ℝ) < τ := not_le.mp (Finset.mem_filter.mp hz).2
        by_cases h0 : (repCount A B z : ℝ) = 0
        · rw [h0, Real.zero_rpow hq0.ne', zero_mul]
        · have hpos : 0 < (repCount A B z : ℝ) :=
            lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
          have hdecomp : (repCount A B z : ℝ) ^ q =
              (repCount A B z : ℝ) * (repCount A B z : ℝ) ^ (q - 1) := by
            conv_lhs => rw [show q = 1 + (q - 1) by ring]
            rw [Real.rpow_add hpos, Real.rpow_one]
          rw [hdecomp]
          gcongr
      calc ∑ z ∈ Ec, (repCount A B z : ℝ) ^ q
          ≤ ∑ z ∈ Ec, (repCount A B z : ℝ) * τ ^ (q - 1) := Finset.sum_le_sum hterm
        _ = (∑ z ∈ Ec, (repCount A B z : ℝ)) * τ ^ (q - 1) := (Finset.sum_mul ..).symm
        _ ≤ ((A.card : ℝ) * (B.card : ℝ)) * ((2 * K)⁻¹ * (B.card : ℝ) ^ (q - 1)) := by
            rw [← hτpow]
            gcongr
            calc ∑ z ∈ Ec, (repCount A B z : ℝ)
                ≤ ∑ z : G, (repCount A B z : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun z => Nat.cast_nonneg _)
              _ = (A.card : ℝ) * (B.card : ℝ) := sum_repCount A B
        _ = (2 * K)⁻¹ * (A.card : ℝ) * ((B.card : ℝ) * (B.card : ℝ) ^ (q - 1)) := by ring
        _ = (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q := by
            congr 1
            conv_rhs => rw [show q = 1 + (q - 1) by ring]
            rw [Real.rpow_add hBpos, Real.rpow_one]
    have hE_lq : (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q ≤
        ∑ z ∈ E, (repCount A B z : ℝ) ^ q := by
      have hhalf : K⁻¹ - (2 * K)⁻¹ = (2 * K)⁻¹ := by
        field_simp [hK.ne']
        ring
      have h1 : (K⁻¹ - (2 * K)⁻¹) * (A.card : ℝ) * (B.card : ℝ) ^ q ≤
          ∑ z ∈ E, (repCount A B z : ℝ) ^ q := by
        nlinarith
      rwa [hhalf] at h1
    have hE_upper : ∑ z ∈ E, (repCount A B z : ℝ) ^ q ≤
        (∑ z ∈ E, (repCount A B z : ℝ)) * (B.card : ℝ) ^ (q - 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro z _
      have hle : (repCount A B z : ℝ) ≤ (B.card : ℝ) :=
        Nat.cast_le.mpr (repCount_le_card_right A B z)
      by_cases h0 : (repCount A B z : ℝ) = 0
      · rw [h0, Real.zero_rpow hq0.ne', zero_mul]
      · have hpos : 0 < (repCount A B z : ℝ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
        have hdecomp : (repCount A B z : ℝ) ^ q =
            (repCount A B z : ℝ) * (repCount A B z : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
        rw [hdecomp]
        gcongr
    have hBpow_pos : (0 : ℝ) < (B.card : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos hBpos _
    have hBq : (B.card : ℝ) ^ q = (B.card : ℝ) * (B.card : ℝ) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hBpos, Real.rpow_one]
    have hmul_le : ((2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ)) * (B.card : ℝ) ^ (q - 1) ≤
        (∑ z ∈ E, (repCount A B z : ℝ)) * (B.card : ℝ) ^ (q - 1) := by
      calc ((2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ)) * (B.card : ℝ) ^ (q - 1)
          = (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q := by rw [hBq]; ring
        _ ≤ ∑ z ∈ E, (repCount A B z : ℝ) ^ q := hE_lq
        _ ≤ (∑ z ∈ E, (repCount A B z : ℝ)) * (B.card : ℝ) ^ (q - 1) := hE_upper
    exact le_of_mul_le_mul_right hmul_le hBpow_pos
  exact ⟨hdense, hcard⟩

/-- **Additive Energy Lower Bound from `ℓ^q` Convolution Lower Bound**:
Under the same hypotheses as `lq_conv_to_popular_sum_graph`, the additive energy satisfies
`∑ z, (repCount A B z : ℝ) ^ 2 ≥ (2 * K) ^ (-max 1 (q / (q - 1))) * |A| * |B| ^ 2`. -/
theorem lq_conv_to_additive_energy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hB : B.Nonempty) {q K : ℝ} (hq : 1 < q) (hK : 0 < K)
    (hlq : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ q ≤ ∑ z : G, (repCount A B z : ℝ) ^ q) :
    (2 * K) ^ (-max 1 (q / (q - 1))) * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤
      ∑ z : G, (repCount A B z : ℝ) ^ 2 := by
  have h2Kpos : (0 : ℝ) < 2 * K := by positivity
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hmax : max 1 (q / (q - 1)) = q / (q - 1) := by
    apply max_eq_right
    rw [le_div_iff₀ hq1]
    linarith
  rw [hmax]
  let τ : ℝ := (2 * K) ^ (-(1 / (q - 1))) * (B.card : ℝ)
  let E : Finset G := Finset.univ.filter (fun z => τ ≤ (repCount A B z : ℝ))
  have hgraph := lq_conv_to_popular_sum_graph hB hq hK hlq
  have hdense : (2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ z ∈ E, (repCount A B z : ℝ) :=
    hgraph.1
  have hpow_comb :
      (2 * K) ^ (-(q / (q - 1))) = (2 * K) ^ (-(1 / (q - 1))) * (2 * K)⁻¹ := by
    rw [← Real.rpow_neg_one (2 * K), ← Real.rpow_add h2Kpos]
    congr 1
    field_simp [hq1.ne']
    ring
  calc (2 * K) ^ (-(q / (q - 1))) * (A.card : ℝ) * (B.card : ℝ) ^ 2
      = τ * ((2 * K)⁻¹ * (A.card : ℝ) * (B.card : ℝ)) := by
        dsimp only [τ]
        rw [hpow_comb]
        ring
    _ ≤ τ * ∑ z ∈ E, (repCount A B z : ℝ) := by
        gcongr
    _ = ∑ z ∈ E, τ * (repCount A B z : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ z ∈ E, (repCount A B z : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro z hz
        have hτz : τ ≤ (repCount A B z : ℝ) := (Finset.mem_filter.mp hz).2
        rw [sq]
        gcongr
    _ ≤ ∑ z : G, (repCount A B z : ℝ) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg _)

end PopularSumGraph

/-! ### Section 3: 4-Line Local Fourier Spectral Gap & Parseval Haar Convergence -/

section ZModLocalFourier

/-- Discrete Fourier transform on `ZMod N`:
`zmodDFT N ν ξ = ∑ x : ZMod N, ν(x) * exp(-2πi ξ.val * x.val / N)`. -/
noncomputable def zmodDFT (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) (ξ : ZMod N) : ℂ :=
  ∑ x : ZMod N, (ν x : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * x.val : ℝ) : ℂ) / (N : ℂ))

/-- Additive convolution on any finite `AddCommGroup G`:
`(zmodAddConv μ ν)(z) = ∑ x : G, μ x * ν (z - x)`. -/
def zmodAddConv {G : Type*} [AddCommGroup G] [Fintype G] (μ ν : G → ℝ) (z : G) : ℝ :=
  ∑ x : G, μ x * ν (z - x)

private lemma prime_pow_not_dvd_mul {p : ℕ} (hp : p.Prime) :
    ∀ {m n a b : ℕ}, 1 ≤ m → 1 ≤ n → ¬ (p ^ m ∣ a) → ¬ (p ^ n ∣ b) →
      ¬ (p ^ (m + n - 1) ∣ a * b)
  | 0, _, _, _, hm, _, _, _ => by omega
  | 1, n, a, b, _, _, ha, hb => by
      simp only [pow_one] at ha
      have hcop : Nat.Coprime (p ^ n) a := (hp.coprime_iff_not_dvd.mpr ha).pow_left n
      intro hdvd
      have hmn : 1 + n - 1 = n := by omega
      rw [hmn] at hdvd
      exact hb (hcop.dvd_of_dvd_mul_left hdvd)
  | m + 2, n, a, b, _, hn, ha, hb => by
      intro hdvd
      by_cases hpa : p ∣ a
      · rcases hpa with ⟨a', rfl⟩
        have ha' : ¬ (p ^ (m + 1) ∣ a') := by
          intro h
          apply ha
          rw [pow_succ']
          exact mul_dvd_mul_left p h
        have hstep : m + 2 + n - 1 = (m + 1 + n - 1) + 1 := by omega
        rw [hstep, pow_succ', mul_assoc] at hdvd
        have hdvd' : p ^ (m + 1 + n - 1) ∣ a' * b :=
          (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
        exact prime_pow_not_dvd_mul hp (by omega) hn ha' hb hdvd'
      · have hcop : Nat.Coprime (p ^ (m + 2 + n - 1)) a :=
          (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
        have hbdvd : p ^ (m + 2 + n - 1) ∣ b := hcop.dvd_of_dvd_mul_left hdvd
        exact hb (dvd_trans (pow_dvd_pow p (by omega)) hbdvd)

private lemma zmod_exp_re_im (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    let θ : ℝ := 2 * Real.pi * ((ξ.val : ℝ) * (x.val : ℝ)) / (N : ℝ)
    (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * x.val : ℝ) : ℂ) / (N : ℂ))).re =
      Real.cos θ ∧
    (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * x.val : ℝ) : ℂ) / (N : ℂ))).im =
      -Real.sin θ := by
  intro θ
  have harg :
      -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * x.val : ℝ) : ℂ) / (N : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [θ]
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl⟩

private lemma one_sub_zmodDFT_norm_sq {N : ℕ} [NeZero N]
    (ν : ZMod N → ℝ) (hν_sum : ∑ x : ZMod N, ν x = 1) (ξ : ZMod N) :
    1 - ‖zmodDFT N ν ξ‖ ^ 2 =
      2 * ∑ x : ZMod N, ∑ y : ZMod N,
        ν x * ν y *
          Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (N : ℝ)) ^ 2 := by
  let θ : ZMod N → ℝ := fun x => 2 * Real.pi * ((ξ.val : ℝ) * (x.val : ℝ)) / (N : ℝ)
  have hre : (zmodDFT N ν ξ).re = ∑ x : ZMod N, ν x * Real.cos (θ x) := by
    unfold zmodDFT
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (ν x * ·) (zmod_exp_re_im N ξ x).1
  have him : (zmodDFT N ν ξ).im = ∑ x : ZMod N, ν x * (-Real.sin (θ x)) := by
    unfold zmodDFT
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact congrArg (ν x * ·) (zmod_exp_re_im N ξ x).2
  have hnorm_sq : ‖zmodDFT N ν ξ‖ ^ 2 =
      ∑ x : ZMod N, ∑ y : ZMod N, ν x * ν y * Real.cos (θ x - θ y) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him, sq, sq,
      Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Real.cos_sub]
    ring
  have hone : (1 : ℝ) = ∑ x : ZMod N, ∑ y : ZMod N, ν x * ν y := by
    calc (1 : ℝ) = (∑ x : ZMod N, ν x) * (∑ y : ZMod N, ν y) := by rw [hν_sum, mul_one]
      _ = ∑ x : ZMod N, ∑ y : ZMod N, ν x * ν y := Finset.sum_mul_sum ..
  rw [hone, hnorm_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hθ_sub : θ x - θ y = 2 * (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (N : ℝ)) := by
    dsimp only [θ]
    ring
  rw [hθ_sub, Real.cos_two_mul', Real.cos_sq']
  ring

private lemma sin_sq_add_int_mul_pi (α : ℝ) (k : ℤ) :
    Real.sin (α + (k : ℝ) * Real.pi) ^ 2 = Real.sin α ^ 2 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have h : α + (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (α + (n : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h, Real.sin_add_pi, neg_sq]
      simpa using ih
  | pred n ih =>
      have h : α + (((-n : ℤ) - 1 : ℤ) : ℝ) * Real.pi = (α + ((-n : ℤ) : ℝ) * Real.pi) - Real.pi := by
        push_cast; ring
      rw [h, Real.sin_sub_pi, neg_sq]
      simpa using ih

private lemma zmod_sin_sq_lower_bound {N : ℕ} [NeZero N] {ξ x y : ZMod N}
    (hne : ξ * (x - y) ≠ 0) :
    4 / (N : ℝ) ^ 2 ≤
      Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (N : ℝ)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let d : ℕ := (ξ * (x - y)).val
  have hd_pos : 1 ≤ d := by
    have hd0 : d ≠ 0 := fun h => hne ((ZMod.val_eq_zero _).mp h)
    omega
  have hd_lt : d < N := ZMod.val_lt (ξ * (x - y))
  have hcast_eq : (((ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) - (d : ℤ) : ℤ) : ZMod N) = 0 := by
    push_cast
    simp only [d, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hcast_eq
  have hrel : (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) = (d : ℝ) + (k : ℝ) * (N : ℝ) := by
    have hk' : (ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) = (d : ℤ) + (N : ℤ) * k := by omega
    have hkR : ((ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) : ℝ) = ((d : ℤ) + (N : ℤ) * k : ℝ) := by
      exact_mod_cast hk'
    push_cast at hkR
    linarith
  have harg : Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (N : ℝ) =
      Real.pi * (d : ℝ) / (N : ℝ) + (k : ℝ) * Real.pi := by
    rw [mul_assoc, hrel]
    field_simp [hNpos.ne']
  rw [harg, sin_sq_add_int_mul_pi]
  have hsin_ge : 2 / (N : ℝ) ≤ Real.sin (Real.pi * (d : ℝ) / (N : ℝ)) := by
    by_cases hhalf : (d : ℝ) / (N : ℝ) ≤ 1 / 2
    · have h0 : 0 ≤ Real.pi * (d : ℝ) / (N : ℝ) := by positivity
      have hle : Real.pi * (d : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        rw [mul_div_assoc]
        have : Real.pi * ((d : ℝ) / (N : ℝ)) ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le
        linarith
      have hmul := Real.mul_le_sin h0 hle
      have hlhs : 2 / Real.pi * (Real.pi * (d : ℝ) / (N : ℝ)) = 2 * (d : ℝ) / (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have h2 : 2 / (N : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by gcongr; linarith
      linarith
    · push Not at hhalf
      have hNsub : (N - d : ℕ) ≥ 1 := by omega
      have hNsub_cast : ((N - d : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) := Nat.cast_sub hd_lt.le
      have hsin_sym : Real.sin (Real.pi * (d : ℝ) / (N : ℝ)) =
          Real.sin (Real.pi * ((N - d : ℕ) : ℝ) / (N : ℝ)) := by
        rw [← Real.sin_pi_sub, hNsub_cast]
        congr 1
        field_simp [hNpos.ne']
      rw [hsin_sym]
      have h0 : 0 ≤ Real.pi * ((N - d : ℕ) : ℝ) / (N : ℝ) := by positivity
      have hhalf' : ((N - d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        rw [hNsub_cast, sub_div, div_self hNpos.ne']
        linarith
      have hle : Real.pi * ((N - d : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        rw [mul_div_assoc]
        have : Real.pi * (((N - d : ℕ) : ℝ) / (N : ℝ)) ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf' Real.pi_pos.le
        linarith
      have hmul := Real.mul_le_sin h0 hle
      have hlhs : 2 / Real.pi * (Real.pi * ((N - d : ℕ) : ℝ) / (N : ℝ)) =
          2 * ((N - d : ℕ) : ℝ) / (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
      have h1 : (1 : ℝ) ≤ ((N - d : ℕ) : ℝ) := by exact_mod_cast hNsub
      have h2 : 2 / (N : ℝ) ≤ 2 * ((N - d : ℕ) : ℝ) / (N : ℝ) := by gcongr; linarith
      linarith
  have hsq : (2 / (N : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (d : ℝ) / (N : ℝ)) ^ 2 := by
    have hpos2 : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
    nlinarith
  calc 4 / (N : ℝ) ^ 2 = (2 / (N : ℝ)) ^ 2 := by ring
    _ ≤ Real.sin (Real.pi * (d : ℝ) / (N : ℝ)) ^ 2 := hsq

/-- **4-Line Local Fourier Spectral Gap on `ZMod (p ^ L)`**:
If `ν : ZMod (p ^ L) → ℝ` is a probability distribution with
`∑_{x ≢ y (mod p^{r+1})} ν x * ν y ≥ η` (where `p` is prime and `r < L`), then for EVERY
frequency `ξ : ZMod (p ^ L)` nontrivial on `H_r = p^r ZMod (p^L)` (i.e., `¬ (p ^ (L - r) ∣ ξ.val)`),
`‖zmodDFT (p ^ L) ν ξ‖ ^ 2 ≤ 1 - 8 * η / (p : ℝ) ^ (2 * L)`. -/
theorem zmod_local_fourier_spectral_gap {p L r : ℕ} (hp : p.Prime) (hr : r < L)
    [NeZero (p ^ L)]
    (ν : ZMod (p ^ L) → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x : ZMod (p ^ L), ν x = 1)
    {η : ℝ}
    (hspread : η ≤ ∑ x : ZMod (p ^ L),
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
        ν x * ν y)
    {ξ : ZMod (p ^ L)} (hξ : ¬ (p ^ (L - r) ∣ ξ.val)) :
    ‖zmodDFT (p ^ L) ν ξ‖ ^ 2 ≤ 1 - 8 * η / (p : ℝ) ^ (2 * L) := by
  have hid := one_sub_zmodDFT_norm_sq ν hν_sum ξ
  have hpow2 : ((p ^ L : ℕ) : ℝ) ^ 2 = (p : ℝ) ^ (2 * L) := by
    push_cast
    rw [← pow_mul, mul_comm L 2]
  have hlow : 8 * η / (p : ℝ) ^ (2 * L) ≤ 1 - ‖zmodDFT (p ^ L) ν ξ‖ ^ 2 := by
    rw [hid]
    have hsum_ge :
        (4 / ((p ^ L : ℕ) : ℝ) ^ 2) *
          (∑ x : ZMod (p ^ L),
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
              ν x * ν y) ≤
          ∑ x : ZMod (p ^ L), ∑ y : ZMod (p ^ L),
            ν x * ν y *
              Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / ((p ^ L : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.mul_sum]
      calc ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
              4 / ((p ^ L : ℕ) : ℝ) ^ 2 * (ν x * ν y)
          ≤ ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
              ν x * ν y *
                Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / ((p ^ L : ℕ) : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro y hy
            have hny : ¬ (p ^ (r + 1) ∣ (x - y).val) := (Finset.mem_filter.mp hy).2
            have hne : ξ * (x - y) ≠ 0 := by
              intro h0
              have hcast0 : (((ξ.val * (x - y).val : ℕ) : ZMod (p ^ L))) = 0 := by
                push_cast
                simp only [ZMod.natCast_zmod_val, h0]
              have hdvd : p ^ L ∣ ξ.val * (x - y).val := (ZMod.natCast_eq_zero_iff _ _).mp hcast0
              have hL : L - r + (r + 1) - 1 = L := by omega
              exact prime_pow_not_dvd_mul hp (by omega) (by omega) hξ hny (hL.symm ▸ hdvd)
            have hsin := zmod_sin_sq_lower_bound hne
            have hνxy : 0 ≤ ν x * ν y := mul_nonneg (hν_nonneg x) (hν_nonneg y)
            nlinarith
        _ ≤ ∑ y : ZMod (p ^ L),
              ν x * ν y *
                Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / ((p ^ L : ℕ) : ℝ)) ^ 2 := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro y
            exact mul_nonneg (mul_nonneg (hν_nonneg x) (hν_nonneg y)) (sq_nonneg _)
    calc 8 * η / (p : ℝ) ^ (2 * L)
        = 2 * (4 / ((p ^ L : ℕ) : ℝ) ^ 2 * η) := by rw [hpow2]; ring
      _ ≤ 2 * (4 / ((p ^ L : ℕ) : ℝ) ^ 2 *
            ∑ x : ZMod (p ^ L),
              ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
                ν x * ν y) := by gcongr
      _ ≤ 2 * ∑ x : ZMod (p ^ L), ∑ y : ZMod (p ^ L),
            ν x * ν y *
              Real.sin (Real.pi * (ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / ((p ^ L : ℕ) : ℝ)) ^ 2 := by
          gcongr
  linarith

/-- **Convolution Theorem for `zmodDFT`**:
`zmodDFT N (zmodAddConv μ ν) ξ = zmodDFT N μ ξ * zmodDFT N ν ξ`. -/
lemma zmodDFT_addConv {N : ℕ} [NeZero N] (μ ν : ZMod N → ℝ) (ξ : ZMod N) :
    zmodDFT N (zmodAddConv μ ν) ξ = zmodDFT N μ ξ * zmodDFT N ν ξ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp_add : ∀ a b : ZMod N,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * (a + b).val : ℝ) : ℂ) / (N : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * a.val : ℝ) : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * b.val : ℝ) : ℂ) / (N : ℂ)) := by
    intro a b
    rw [← Complex.exp_add]
    have hval : (a + b).val + N * ((a.val + b.val) / N) = a.val + b.val := by
      rw [ZMod.val_add]
      exact Nat.mod_add_div (a.val + b.val) N
    have hvalC : ((a.val : ℂ) + (b.val : ℂ)) =
        (((a + b).val : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ)) := by
      exact_mod_cast hval.symm
    have hdiff :
        -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * a.val : ℝ) : ℂ) / (N : ℂ) +
        -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * b.val : ℝ) : ℂ) / (N : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val * (a + b).val : ℝ) : ℂ) / (N : ℂ) +
        ((-((ξ.val * ((a.val + b.val) / N) : ℕ) : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      calc -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val : ℂ) * (a.val : ℂ)) / (N : ℂ) +
              -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val : ℂ) * (b.val : ℂ)) / (N : ℂ)
          = -2 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) * ((a.val : ℂ) + (b.val : ℂ)) / (N : ℂ) := by ring
        _ = -2 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) *
              (((a + b).val : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ)) / (N : ℂ) := by rw [hvalC]
        _ = -2 * (Real.pi : ℂ) * Complex.I * ((ξ.val : ℂ) * ((a + b).val : ℂ)) / (N : ℂ) +
              -((ξ.val : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [hN]
            ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold zmodDFT zmodAddConv
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => ?_)
  simp only [Equiv.subRight_apply]
  have hz : x + (z - x) = z := add_sub_cancel x z
  have hex := hexp_add x (z - x)
  rw [hz] at hex
  push_cast at hex ⊢
  rw [hex]
  ring

/-- **Exact Parseval Identity for `zmodDFT`**:
`∑ ξ : ZMod N, ‖zmodDFT N f ξ‖ ^ 2 = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2`. -/
lemma zmodDFT_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, ‖zmodDFT N f ξ‖ ^ 2 = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have horth : ∀ x y : ZMod N,
      ∑ ξ : ZMod N,
        Real.cos (2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) =
        if x = y then (N : ℝ) else 0 := by
    intro x y
    let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ))
    have hre_sum : (∑ ξ : ZMod N, ω ^ ξ.val).re =
        ∑ ξ : ZMod N,
          Real.cos (2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (ξ.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ)) =
          (((2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [← hre_sum]
    have hsum_range : ∑ ξ : ZMod N, ω ^ ξ.val = ∑ k ∈ Finset.range N, ω ^ k := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) (fun ξ _ => Finset.mem_range.mpr (ZMod.val_lt ξ))
        (fun ξ₁ _ ξ₂ _ h => ZMod.val_injective N h)
        (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [hsum_range]
    split_ifs with hxy
    · subst hxy
      have hω1 : ω = 1 := by simp [ω]
      simp [hω1]
    · have hωN : ω ^ N = 1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ)) =
            (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          field_simp [hN]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have h2 : (((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpiI
          calc 2 * (Real.pi : ℂ) * Complex.I * ((((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) - (y.val : ℝ) : ℝ) : ℂ) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
        have h3 : ((x.val : ℤ) - (y.val : ℤ) : ℂ) = (k : ℂ) * (N : ℂ) := by
          have := (div_eq_iff hN).mp h2
          push_cast at this ⊢
          exact this
        have h4 : (x.val : ℤ) - (y.val : ℤ) = k * (N : ℤ) := by exact_mod_cast h3
        have hdvd : (N : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := ⟨k, by linarith⟩
        have hz : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod N) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
        push_cast at hz
        simp only [ZMod.natCast_zmod_val, sub_eq_zero] at hz
        exact hxy hz
      have hgeom : (∑ k ∈ Finset.range N, ω ^ k) * (ω - 1) = ω ^ N - 1 := geom_sum_mul ω N
      have hsum0 : ∑ k ∈ Finset.range N, ω ^ k = 0 := by
        rw [hωN, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
      rw [hsum0, Complex.zero_re]
  have hterm : ∀ ξ : ZMod N, ‖zmodDFT N f ξ‖ ^ 2 =
      ∑ x : ZMod N, ∑ y : ZMod N,
        f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) := by
    intro ξ
    let θ : ZMod N → ℝ := fun x => 2 * Real.pi * ((ξ.val : ℝ) * (x.val : ℝ)) / (N : ℝ)
    have hre : (zmodDFT N f ξ).re = ∑ x : ZMod N, f x * Real.cos (θ x) := by
      unfold zmodDFT
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact congrArg (f x * ·) (zmod_exp_re_im N ξ x).1
    have him : (zmodDFT N f ξ).im = ∑ x : ZMod N, f x * (-Real.sin (θ x)) := by
      unfold zmodDFT
      rw [Complex.im_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact congrArg (f x * ·) (zmod_exp_re_im N ξ x).2
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him, sq, sq,
      Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have hsub : θ x - θ y = 2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ) := by
      dsimp only [θ]; ring
    rw [← hsub, Real.cos_sub]
    ring
  calc ∑ ξ : ZMod N, ‖zmodDFT N f ξ‖ ^ 2
      = ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) :=
        Finset.sum_congr rfl (fun ξ _ => hterm ξ)
    _ = ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ : ZMod N,
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * ((x.val : ℝ) - (y.val : ℝ))) / (N : ℝ)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ x : ZMod N, ∑ y : ZMod N, (f x * f y) * (if x = y then (N : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum, horth x y]
    _ = ∑ x : ZMod N, (N : ℝ) * (f x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        simp [sq, mul_comm]
    _ = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := (Finset.mul_sum ..).symm

/-- **Parseval / Fourier `L²` Haar Convergence Gap for `k`-Fold Convolutions on `ZMod (p ^ L)`**:
Under the spread hypothesis of `zmod_local_fourier_spectral_gap`, summing over all frequencies
`ξ : ZMod (p ^ L)` nontrivial on `H_r = p^r ZMod (p^L)` yields
`∑_{ξ nontrivial on H_r} ‖zmodDFT (p ^ L) ν ξ‖ ^ (2 * k) ≤ (p : ℝ) ^ L * (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k`. -/
theorem zmod_conv_pow_l2_haar_gap {p L r k : ℕ} (hp : p.Prime) (hr : r < L)
    [NeZero (p ^ L)]
    (ν : ZMod (p ^ L) → ℝ) (hν_nonneg : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x : ZMod (p ^ L), ν x = 1)
    {η : ℝ}
    (hspread : η ≤ ∑ x : ZMod (p ^ L),
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ L) => ¬ (p ^ (r + 1) ∣ (x - y).val)),
        ν x * ν y) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ L) => ¬ (p ^ (L - r) ∣ ξ.val)),
        ‖zmodDFT (p ^ L) ν ξ‖ ^ (2 * k) ≤
      (p : ℝ) ^ L * (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k := by
  let S : Finset (ZMod (p ^ L)) :=
    Finset.univ.filter (fun ξ : ZMod (p ^ L) => ¬ (p ^ (L - r) ∣ ξ.val))
  have h1_lt : 1 < p ^ L := one_lt_pow₀ hp.one_lt (by omega)
  have h1_mem : (1 : ZMod (p ^ L)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_one'']
    · intro hdvd
      have hge : 2 ≤ p ^ (L - r) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (L - r) := Nat.pow_le_pow_right hp.pos (by omega)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · exact h1_lt.ne'
  have hbase_nonneg : 0 ≤ 1 - 8 * η / (p : ℝ) ^ (2 * L) := by
    have hgap1 := zmod_local_fourier_spectral_gap hp hr ν hν_nonneg hν_sum hspread
      (Finset.mem_filter.mp h1_mem).2
    linarith [sq_nonneg ‖zmodDFT (p ^ L) ν 1‖]
  have hterm : ∀ ξ ∈ S,
      ‖zmodDFT (p ^ L) ν ξ‖ ^ (2 * k) ≤ (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k := by
    intro ξ hξ
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _)
      (zmod_local_fourier_spectral_gap hp hr ν hν_nonneg hν_sum hspread (Finset.mem_filter.mp hξ).2) k
  have hcard : (S.card : ℝ) ≤ (p : ℝ) ^ L := by
    have hle : S.card ≤ Fintype.card (ZMod (p ^ L)) := Finset.card_le_univ S
    rw [ZMod.card (p ^ L)] at hle
    exact_mod_cast hle
  calc ∑ ξ ∈ S, ‖zmodDFT (p ^ L) ν ξ‖ ^ (2 * k)
      ≤ ∑ _ξ ∈ S, (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ L * (1 - 8 * η / (p : ℝ) ^ (2 * L)) ^ k := by
        gcongr

end ZModLocalFourier

/-! ### Section 4: Exact Zero-Error Multiscale Shannon Entropy Decomposition -/

section MultiscaleShannonEntropy

/-- Finite-sum Shannon entropy (in nats): `H(μ) = ∑ x, negMulLog (μ x)`. -/
noncomputable def zmodShannonEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x : α, Real.negMulLog (μ x)

/-- Pushforward distribution of `μ : G → ℝ` along a group homomorphism `φ : G →+ Q`. -/
def pushDist {G Q : Type*} [AddCommGroup G] [AddCommGroup Q] [Fintype G] [DecidableEq Q]
    (φ : G →+ Q) (μ : G → ℝ) (q : Q) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g

/-- Conditional fiber distribution of `μ : G → ℝ` given `φ g = q`. -/
noncomputable def fiberDist {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [DecidableEq Q]
    (φ : G →+ Q) (μ : G → ℝ) (q : Q) (g : G) : ℝ :=
  if φ g = q ∧ pushDist φ μ q ≠ 0 then μ g / pushDist φ μ q else 0

lemma pushDist_nonneg {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [DecidableEq Q] (φ : G →+ Q) {μ : G → ℝ} (hμ : ∀ g, 0 ≤ μ g) (q : Q) :
    0 ≤ pushDist φ μ q :=
  Finset.sum_nonneg (fun g _ => hμ g)

lemma sum_pushDist {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q] (φ : G →+ Q) (μ : G → ℝ) :
    ∑ q : Q, pushDist φ μ q = ∑ g : G, μ g := by
  unfold pushDist
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) μ

lemma fiberDist_nonneg {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [DecidableEq Q] (φ : G →+ Q) {μ : G → ℝ} (hμ : ∀ g, 0 ≤ μ g) (q : Q) (g : G) :
    0 ≤ fiberDist φ μ q g := by
  unfold fiberDist
  split_ifs
  · exact div_nonneg (hμ g) (pushDist_nonneg φ hμ q)
  · exact le_rfl

lemma pushDist_addConv {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q]
    (φ : G →+ Q) (μ ν : G → ℝ) (r : Q) :
    pushDist φ (zmodAddConv μ ν) r = zmodAddConv (pushDist φ μ) (pushDist φ ν) r := by
  unfold pushDist zmodAddConv
  rw [Finset.sum_comm]
  calc ∑ g : G, ∑ z ∈ Finset.univ.filter (fun z : G => φ z = r), μ g * ν (z - g)
      = ∑ g : G, μ g * ∑ z ∈ Finset.univ.filter (fun z : G => φ z = r), ν (z - g) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.mul_sum]
    _ = ∑ g : G, μ g * ∑ w ∈ Finset.univ.filter (fun w : G => φ w = r - φ g), ν w := by
        apply Finset.sum_congr rfl
        intro g _
        congr 1
        apply Finset.sum_bij (fun z _ => z - g)
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [map_sub, hz]
        · intro z₁ _ z₂ _ h
          exact sub_left_inj.mp h
        · intro w hw
          refine ⟨w + g, ?_, by abel⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [map_add, hw, sub_add_cancel]
        · intro _ _; rfl
    _ = ∑ q : Q, ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q),
          μ g * ∑ w ∈ Finset.univ.filter (fun w : G => φ w = r - φ g), ν w := by
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ q : Q, (∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g) *
          (∑ w ∈ Finset.univ.filter (fun w : G => φ w = r - q), ν w) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro g hg
        rw [(Finset.mem_filter.mp hg).2]

/-- **Exact Chain Rule for `zmodShannonEntropy`**:
`H(μ) = H(φ_* μ) + ∑ q, (φ_* μ)(q) * H(μ | φ = q)`. -/
lemma shannonEntropy_chain_rule {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q]
    (φ : G →+ Q) (μ : G → ℝ) (hμ : ∀ g, 0 ≤ μ g) :
    zmodShannonEntropy μ =
      zmodShannonEntropy (pushDist φ μ) +
        ∑ q : Q, pushDist φ μ q * zmodShannonEntropy (fiberDist φ μ q) := by
  unfold zmodShannonEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)
    (fun g => Real.negMulLog (μ g)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq0 : pushDist φ μ q = 0
  · have hzero : ∀ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g = 0 := by
      have hsum0 : ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g = 0 := hq0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hμ g)).mp hsum0
    have hlhs : ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), Real.negMulLog (μ g) = 0 :=
      Finset.sum_eq_zero (fun g hg => by rw [hzero g hg, Real.negMulLog_zero])
    rw [hlhs, hq0, Real.negMulLog_zero, zero_mul, add_zero]
  · have hfiber_sum :
        zmodShannonEntropy (fiberDist φ μ q) =
          ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q),
            Real.negMulLog (μ g / pushDist φ μ q) := by
      unfold zmodShannonEntropy
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => φ g = q)]
      have hcompl :
          ∑ g ∈ Finset.univ.filter (fun g : G => ¬ φ g = q), Real.negMulLog (fiberDist φ μ q g) = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        have hne : φ g ≠ q := (Finset.mem_filter.mp hg).2
        simp [fiberDist, hne]
      rw [hcompl, add_zero]
      apply Finset.sum_congr rfl
      intro g hg
      have heq : φ g = q := (Finset.mem_filter.mp hg).2
      simp [fiberDist, heq, hq0]
    have hsum_div :
        ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g / pushDist φ μ q = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self hq0
    calc ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), Real.negMulLog (μ g)
        = ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q),
            Real.negMulLog (pushDist φ μ q * (μ g / pushDist φ μ q)) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [mul_div_cancel₀ _ hq0]
      _ = ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q),
            ((μ g / pushDist φ μ q) * Real.negMulLog (pushDist φ μ q) +
              pushDist φ μ q * Real.negMulLog (μ g / pushDist φ μ q)) := by
          apply Finset.sum_congr rfl
          intro g _
          exact Real.negMulLog_mul _ _
      _ = (∑ g ∈ Finset.univ.filter (fun g : G => φ g = q), μ g / pushDist φ μ q) *
            Real.negMulLog (pushDist φ μ q) +
          pushDist φ μ q *
            ∑ g ∈ Finset.univ.filter (fun g : G => φ g = q),
              Real.negMulLog (μ g / pushDist φ μ q) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = Real.negMulLog (pushDist φ μ q) +
            pushDist φ μ q * zmodShannonEntropy (fiberDist φ μ q) := by
          rw [hsum_div, one_mul, hfiber_sum]

/-- **Convolution Cannot Decrease Shannon Entropy**: `H(μ) ≤ H(μ * ν)` for any probability
distribution `ν` on a finite `AddCommGroup G`. -/
lemma shannonEntropy_le_addConv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ ν : G → ℝ) (hμ_nonneg : ∀ g, 0 ≤ μ g) (hν_nonneg : ∀ g, 0 ≤ ν g)
    (hν_sum : ∑ g : G, ν g = 1) :
    zmodShannonEntropy μ ≤ zmodShannonEntropy (zmodAddConv μ ν) := by
  have hshift : ∀ y : G, ∑ z : G, Real.negMulLog (μ (z - y)) = zmodShannonEntropy μ := fun y =>
    Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
  calc zmodShannonEntropy μ
      = ∑ y : G, ν y * zmodShannonEntropy μ := by
        rw [← Finset.sum_mul, hν_sum, one_mul]
    _ = ∑ y : G, ∑ z : G, ν y * Real.negMulLog (μ (z - y)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← hshift y, Finset.mul_sum]
    _ = ∑ z : G, ∑ y : G, ν y * Real.negMulLog (μ (z - y)) := Finset.sum_comm
    _ ≤ ∑ z : G, Real.negMulLog (∑ y : G, ν y * μ (z - y)) := by
        apply Finset.sum_le_sum
        intro z _
        exact Real.concaveOn_negMulLog.le_map_sum
          (fun y _ => hν_nonneg y) hν_sum (fun y _ => hμ_nonneg (z - y))
    _ = zmodShannonEntropy (zmodAddConv μ ν) := by
        unfold zmodShannonEntropy zmodAddConv
        apply Finset.sum_congr rfl
        intro z _
        congr 1
        refine Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun y => ?_)
        simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private lemma fiberDist_addConv_eq_mixture {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q]
    (φ : G →+ Q) (μ ν : G → ℝ)
    (hμ_nonneg : ∀ g, 0 ≤ μ g) (hν_nonneg : ∀ g, 0 ≤ ν g)
    (r : Q) (hP0 : pushDist φ (zmodAddConv μ ν) r ≠ 0) (z : G) :
    fiberDist φ (zmodAddConv μ ν) r z =
      ∑ x : Q, (pushDist φ μ x * pushDist φ ν (r - x) / pushDist φ (zmodAddConv μ ν) r) *
        zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z := by
  set P : ℝ := pushDist φ (zmodAddConv μ ν) r
  by_cases hzr : φ z = r
  · have hterm_x : ∀ x : Q,
        (pushDist φ μ x * pushDist φ ν (r - x) / P) *
          zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z =
          (∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g)) / P := by
      intro x
      dsimp only [zmodAddConv]
      by_cases hx0 : pushDist φ μ x = 0
      · have hμ0 : ∀ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hμ_nonneg g)).mp hx0
        have hsum0 : ∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g) = 0 :=
          Finset.sum_eq_zero (fun g hg => by rw [hμ0 g hg, zero_mul])
        rw [hx0, zero_mul, zero_div, zero_mul, hsum0, zero_div]
      · by_cases hy0 : pushDist φ ν (r - x) = 0
        · have hν0 : ∀ w' ∈ Finset.univ.filter (fun w' : G => φ w' = r - x), ν w' = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => hν_nonneg w')).mp hy0
          have hsum0 : ∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g) = 0 := by
            apply Finset.sum_eq_zero
            intro g hg
            have hφg : φ g = x := (Finset.mem_filter.mp hg).2
            have hφzg : φ (z - g) = r - x := by rw [map_sub, hzr, hφg]
            rw [hν0 (z - g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφzg⟩), mul_zero]
          rw [hy0, mul_zero, zero_div, zero_mul, hsum0, zero_div]
        · have hsum_f :
              ∑ g : G, fiberDist φ μ x g * fiberDist φ ν (r - x) (z - g) =
                (∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g)) /
                  (pushDist φ μ x * pushDist φ ν (r - x)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => φ g = x)]
            have hcompl :
                ∑ g ∈ Finset.univ.filter (fun g : G => ¬ φ g = x),
                  fiberDist φ μ x g * fiberDist φ ν (r - x) (z - g) = 0 := by
              apply Finset.sum_eq_zero
              intro g hg
              have hne : φ g ≠ x := (Finset.mem_filter.mp hg).2
              simp [fiberDist, hne]
            rw [hcompl, add_zero]
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro g hg
            have hφg : φ g = x := (Finset.mem_filter.mp hg).2
            have hφzg : φ (z - g) = r - x := by rw [map_sub, hzr, hφg]
            simp only [fiberDist, hφg, hφzg, ne_eq, hx0, hy0, not_false_eq_true, and_self, ↓reduceIte]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
          rw [hsum_f]
          have hprod_ne : pushDist φ μ x * pushDist φ ν (r - x) ≠ 0 := mul_ne_zero hx0 hy0
          field_simp [hprod_ne, hP0]
    have hfib_eq : fiberDist φ (zmodAddConv μ ν) r z = zmodAddConv μ ν z / P := by
      unfold fiberDist
      simp only [hzr, ne_eq, hP0, not_false_eq_true, and_self, ↓reduceIte, P]
    rw [hfib_eq]
    calc zmodAddConv μ ν z / P
        = (∑ g : G, μ g * ν (z - g)) / P := rfl
      _ = (∑ x : Q, ∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g)) / P := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ = ∑ x : Q, (∑ g ∈ Finset.univ.filter (fun g : G => φ g = x), μ g * ν (z - g)) / P := by
          simp_rw [div_eq_mul_inv]
          exact Finset.sum_mul ..
      _ = ∑ x : Q, (pushDist φ μ x * pushDist φ ν (r - x) / P) *
            zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z :=
          Finset.sum_congr rfl (fun x _ => (hterm_x x).symm)
  · simp only [fiberDist, hzr, false_and, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hconv0 : zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z = 0 := by
      unfold zmodAddConv
      apply Finset.sum_eq_zero
      intro g _
      by_cases hφg : φ g = x
      · have hφzg : φ (z - g) ≠ r - x := by
          intro h
          apply hzr
          rw [map_sub, hφg] at h
          exact sub_left_inj.mp h
        have hf0 : fiberDist φ ν (r - x) (z - g) = 0 := by
          unfold fiberDist
          simp only [hφzg, false_and, ↓reduceIte]
        rw [hf0, mul_zero]
      · have hf0 : fiberDist φ μ x g = 0 := by
          unfold fiberDist
          simp only [hφg, false_and, ↓reduceIte]
        rw [hf0, zero_mul]
    rw [hconv0, mul_zero]

/-- **Exact Zero-Error Quotient Conditioning Lower Bound for Shannon Entropy**:
For any group homomorphism `φ : G →+ Q` between finite `AddCommGroup`s and probability
distributions `μ, ν : G → ℝ`,
`H(μ * ν) - H(μ) ≥ (H(φ_* μ * φ_* ν) - H(φ_* μ)) + ∑_{x, y} (φ_* μ)(x) (φ_* ν)(y) (H(μ_x * ν_y) - H(μ_x))`. -/
theorem zmod_multiscale_entropy_lower_bound {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [Fintype G] [Fintype Q] [DecidableEq Q]
    (φ : G →+ Q) (μ ν : G → ℝ)
    (hμ_nonneg : ∀ g, 0 ≤ μ g) (hν_nonneg : ∀ g, 0 ≤ ν g)
    (hν_sum : ∑ g : G, ν g = 1) :
    (zmodShannonEntropy (zmodAddConv (pushDist φ μ) (pushDist φ ν)) - zmodShannonEntropy (pushDist φ μ)) +
      ∑ x : Q, ∑ y : Q,
        pushDist φ μ x * pushDist φ ν y *
          (zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν y)) -
            zmodShannonEntropy (fiberDist φ μ x)) ≤
      zmodShannonEntropy (zmodAddConv μ ν) - zmodShannonEntropy μ := by
  have hconv_nonneg : ∀ z : G, 0 ≤ zmodAddConv μ ν z := fun z =>
    Finset.sum_nonneg (fun g _ => mul_nonneg (hμ_nonneg g) (hν_nonneg (z - g)))
  have hchain_μ := shannonEntropy_chain_rule φ μ hμ_nonneg
  have hchain_conv := shannonEntropy_chain_rule φ (zmodAddConv μ ν) hconv_nonneg
  have hpush_conv : pushDist φ (zmodAddConv μ ν) = zmodAddConv (pushDist φ μ) (pushDist φ ν) :=
    funext (pushDist_addConv φ μ ν)
  have hfiber_conc :
      ∑ r : Q, ∑ x : Q,
        pushDist φ μ x * pushDist φ ν (r - x) *
          zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x))) ≤
      ∑ r : Q, pushDist φ (zmodAddConv μ ν) r * zmodShannonEntropy (fiberDist φ (zmodAddConv μ ν) r) := by
    apply Finset.sum_le_sum
    intro r _
    set P : ℝ := pushDist φ (zmodAddConv μ ν) r
    have hP_eq : P = ∑ x : Q, pushDist φ μ x * pushDist φ ν (r - x) := by
      dsimp only [P]
      rw [pushDist_addConv]
      rfl
    have hP_nonneg : 0 ≤ P := pushDist_nonneg φ hconv_nonneg r
    by_cases hP0 : P = 0
    · have hzero : ∀ x : Q, pushDist φ μ x * pushDist φ ν (r - x) = 0 := by
        have hsum0 : ∑ x : Q, pushDist φ μ x * pushDist φ ν (r - x) = 0 := hP_eq.symm.trans hP0
        exact fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun y _ => mul_nonneg (pushDist_nonneg φ hμ_nonneg y)
              (pushDist_nonneg φ hν_nonneg (r - y)))).mp hsum0 x (Finset.mem_univ x)
      rw [hP0, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero (fun x _ => by rw [hzero x, zero_mul]))
    · have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
      let w : Q → ℝ := fun x => pushDist φ μ x * pushDist φ ν (r - x) / P
      have hw_nonneg : ∀ x ∈ (Finset.univ : Finset Q), 0 ≤ w x := fun x _ =>
        div_nonneg (mul_nonneg (pushDist_nonneg φ hμ_nonneg x)
          (pushDist_nonneg φ hν_nonneg (r - x))) hP_pos.le
      have hw_sum : ∑ x ∈ (Finset.univ : Finset Q), w x = 1 := by
        dsimp only [w]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hP_eq, ← div_eq_mul_inv, div_self hP0]
      have hjensen :
          ∑ x : Q, w x * zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x))) ≤
            zmodShannonEntropy (fiberDist φ (zmodAddConv μ ν) r) := by
        calc ∑ x : Q, w x * zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)))
            = ∑ x : Q, ∑ z : G, w x * Real.negMulLog (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z) := by
              apply Finset.sum_congr rfl
              intro x _
              exact Finset.mul_sum ..
          _ = ∑ z : G, ∑ x : Q, w x * Real.negMulLog (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z) :=
              Finset.sum_comm
          _ ≤ ∑ z : G, Real.negMulLog (∑ x : Q, w x * zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x)) z) := by
              apply Finset.sum_le_sum
              intro z _
              exact Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum (fun x _ =>
                Finset.sum_nonneg (fun g _ =>
                  mul_nonneg (fiberDist_nonneg φ hμ_nonneg x g)
                    (fiberDist_nonneg φ hν_nonneg (r - x) (z - g))))
          _ = zmodShannonEntropy (fiberDist φ (zmodAddConv μ ν) r) := by
              unfold zmodShannonEntropy
              apply Finset.sum_congr rfl
              intro z _
              rw [← fiberDist_addConv_eq_mixture φ μ ν hμ_nonneg hν_nonneg r hP0 z]
      have hmul := mul_le_mul_of_nonneg_left hjensen hP_pos.le
      rw [Finset.mul_sum] at hmul
      refine le_trans ?_ hmul
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [w]
      field_simp [hP0]
  have hreindex :
      ∑ r : Q, ∑ x : Q,
        pushDist φ μ x * pushDist φ ν (r - x) *
          zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν (r - x))) =
      ∑ x : Q, ∑ y : Q,
        pushDist φ μ x * pushDist φ ν y *
          zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν y)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun r => rfl)
  have hpush_ν_sum : ∑ y : Q, pushDist φ ν y = 1 := by
    rw [sum_pushDist, hν_sum]
  have hμ_fiber_expand :
      ∑ x : Q, pushDist φ μ x * zmodShannonEntropy (fiberDist φ μ x) =
        ∑ x : Q, ∑ y : Q, pushDist φ μ x * pushDist φ ν y * zmodShannonEntropy (fiberDist φ μ x) := by
    apply Finset.sum_congr rfl
    intro x _
    calc pushDist φ μ x * zmodShannonEntropy (fiberDist φ μ x)
        = (pushDist φ μ x * zmodShannonEntropy (fiberDist φ μ x)) * ∑ y : Q, pushDist φ ν y := by
          rw [hpush_ν_sum, mul_one]
      _ = ∑ y : Q, pushDist φ μ x * pushDist φ ν y * zmodShannonEntropy (fiberDist φ μ x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
  have hsub_fibers :
      ∑ x : Q, ∑ y : Q,
        pushDist φ μ x * pushDist φ ν y *
          (zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν y)) -
            zmodShannonEntropy (fiberDist φ μ x)) =
      (∑ x : Q, ∑ y : Q,
        pushDist φ μ x * pushDist φ ν y *
          zmodShannonEntropy (zmodAddConv (fiberDist φ μ x) (fiberDist φ ν y))) -
      (∑ x : Q, pushDist φ μ x * zmodShannonEntropy (fiberDist φ μ x)) := by
    rw [hμ_fiber_expand, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hchain_conv, hchain_μ, hsub_fibers]
  have hpush_shannon :
      zmodShannonEntropy (pushDist φ (zmodAddConv μ ν)) =
        zmodShannonEntropy (zmodAddConv (pushDist φ μ) (pushDist φ ν)) :=
    congrArg zmodShannonEntropy hpush_conv
  linarith [hfiber_conc, hreindex, hpush_shannon]

end MultiscaleShannonEntropy

/-! ### Section 5: Greedy Disjoint Interval Covering & Fubini High-Entropy Extraction -/

section GreedyCoverAndFubini

private lemma greedy_disjoint_interval_exists {T : ℕ} (hT : 1 ≤ T) :
    ∀ n : ℕ, ∀ A : Finset ℕ, A.card ≤ n →
      ∃ I : Finset ℕ,
        I ⊆ A ∧
        (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ → Disjoint (Finset.Ico s₁ (s₁ + T)) (Finset.Ico s₂ (s₂ + T))) ∧
        A ⊆ I.biUnion (fun s => Finset.Ico s (s + T))
  | 0, A, hcard => by
      have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hA
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | n + 1, A, hcard => by
      by_cases hA : A.Nonempty
      · let s₀ : ℕ := A.min' hA
        have hs₀_mem : s₀ ∈ A := Finset.min'_mem A hA
        let A₁ : Finset ℕ := A.filter (fun s => s₀ + T ≤ s)
        have hA₁_ssub : A₁ ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hs₀_in : s₀ ∈ A₁ := heq.symm ▸ hs₀_mem
          have hle : s₀ + T ≤ s₀ := (Finset.mem_filter.mp hs₀_in).2
          omega
        have hA₁_card : A₁.card ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hA₁_ssub) hcard)
        obtain ⟨I₁, hI₁_sub, hI₁_disj, hI₁_cov⟩ := greedy_disjoint_interval_exists hT n A₁ hA₁_card
        refine ⟨insert s₀ I₁, Finset.insert_subset hs₀_mem (hI₁_sub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
        · intro s₁ hs₁ s₂ hs₂ hne
          rcases Finset.mem_insert.mp hs₁ with rfl | hs₁'
          · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂'
            · exact (hne rfl).elim
            · have hle : s₀ + T ≤ s₂ := (Finset.mem_filter.mp (hI₁_sub hs₂')).2
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              simp only [Finset.mem_Ico] at hx₁ hx₂
              omega
          · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂'
            · have hle : s₀ + T ≤ s₁ := (Finset.mem_filter.mp (hI₁_sub hs₁')).2
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              simp only [Finset.mem_Ico] at hx₁ hx₂
              omega
            · exact hI₁_disj s₁ hs₁' s₂ hs₂' hne
        · intro a ha
          have hs₀_le : s₀ ≤ a := Finset.min'_le A a ha
          by_cases hlt : a < s₀ + T
          · exact Finset.mem_biUnion.mpr ⟨s₀, Finset.mem_insert_self _ _,
              Finset.mem_Ico.mpr ⟨hs₀_le, hlt⟩⟩
          · have ha₁ : a ∈ A₁ := Finset.mem_filter.mpr ⟨ha, Nat.le_of_not_lt hlt⟩
            obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp (hI₁_cov ha₁)
            exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_of_mem ht, hat⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        subst hA
        exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- **Greedy Disjoint Interval Covering Bound**:
For any `S ⊆ Finset.range k`, `T ≥ 1`, `f : ℕ → ℝ` with `0 ≤ f s ≤ L₀`, and `B_val : ℕ → ℝ`
such that `∑ j ∈ Finset.range T, (L₀ - f (s + j)) ≤ B_val s` for every `s ∈ S` with `s + T ≤ k`,
there exists a pairwise-disjoint family `I ⊆ S.filter (fun s => s + T ≤ k)` of length-`T`
intervals covering `{s ∈ S | s + T ≤ k}` with `I.card ≤ k / T` and
`∑ s ∈ S, (L₀ - f s) ≤ (T : ℝ) * L₀ + ∑ s ∈ I, B_val s`. -/
theorem greedy_disjoint_interval_cover_bound {k T : ℕ} (hT : 1 ≤ T)
    {S : Finset ℕ} (hS : S ⊆ Finset.range k)
    {L₀ : ℝ} {f B_val : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ L₀)
    (hB : ∀ s ∈ S, s + T ≤ k → ∑ j ∈ Finset.range T, (L₀ - f (s + j)) ≤ B_val s) :
    ∃ I : Finset ℕ,
      I ⊆ S.filter (fun s => s + T ≤ k) ∧
      (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ →
        Disjoint (Finset.Ico s₁ (s₁ + T)) (Finset.Ico s₂ (s₂ + T))) ∧
      S.filter (fun s => s + T ≤ k) ⊆ I.biUnion (fun s => Finset.Ico s (s + T)) ∧
      I.card ≤ k / T ∧
      ∑ s ∈ S, (L₀ - f s) ≤ (T : ℝ) * L₀ + ∑ s ∈ I, B_val s := by
  let S' : Finset ℕ := S.filter (fun s => s + T ≤ k)
  let S_tail : Finset ℕ := S.filter (fun s => ¬ (s + T ≤ k))
  obtain ⟨I, hI_sub, hI_disj, hI_cov⟩ := greedy_disjoint_interval_exists hT S'.card S' le_rfl
  have hI_card : I.card ≤ k / T := by
    have hbi_sub : I.biUnion (fun s => Finset.Ico s (s + T)) ⊆ Finset.range k := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      have hs_le : s + T ≤ k := (Finset.mem_filter.mp (hI_sub hs)).2
      have hx_lt : x < s + T := (Finset.mem_Ico.mp hxs).2
      exact Finset.mem_range.mpr (lt_of_lt_of_le hx_lt hs_le)
    have hcard_mul : I.card * T ≤ k := by
      calc I.card * T
          = ∑ _s ∈ I, T := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ s ∈ I, (Finset.Ico s (s + T)).card := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Nat.card_Ico, Nat.add_sub_cancel_left]
        _ = (I.biUnion (fun s => Finset.Ico s (s + T))).card :=
            (Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hI_disj s₁ hs₁ s₂ hs₂ hne)).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card hbi_sub
        _ = k := Finset.card_range k
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hcard_mul
  have hL₀_nonneg : 0 ≤ L₀ := le_trans (hf 0).1 (hf 0).2
  have htail_card : S_tail.card ≤ T := by
    have hsub_ico : S_tail ⊆ Finset.Ico (k + 1 - T) k := by
      intro s hs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hnot : ¬ (s + T ≤ k) := (Finset.mem_filter.mp hs).2
      have hsk : s < k := Finset.mem_range.mp (hS hsS)
      exact Finset.mem_Ico.mpr ⟨by omega, hsk⟩
    have hle := Finset.card_le_card hsub_ico
    rw [Nat.card_Ico] at hle
    omega
  have htail_sum : ∑ s ∈ S_tail, (L₀ - f s) ≤ (T : ℝ) * L₀ := by
    calc ∑ s ∈ S_tail, (L₀ - f s)
        ≤ ∑ _s ∈ S_tail, L₀ := Finset.sum_le_sum (fun s _ => by linarith [(hf s).1])
      _ = (S_tail.card : ℝ) * L₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * L₀ := by
          have : (S_tail.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast htail_card
          gcongr
  have hS'_sum : ∑ s ∈ S', (L₀ - f s) ≤ ∑ s ∈ I, B_val s := by
    calc ∑ s ∈ S', (L₀ - f s)
        ≤ ∑ s ∈ I.biUnion (fun t => Finset.Ico t (t + T)), (L₀ - f s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_cov (fun s _ _ => by linarith [(hf s).2])
      _ = ∑ t ∈ I, ∑ s ∈ Finset.Ico t (t + T), (L₀ - f s) :=
          Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hI_disj s₁ hs₁ s₂ hs₂ hne)
      _ = ∑ t ∈ I, ∑ j ∈ Finset.range T, (L₀ - f (t + j)) := by
          apply Finset.sum_congr rfl
          intro t _
          symm
          apply Finset.sum_bij (fun j _ => t + j)
          · intro j hj
            have hjt : j < T := Finset.mem_range.mp hj
            exact Finset.mem_Ico.mpr ⟨Nat.le_add_right t j, by omega⟩
          · intro j₁ _ j₂ _ h
            exact Nat.add_left_cancel h
          · intro s hs
            rcases Finset.mem_Ico.mp hs with ⟨hts, hlt⟩
            exact ⟨s - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
      _ ≤ ∑ t ∈ I, B_val t := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' := Finset.mem_filter.mp (hI_sub ht)
          exact hB t ht'.1 ht'.2
  have hsplit : ∑ s ∈ S, (L₀ - f s) = ∑ s ∈ S', (L₀ - f s) + ∑ s ∈ S_tail, (L₀ - f s) := by
    simpa [S', S_tail] using (Finset.sum_filter_add_sum_filter_not S
      (fun s => s + T ≤ k) (fun s => L₀ - f s)).symm
  exact ⟨I, hI_sub, hI_disj, hI_cov, hI_card, by linarith⟩

/-- **Fubini High-Entropy Good-`y*` Extraction**:
For a nonempty finite set `Y_set` with `h : α → ℝ` (`0 ≤ h y ≤ M`, average `μ_h`) and
`g : α → ℝ` (`0 ≤ g y`, average `≤ δ`), and any `ε ∈ (0, 1)`, there exists `y* ∈ Y_set`
simultaneously achieving `h y* ≥ μ_h - ε * M` and `g y* ≤ (4 / ε) * δ`. -/
theorem fubini_high_entropy_good_y_exists {α : Type*} [DecidableEq α]
    {Y_set : Finset α} (hY : Y_set.Nonempty)
    {h g : α → ℝ} {M μ_h δ ε : ℝ}
    (hh : ∀ y ∈ Y_set, 0 ≤ h y ∧ h y ≤ M)
    (havg_h : (∑ y ∈ Y_set, h y) / (Y_set.card : ℝ) = μ_h)
    (hg : ∀ y ∈ Y_set, 0 ≤ g y)
    (havg_g : (∑ y ∈ Y_set, g y) / (Y_set.card : ℝ) ≤ δ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ y_star ∈ Y_set, μ_h - ε * M ≤ h y_star ∧ g y_star ≤ (4 / ε) * δ := by
  have hN_pos : (0 : ℝ) < (Y_set.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  obtain ⟨y₀, hy₀⟩ := hY
  have hM_nonneg : 0 ≤ M := le_trans (hh y₀ hy₀).1 (hh y₀ hy₀).2
  have hμ_nonneg : 0 ≤ μ_h := by
    rw [← havg_h]
    exact div_nonneg (Finset.sum_nonneg (fun y hy => (hh y hy).1)) hN_pos.le
  have hδ_nonneg : 0 ≤ δ :=
    le_trans (div_nonneg (Finset.sum_nonneg (fun y hy => hg y hy)) hN_pos.le) havg_g
  let A : Finset α := Y_set.filter (fun y => μ_h - ε * M ≤ h y)
  let Ac : Finset α := Y_set.filter (fun y => ¬ (μ_h - ε * M ≤ h y))
  have hA_card_ge : (ε / 2) * (Y_set.card : ℝ) ≤ (A.card : ℝ) := by
    by_cases hM0 : M = 0
    · have hh0 : ∀ y ∈ Y_set, h y = 0 := fun y hy =>
        le_antisymm (hM0 ▸ (hh y hy).2) (hh y hy).1
      have hμ0 : μ_h = 0 := by
        rw [← havg_h, Finset.sum_eq_zero hh0, zero_div]
      have hAeq : A = Y_set := by
        ext y
        simp only [A, Finset.mem_filter, and_iff_left_iff_imp]
        intro hy
        rw [hμ0, hM0, hh0 y hy]
        linarith
      rw [hAeq]
      nlinarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have hsum_h : ∑ y ∈ Y_set, h y = μ_h * (Y_set.card : ℝ) := by
        rw [← havg_h, div_mul_cancel₀ _ hN_pos.ne']
      have hsplit : ∑ y ∈ Y_set, h y = ∑ y ∈ A, h y + ∑ y ∈ Ac, h y := by
        simpa [A, Ac] using (Finset.sum_filter_add_sum_filter_not Y_set
          (fun y => μ_h - ε * M ≤ h y) h).symm
      have hcard_split : (A.card : ℝ) + (Ac.card : ℝ) = (Y_set.card : ℝ) := by
        have hsum1 := Finset.sum_filter_add_sum_filter_not Y_set
          (fun y => μ_h - ε * M ≤ h y) (fun _ => (1 : ℝ))
        simpa [A, Ac] using hsum1
      have hA_le : ∑ y ∈ A, h y ≤ (A.card : ℝ) * M := by
        calc ∑ y ∈ A, h y ≤ ∑ _y ∈ A, M :=
              Finset.sum_le_sum (fun y hy => (hh y (Finset.mem_filter.mp hy).1).2)
          _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      have hAc_le : ∑ y ∈ Ac, h y ≤ (Ac.card : ℝ) * (μ_h - ε * M) := by
        calc ∑ y ∈ Ac, h y ≤ ∑ _y ∈ Ac, (μ_h - ε * M) :=
              Finset.sum_le_sum (fun y hy => le_of_not_ge (Finset.mem_filter.mp hy).2)
          _ = (Ac.card : ℝ) * (μ_h - ε * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hAc_eq : (Ac.card : ℝ) = (Y_set.card : ℝ) - (A.card : ℝ) := by linarith
      rw [hAc_eq] at hAc_le
      have hkey : ε * M * (Y_set.card : ℝ) ≤ (A.card : ℝ) * (M - μ_h + ε * M) := by
        linarith
      have h2M : (A.card : ℝ) * (M - μ_h + ε * M) ≤ (A.card : ℝ) * (2 * M) := by
        have : M - μ_h + ε * M ≤ 2 * M := by nlinarith
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      have h2M_pos : 0 < 2 * M := by positivity
      have hstep : ((ε / 2) * (Y_set.card : ℝ)) * (2 * M) ≤ (A.card : ℝ) * (2 * M) := by
        linarith
      exact le_of_mul_le_mul_right hstep h2M_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA_card_ge
  have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA_pos)
  have hex_g : ∃ y ∈ A, g y ≤ (2 / ε) * δ := by
    by_contra! hgt
    have hsum_gt : (A.card : ℝ) * ((2 / ε) * δ) < ∑ y ∈ A, g y := by
      calc (A.card : ℝ) * ((2 / ε) * δ)
          = ∑ _y ∈ A, (2 / ε) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ y ∈ A, g y := Finset.sum_lt_sum_of_nonempty hA_ne hgt
    have hsum_le : ∑ y ∈ A, g y ≤ δ * (Y_set.card : ℝ) := by
      calc ∑ y ∈ A, g y
          ≤ ∑ y ∈ Y_set, g y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y hy _ => hg y hy)
        _ ≤ δ * (Y_set.card : ℝ) := (div_le_iff₀ hN_pos).mp havg_g
    have hlow : δ * (Y_set.card : ℝ) ≤ (A.card : ℝ) * ((2 / ε) * δ) := by
      have hcancel : (ε / 2) * (Y_set.card : ℝ) * ((2 / ε) * δ) = δ * (Y_set.card : ℝ) := by
        field_simp [hε_pos.ne']
      calc δ * (Y_set.card : ℝ)
          = ((ε / 2) * (Y_set.card : ℝ)) * ((2 / ε) * δ) := hcancel.symm
        _ ≤ (A.card : ℝ) * ((2 / ε) * δ) := by gcongr
    linarith
  obtain ⟨y_star, hy_A, hgy⟩ := hex_g
  have hy_mem := Finset.mem_filter.mp hy_A
  refine ⟨y_star, hy_mem.1, hy_mem.2, ?_⟩
  have h24 : (2 / ε) * δ ≤ (4 / ε) * δ := by
    have : (2 / ε : ℝ) ≤ 4 / ε := by gcongr; norm_num
    exact mul_le_mul_of_nonneg_right this hδ_nonneg
  exact le_trans hgy h24

end GreedyCoverAndFubini

/-! ### Section 6: Crowning Finite-Scale Assembly (`theoremA1a_tree_free_lq_inverse_core`) -/

section TheoremA1aAssembly

/-- **Single-Slice Additive Theorem A1(a)(iii) Assembly**:
Given a fixed scale-`k` distribution with `0 ≤ avgCondH1 s ≤ L₀`, pairwise-disjoint window
superadditivity `∑_{s ∈ I} winInc s ≤ totalInc`, and the local Fourier + KVM scale-`L`
implication on active windows `s ∈ S` (`s + T ≤ k`), the repaired additive lower bound
`(1 / k) * ∑_{s ∈ S} avgCondH1 s ≥ (|S| / k - 2 * ε) * L₀` holds unconditionally under
acyclic parameter bounds `δ_loc ≤ ε`, `C_loc * totalInc ≤ (ε / 2) * k * L₀`, and `T / k ≤ ε / 2`. -/
lemma theoremA1a_fixed_slice_additive_core {k T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    {S : Finset ℕ} (hS : S ⊆ Finset.range k)
    {L₀ ε δ_loc C_loc totalInc : ℝ} (hL₀ : 0 < L₀) (hε_nonneg : 0 ≤ ε) (hC_loc : 0 ≤ C_loc)
    {avgCondH1 winInc : ℕ → ℝ}
    (havg_bounds : ∀ s, 0 ≤ avgCondH1 s ∧ avgCondH1 s ≤ L₀)
    (hsuperadd : ∀ I : Finset ℕ, I ⊆ S.filter (fun s => s + T ≤ k) →
      (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ →
        Disjoint (Finset.Ico s₁ (s₁ + T)) (Finset.Ico s₂ (s₂ + T))) →
      ∑ s ∈ I, winInc s ≤ totalInc)
    (hlocal_kvm : ∀ s ∈ S, s + T ≤ k →
      ∑ j ∈ Finset.range T, (L₀ - avgCondH1 (s + j)) ≤ δ_loc * (T : ℝ) * L₀ + C_loc * winInc s)
    (hδ_loc : δ_loc ≤ ε)
    (hinc_budget : C_loc * totalInc ≤ (ε / 2) * (k : ℝ) * L₀)
    (hT_budget : (T : ℝ) / (k : ℝ) ≤ ε / 2) :
    ((S.card : ℝ) / (k : ℝ) - 2 * ε) * L₀ ≤ (1 / (k : ℝ)) * ∑ s ∈ S, avgCondH1 s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let B_val : ℕ → ℝ := fun s => ε * (T : ℝ) * L₀ + C_loc * winInc s
  have hlocal_eps : ∀ s ∈ S, s + T ≤ k →
      ∑ j ∈ Finset.range T, (L₀ - avgCondH1 (s + j)) ≤ B_val s := by
    intro s hs hst
    have h1 := hlocal_kvm s hs hst
    have hTL₀ : 0 ≤ (T : ℝ) * L₀ := by positivity
    have h2 : δ_loc * ((T : ℝ) * L₀) ≤ ε * ((T : ℝ) * L₀) :=
      mul_le_mul_of_nonneg_right hδ_loc hTL₀
    dsimp only [B_val]
    linarith
  obtain ⟨I, hI_sub, hI_disj, _, hI_card, hdef_bound⟩ :=
    greedy_disjoint_interval_cover_bound hT hS havg_bounds hlocal_eps
  have hI_T_le : (I.card : ℝ) * (T : ℝ) ≤ (k : ℝ) := by
    have hnat : I.card * T ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp hI_card
    exact_mod_cast hnat
  have hB_sum : ∑ s ∈ I, B_val s ≤ ε * (k : ℝ) * L₀ + C_loc * totalInc := by
    have hwin_sum : ∑ s ∈ I, winInc s ≤ totalInc := hsuperadd I hI_sub hI_disj
    calc ∑ s ∈ I, B_val s
        = (I.card : ℝ) * (ε * (T : ℝ) * L₀) + C_loc * ∑ s ∈ I, winInc s := by
          dsimp only [B_val]
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((I.card : ℝ) * (T : ℝ)) * (ε * L₀) + C_loc * ∑ s ∈ I, winInc s := by ring
      _ ≤ (k : ℝ) * (ε * L₀) + C_loc * totalInc :=
          add_le_add (mul_le_mul_of_nonneg_right hI_T_le (mul_nonneg hε_nonneg hL₀.le))
            (mul_le_mul_of_nonneg_left hwin_sum hC_loc)
      _ = ε * (k : ℝ) * L₀ + C_loc * totalInc := by ring
  have hT_le : (T : ℝ) * L₀ ≤ (ε / 2) * (k : ℝ) * L₀ := by
    have hTk : (T : ℝ) ≤ (ε / 2) * (k : ℝ) := (div_le_iff₀ hk_pos).mp hT_budget
    have := mul_le_mul_of_nonneg_right hTk hL₀.le
    linarith
  have hdef_total : ∑ s ∈ S, (L₀ - avgCondH1 s) ≤ 2 * ε * (k : ℝ) * L₀ := by
    linarith
  have hsum_ident : ∑ s ∈ S, (L₀ - avgCondH1 s) = (S.card : ℝ) * L₀ - ∑ s ∈ S, avgCondH1 s := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_ge : ((S.card : ℝ) - 2 * ε * (k : ℝ)) * L₀ ≤ ∑ s ∈ S, avgCondH1 s := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum_ge hk_pos.le
  calc ((S.card : ℝ) / (k : ℝ) - 2 * ε) * L₀
      = ((S.card : ℝ) - 2 * ε * (k : ℝ)) * L₀ / (k : ℝ) := by
        field_simp [hk_pos.ne']
    _ ≤ (∑ s ∈ S, avgCondH1 s) / (k : ℝ) := hdiv
    _ = (1 / (k : ℝ)) * ∑ s ∈ S, avgCondH1 s := by ring

/-- **Abstract Fubini--Greedy `y`-Dependent Scale Selection
(`fubini_greedy_y_dependent_scale_selection`)**:
Combines:
* Fubini high-entropy good-`y*` extraction (`fubini_high_entropy_good_y_exists`), and
* Greedy disjoint interval covering (`greedy_disjoint_interval_cover_bound`),

with a **`y`-dependent scale set `S : α → Finset ℕ`** (matching Lemma 3.2(b) where
`S = S(y*)` depends on the chosen slice `y*`), zero tree regularization, and acyclic
parameter constraints (`δ_loc ≤ ε`, `C_loc * (4 / ε_fub) * eps_KVM ≤ ε / 2`,
`T / k ≤ ε / 2`), extracting `y* ∈ Y_set` achieving BOTH high global entropy
`h y* ≥ μ_h - ε_fub * M` AND the additive lower bound on `S y*`:
`(1 / k : ℝ) * ∑ s ∈ S y*, avgCondH1 y* s ≥ ((S y*).card / k - 2 * ε) * L₀`.

The concrete `ZMod (p ^ L)` local Fourier spectral gap (`zmod_local_fourier_spectral_gap`),
Parseval Haar mixing gap (`zmod_conv_pow_l2_haar_gap`), and multiscale Shannon entropy
inequality (`zmod_multiscale_entropy_lower_bound`) are proved separately in Sections 3--4
above; instantiating the concrete `ZMod` measures via Tao--Vu BSG and KVM submodularity
belongs to Tier 2. -/
theorem fubini_greedy_y_dependent_scale_selection {α : Type*} [DecidableEq α]
    {Y_set : Finset α} (hY : Y_set.Nonempty)
    {k T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (S : α → Finset ℕ) (hS : ∀ y ∈ Y_set, S y ⊆ Finset.range k)
    {L₀ M μ_h ε ε_fub δ_loc C_loc eps_KVM : ℝ}
    (hL₀ : 0 < L₀)
    (hε_pos : 0 < ε) (hε_fub_pos : 0 < ε_fub) (hε_fub_lt : ε_fub < 1)
    (hC_loc : 0 ≤ C_loc)
    {h totalInc : α → ℝ} {avgCondH1 winInc : α → ℕ → ℝ}
    (hh : ∀ y ∈ Y_set, 0 ≤ h y ∧ h y ≤ M)
    (havg_h : (∑ y ∈ Y_set, h y) / (Y_set.card : ℝ) = μ_h)
    (htotal_nonneg : ∀ y ∈ Y_set, 0 ≤ totalInc y)
    (hbsg_kvm : (∑ y ∈ Y_set, totalInc y) / (Y_set.card : ℝ) ≤ eps_KVM * (k : ℝ) * L₀)
    (havg_bounds : ∀ y ∈ Y_set, ∀ s, 0 ≤ avgCondH1 y s ∧ avgCondH1 y s ≤ L₀)
    (hsuperadd : ∀ y ∈ Y_set, ∀ I : Finset ℕ, I ⊆ (S y).filter (fun s => s + T ≤ k) →
      (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ →
        Disjoint (Finset.Ico s₁ (s₁ + T)) (Finset.Ico s₂ (s₂ + T))) →
      ∑ s ∈ I, winInc y s ≤ totalInc y)
    (hlocal_kvm : ∀ y ∈ Y_set, ∀ s ∈ S y, s + T ≤ k →
      ∑ j ∈ Finset.range T, (L₀ - avgCondH1 y (s + j)) ≤ δ_loc * (T : ℝ) * L₀ + C_loc * winInc y s)
    (hδ_budget : δ_loc ≤ ε)
    (heps_budget : C_loc * (4 / ε_fub) * eps_KVM ≤ ε / 2)
    (hT_budget : (T : ℝ) / (k : ℝ) ≤ ε / 2) :
    ∃ y_star ∈ Y_set,
      μ_h - ε_fub * M ≤ h y_star ∧
      totalInc y_star ≤ (4 / ε_fub) * (eps_KVM * (k : ℝ) * L₀) ∧
      (((S y_star).card : ℝ) / (k : ℝ) - 2 * ε) * L₀ ≤
        (1 / (k : ℝ)) * ∑ s ∈ S y_star, avgCondH1 y_star s := by
  obtain ⟨y_star, hy_mem, hh_star, hinc_star⟩ :=
    fubini_high_entropy_good_y_exists hY hh havg_h htotal_nonneg hbsg_kvm hε_fub_pos hε_fub_lt
  have hC_inc_budget : C_loc * totalInc y_star ≤ (ε / 2) * (k : ℝ) * L₀ := by
    have hkL₀ : 0 ≤ (k : ℝ) * L₀ := by positivity
    calc C_loc * totalInc y_star
        ≤ C_loc * ((4 / ε_fub) * (eps_KVM * (k : ℝ) * L₀)) :=
          mul_le_mul_of_nonneg_left hinc_star hC_loc
      _ = (C_loc * (4 / ε_fub) * eps_KVM) * ((k : ℝ) * L₀) := by ring
      _ ≤ (ε / 2) * ((k : ℝ) * L₀) := mul_le_mul_of_nonneg_right heps_budget hkL₀
      _ = (ε / 2) * (k : ℝ) * L₀ := by ring
  have hadd := theoremA1a_fixed_slice_additive_core hk hT (hS y_star hy_mem) hL₀ hε_pos.le hC_loc
    (havg_bounds y_star hy_mem) (hsuperadd y_star hy_mem) (hlocal_kvm y_star hy_mem)
    hδ_budget hC_inc_budget hT_budget
  exact ⟨y_star, hy_mem, hh_star, hinc_star, hadd⟩

end TheoremA1aAssembly

end LocalFieldLqSlicing
