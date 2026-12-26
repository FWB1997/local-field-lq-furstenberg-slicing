module

public import LocalFieldLqSlicing.UltrametricRenyi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# V2 Quotient Jensen–Gibbs Inequality, Asymmetric $L^q$-PFR Transfer, Backward Homomorphism Pullback, and Rank-2 $\mathbb{F}_4$ Shift-Triangular Linear Independence

This module formalizes four core engines unconditionally (0 `sorry`, 0 custom axioms, 0 warnings):

1. `quotient_jensen_gibbs_inequality` (and natural-log form `quotient_jensen_gibbs_inequality_nat`):
   Exact 5-line Quotient Jensen–Gibbs Inequality on any finite abelian group `G` and subgroup
   `H : AddSubgroup G`, combining Jensen's inequality on `G ⧸ H`, Gibbs' inequality on each
   `H`-coset, and the exact subgroup quotient identities for Rényi and Shannon entropy.
2. `quotient_jensen_gibbs_level_set_transfer` (and natural-log form
   `quotient_jensen_gibbs_level_set_transfer_nat`):
   Deduces the level-set Rényi-to-Shannon transfer directly from `quotient_jensen_gibbs_inequality`
   for any factor-2 constant level set `A₁` (independent of PFR/BSG, which remain Tier 2 in the
   asymmetric regime).
3. `lq_backward_hom_pullback` (and core / natural-log / subadditive variants):
   Exact 5-line $L^q$ Backward $\lambda$-Pullback inequality (`1 < q`) via Young's inequality,
   injectivity invariance, pushforward monotonicity, and fiber-cardinality bounds.
4. `rank2_f4_shift_triangular_linear_indep`:
   Auxiliary finite-field linear-algebra lemma proving strict triangular linear independence over
   `ZMod 2` of shifted dual vectors `shiftDual ξ j` (note: Theorem 1.4 / `thm:A2-nonclosure`
   itself is Tier 2 paper-verified and numerically audited via `C12`).
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace LocalFieldLqSlicing

/-! ## Part 0: Base-`Q` Entropies and Probability Distribution Predicate -/

/-- A function `p : α → ℝ` on a finite type is a probability distribution if it is pointwise
nonnegative and sums to `1`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Base-`Q` Shannon entropy `H_{1, Q}(p) = shannonEntropy p / Real.log Q`. -/
noncomputable def shannonEntropyQ {α : Type*} [Fintype α] (Q : ℝ) (p : α → ℝ) : ℝ :=
  shannonEntropy p / Real.log Q

/-- Base-`Q` Rényi entropy of order `q`: `H_{q, Q}(p) = renyiEntropy q p / Real.log Q`. -/
noncomputable def renyiEntropyQ {α : Type*} [Fintype α] (Q q : ℝ) (p : α → ℝ) : ℝ :=
  renyiEntropy q p / Real.log Q

/-! ## Part 1: Quotient Jensen–Gibbs Inequality & Asymmetric $L^q$-PFR Level-Set Transfer -/

private lemma negMulLog_mul_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.negMulLog (c * t) = t * Real.negMulLog c + c * Real.negMulLog t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.negMulLog]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt ht_pos)]
      ring

private lemma mul_negMulLog_div {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d) :
    d * Real.negMulLog (t / d) = Real.negMulLog t + t * Real.log d := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.negMulLog]
  · unfold Real.negMulLog
    rw [Real.log_div (ne_of_gt ht_pos) (ne_of_gt hd)]
    field_simp [ne_of_gt hd]
    ring

/-- **Exact Subgroup Quotient Identity for Shannon Entropy**:
For any finite `AddCommGroup G`, `H : AddSubgroup G`, and probability distribution `u : G → ℝ`:
`H_1(u * U_H) = log |H| + H_1(π_H u)`. -/
theorem subgroup_quotient_shannon_identity {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {u : G → ℝ} (hu : IsProbDist u) :
    shannonEntropy (addConv u (uniformSubgroup H)) =
      Real.log (Nat.card H) + shannonEntropy (quotPush H u) := by
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  unfold shannonEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := (QuotientAddGroup.mk : G → G ⧸ H))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ c : G ⧸ H,
      ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
        Real.negMulLog (addConv u (uniformSubgroup H) y) =
      Real.negMulLog (quotPush H u c) + quotPush H u c * Real.log (Nat.card H) := by
    intro c
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
        Real.negMulLog (addConv u (uniformSubgroup H) y) =
          Real.negMulLog (quotPush H u c / (Nat.card H : ℝ)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [addConv_uniformSubgroup_eq_quotPush, hy]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_quotientAddGroup_mk]
    exact mul_negMulLog_div (quotPush_nonneg H hu.1 c) hcard_pos
  simp_rw [hfib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_quotPush, hu.2, one_mul]
  ring

/-- Normalized conditional distribution of `u : G → ℝ` inside the `H`-coset `c : G ⧸ H`. -/
noncomputable def cosetCondDist {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (u : G → ℝ) (c : G ⧸ H) (y : G) : ℝ :=
  if (QuotientAddGroup.mk y : G ⧸ H) = c then u y / quotPush H u c else 0

private lemma cosetCondDist_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) (c : G ⧸ H) (y : G) :
    0 ≤ cosetCondDist H u c y := by
  unfold cosetCondDist
  split_ifs
  · exact div_nonneg (hu y) (quotPush_nonneg H hu c)
  · exact le_rfl

private lemma sum_cosetCondDist {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (u : G → ℝ) (c : G ⧸ H) (hpos : 0 < quotPush H u c) :
    ∑ y : G, cosetCondDist H u c y = 1 := by
  unfold cosetCondDist
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

private lemma shannonEntropy_coset_decomp {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) :
    shannonEntropy u =
      shannonEntropy (quotPush H u) +
        ∑ c ∈ Finset.univ.filter (fun c : G ⧸ H => 0 < quotPush H u c),
          quotPush H u c * shannonEntropy (cosetCondDist H u c) := by
  have hfib : ∀ c : G ⧸ H,
      ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
        Real.negMulLog (u y) =
      Real.negMulLog (quotPush H u c) +
        if 0 < quotPush H u c then quotPush H u c * shannonEntropy (cosetCondDist H u c) else 0 := by
    intro c
    rcases eq_or_lt_of_le (quotPush_nonneg H hu c) with h0 | hpos
    · have hu0 : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
          u y = 0 := fun y hy =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hu w)).mp h0.symm y hy
      have hsum0 :
          ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
            Real.negMulLog (u y) = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [hu0 y hy, Real.negMulLog]
      rw [hsum0]
      simp [← h0, Real.negMulLog]
    · simp only [hpos, ↓reduceIte]
      have hsh :
          shannonEntropy (cosetCondDist H u c) =
            ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
              Real.negMulLog (cosetCondDist H u c y) := by
        unfold shannonEntropy
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp [cosetCondDist, hy, Real.negMulLog]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
          Real.negMulLog (u y) =
            cosetCondDist H u c y * Real.negMulLog (quotPush H u c) +
              quotPush H u c * Real.negMulLog (cosetCondDist H u c y) := by
        intro y hy
        have hyc : (QuotientAddGroup.mk y : G ⧸ H) = c := (Finset.mem_filter.mp hy).2
        have hmul : u y = quotPush H u c * cosetCondDist H u c y := by
          simp [cosetCondDist, hyc, mul_div_cancel₀ _ (ne_of_gt hpos)]
        rw [hmul, negMulLog_mul_nonneg (le_of_lt hpos) (cosetCondDist_nonneg H hu c y)]
      have hsum_c :
          ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
            cosetCondDist H u c y = 1 := by
        rw [← sum_cosetCondDist H u c hpos]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp [cosetCondDist, hy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hsum_c, one_mul, hsh]
  unfold shannonEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := (QuotientAddGroup.mk : G → G ⧸ H))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

private lemma log_expect_coset_decomp {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {u μ : G → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, u x ≠ 0 → μ x ≠ 0) :
    ∑ y : G, u y * Real.log (μ y) =
      (∑ c : G ⧸ H, quotPush H u c * Real.log (quotPush H μ c)) +
        ∑ c ∈ Finset.univ.filter (fun c : G ⧸ H => 0 < quotPush H u c),
          quotPush H u c * ∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y) := by
  have habs : ∀ x, 0 < u x → 0 < μ x := fun x hx =>
    lt_of_le_of_ne (hμ x) (Ne.symm (hsupp x (ne_of_gt hx)))
  have hfib : ∀ c : G ⧸ H,
      ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
        u y * Real.log (μ y) =
      quotPush H u c * Real.log (quotPush H μ c) +
        if 0 < quotPush H u c then
          quotPush H u c * ∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)
        else 0 := by
    intro c
    rcases eq_or_lt_of_le (quotPush_nonneg H hu c) with h0 | hpos
    · have hu0 : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
          u y = 0 := fun y hy =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hu w)).mp h0.symm y hy
      have hsum0 :
          ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
            u y * Real.log (μ y) = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [hu0 y hy]
      simp [hsum0, ← h0]
    · simp only [hpos, ↓reduceIte]
      have hμc_pos : 0 < quotPush H μ c := by
        unfold quotPush at hpos ⊢
        obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have hy₀_pos : 0 < u y₀ := lt_of_le_of_ne (hu y₀) (Ne.symm hy₀_ne)
        exact Finset.sum_pos' (fun w _ => hμ w) ⟨y₀, hy₀_mem, habs y₀ hy₀_pos⟩
      have hinner :
          ∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y) =
            ∑ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
              cosetCondDist H u c y * Real.log (cosetCondDist H μ c y) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp [cosetCondDist, hy]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
          u y * Real.log (μ y) =
            u y * Real.log (quotPush H μ c) +
              quotPush H u c * (cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)) := by
        intro y hy
        have hyc : (QuotientAddGroup.mk y : G ⧸ H) = c := (Finset.mem_filter.mp hy).2
        rcases eq_or_lt_of_le (hu y) with huy0 | huy_pos
        · simp [← huy0, cosetCondDist, hyc]
        · have hμy_pos : 0 < μ y := habs y huy_pos
          have hcond_μ_pos : 0 < cosetCondDist H μ c y := by
            simp only [cosetCondDist, hyc, ↓reduceIte]
            exact div_pos hμy_pos hμc_pos
          have hμ_eq : μ y = quotPush H μ c * cosetCondDist H μ c y := by
            simp [cosetCondDist, hyc, mul_div_cancel₀ _ (ne_of_gt hμc_pos)]
          have hu_eq : u y = quotPush H u c * cosetCondDist H u c y := by
            simp [cosetCondDist, hyc, mul_div_cancel₀ _ (ne_of_gt hpos)]
          rw [hμ_eq, Real.log_mul (ne_of_gt hμc_pos) (ne_of_gt hcond_μ_pos), mul_add]
          congr 1
          rw [hu_eq, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hinner]
      rfl
  rw [← Finset.sum_fiberwise_of_maps_to (g := (QuotientAddGroup.mk : G → G ⧸ H))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Quotient Jensen–Gibbs Inequality (Natural-Log Form)**:
For any finite abelian group `G`, subgroup `H : AddSubgroup G`, `1 < q`, and probability
distributions `u, μ : G → ℝ` with `∀ x, u x ≠ 0 → μ x ≠ 0`:
`shannonEntropy u + q * (∑ y, u y * Real.log (μ y)) ≤
  -(q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) -
    (shannonEntropy (addConv u (uniformSubgroup H)) - shannonEntropy u))`. -/
theorem quotient_jensen_gibbs_inequality_nat {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {q : ℝ} (hq : 1 < q)
    {u μ : G → ℝ} (hu : IsProbDist u) (hμ : IsProbDist μ)
    (hsupp : ∀ x : G, u x ≠ 0 → μ x ≠ 0) :
    shannonEntropy u + q * (∑ y : G, u y * Real.log (μ y)) ≤
      -(q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) -
        (shannonEntropy (addConv u (uniformSubgroup H)) - shannonEntropy u)) := by
  have habs : ∀ x, 0 < u x → 0 < μ x := fun x hx =>
    lt_of_le_of_ne (hμ.1 x) (Ne.symm (hsupp x (ne_of_gt hx)))
  have hquot_abs : ∀ c : G ⧸ H, 0 < quotPush H u c → 0 < quotPush H μ c := by
    intro c hc
    unfold quotPush at hc ⊢
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hc)
    have hy₀_pos : 0 < u y₀ := lt_of_le_of_ne (hu.1 y₀) (Ne.symm hy₀_ne)
    exact Finset.sum_pos' (fun w _ => hμ.1 w) ⟨y₀, hy₀_mem, habs y₀ hy₀_pos⟩
  have hcoset_abs : ∀ c : G ⧸ H, 0 < quotPush H u c →
      ∀ y : G, 0 < cosetCondDist H u c y → 0 < cosetCondDist H μ c y := by
    intro c hc y hy
    have hμc : 0 < quotPush H μ c := hquot_abs c hc
    unfold cosetCondDist at hy ⊢
    split_ifs at hy ⊢ with hyc
    · exact div_pos (habs y ((div_pos_iff_of_pos_right hc).mp hy)) hμc
    · exact (lt_irrefl (0 : ℝ) hy).elim
  -- Step 1: Jensen bound on the quotient G ⧸ H
  have hjensen :
      q * (∑ c : G ⧸ H, quotPush H u c * Real.log (quotPush H μ c)) +
          shannonEntropy (quotPush H u) ≤
        -(q - 1) * renyiEntropy q (quotPush H μ) := by
    have hb1 := jensen_gibbs_lq_step_bound1 hq (quotPush_nonneg H hu.1)
      (by rw [sum_quotPush, hu.2]) (quotPush_nonneg H hμ.1) hquot_abs
    have hrew : Real.log (∑ c : G ⧸ H, (quotPush H μ c) ^ q) =
        -(q - 1) * renyiEntropy q (quotPush H μ) := by
      unfold renyiEntropy
      have hne : (1 : ℝ) - q ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  -- Step 2: Gibbs bound on each positive-mass H-coset
  set Cpos := Finset.univ.filter (fun c : G ⧸ H => 0 < quotPush H u c)
  have hgibbs :
      ∑ c ∈ Cpos, quotPush H u c *
          (q * (∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)) +
            shannonEntropy (cosetCondDist H u c)) ≤
        -(q - 1) * ∑ c ∈ Cpos, quotPush H u c * shannonEntropy (cosetCondDist H u c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc_pos : 0 < quotPush H u c := (Finset.mem_filter.mp hc).2
    have hμc_pos : 0 < quotPush H μ c := hquot_abs c hc_pos
    have hb2 := jensen_gibbs_lq_step_bound2 hq
      (cosetCondDist_nonneg H hu.1 c) (sum_cosetCondDist H u c hc_pos)
      (cosetCondDist_nonneg H hμ.1 c) (sum_cosetCondDist H μ c hμc_pos)
      (hcoset_abs c hc_pos)
    calc
      quotPush H u c *
          (q * (∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)) +
            shannonEntropy (cosetCondDist H u c))
          ≤ quotPush H u c * (-(q - 1) * shannonEntropy (cosetCondDist H u c)) :=
            mul_le_mul_of_nonneg_left hb2 (le_of_lt hc_pos)
      _ = -(q - 1) * (quotPush H u c * shannonEntropy (cosetCondDist H u c)) := by ring
  -- Step 3: Assemble via exact coset decomposition + subgroup quotient identities
  have hH_decomp := shannonEntropy_coset_decomp H hu.1
  have hL_decomp := log_expect_coset_decomp H hu.1 hμ.1 hsupp
  have hLHS :
      shannonEntropy u + q * (∑ y : G, u y * Real.log (μ y)) =
        (q * (∑ c : G ⧸ H, quotPush H u c * Real.log (quotPush H μ c)) +
          shannonEntropy (quotPush H u)) +
        ∑ c ∈ Cpos, quotPush H u c *
          (q * (∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)) +
            shannonEntropy (cosetCondDist H u c)) := by
    rw [hH_decomp, hL_decomp]
    have hmul :
        q * ∑ c ∈ Cpos, quotPush H u c *
            ∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y) +
          ∑ c ∈ Cpos, quotPush H u c * shannonEntropy (cosetCondDist H u c) =
        ∑ c ∈ Cpos, quotPush H u c *
            (q * (∑ y : G, cosetCondDist H u c y * Real.log (cosetCondDist H μ c y)) +
              shannonEntropy (cosetCondDist H u c)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  have hrenyi_id := subgroup_quotient_renyi_identity H hq hμ.1 hμ.2
  have hshan_id := subgroup_quotient_shannon_identity H hu
  have hRHS_eq :
      -(q - 1) * renyiEntropy q (quotPush H μ) +
          -(q - 1) * ∑ c ∈ Cpos, quotPush H u c * shannonEntropy (cosetCondDist H u c) =
        -(q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) -
          (shannonEntropy (addConv u (uniformSubgroup H)) - shannonEntropy u)) := by
    have hdiff :
        ∑ c ∈ Cpos, quotPush H u c * shannonEntropy (cosetCondDist H u c) =
          shannonEntropy u - shannonEntropy (quotPush H u) := by
      linarith [hH_decomp]
    rw [hdiff, hrenyi_id, hshan_id]
    ring
  linarith [hLHS, hjensen, hgibbs, hRHS_eq]

/-- **Quotient Jensen–Gibbs Inequality (Base-`Q` Form)**:
For a finite abelian group `G`, subgroup `H : AddSubgroup G`, base `Q : ℝ` (`1 < Q`),
exponent `q : ℝ` (`1 < q`), and probability distributions `u, μ : G → ℝ` with
`∀ x, u x ≠ 0 → μ x ≠ 0`:
`shannonEntropyQ Q u + q * (∑ y : G, if u y = 0 then 0 else u y * (Real.log (μ y) / Real.log Q)) ≤
  -(q - 1) * (renyiEntropyQ Q q (addConv μ (uniformSubgroup H)) -
    (shannonEntropyQ Q (addConv u (uniformSubgroup H)) - shannonEntropyQ Q u))`. -/
theorem quotient_jensen_gibbs_inequality {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q)
    {u μ : G → ℝ} (hu : IsProbDist u) (hμ : IsProbDist μ)
    (hsupp : ∀ x : G, u x ≠ 0 → μ x ≠ 0) :
    shannonEntropyQ Q u +
        q * (∑ y : G, if u y = 0 then 0 else u y * (Real.log (μ y) / Real.log Q)) ≤
      -(q - 1) * (renyiEntropyQ Q q (addConv μ (uniformSubgroup H)) -
        (shannonEntropyQ Q (addConv u (uniformSubgroup H)) - shannonEntropyQ Q u)) := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hnat := quotient_jensen_gibbs_inequality_nat H hq hu hμ hsupp
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlogQ_pos)
  have hsum_eq :
      (∑ y : G, if u y = 0 then 0 else u y * (Real.log (μ y) / Real.log Q)) =
        (∑ y : G, u y * Real.log (μ y)) / Real.log Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : u y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte]; ring
  unfold shannonEntropyQ renyiEntropyQ
  rw [hsum_eq]
  have hL :
      shannonEntropy u / Real.log Q + q * ((∑ y : G, u y * Real.log (μ y)) / Real.log Q) =
        (shannonEntropy u + q * (∑ y : G, u y * Real.log (μ y))) / Real.log Q := by
    ring
  have hR :
      -(q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) / Real.log Q -
          (shannonEntropy (addConv u (uniformSubgroup H)) / Real.log Q -
            shannonEntropy u / Real.log Q)) =
        (-(q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) -
          (shannonEntropy (addConv u (uniformSubgroup H)) - shannonEntropy u))) / Real.log Q := by
    ring
  rw [hL, hR]
  exact hdiv

private lemma uniformFinset_isProbDist {β : Type*} [Fintype β]
    {A₁ : Finset β} (hA₁ : A₁.Nonempty) :
    IsProbDist (uniformFinset A₁) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold uniformFinset
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  · unfold uniformFinset
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
    exact mul_one_div_cancel (ne_of_gt hpos)

private lemma shannonEntropy_uniformFinset_eq {β : Type*} [Fintype β]
    {A₁ : Finset β} (hA₁ : A₁.Nonempty) :
    shannonEntropy (uniformFinset A₁) = Real.log (A₁.card : ℝ) := by
  have hpos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  unfold shannonEntropy uniformFinset
  have hsub :
      ∑ z : β, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) =
        ∑ _z ∈ A₁, Real.negMulLog ((1 : ℝ) / (A₁.card : ℝ)) := by
    symm
    calc
      ∑ _z ∈ A₁, Real.negMulLog ((1 : ℝ) / (A₁.card : ℝ))
          = ∑ z ∈ A₁, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) :=
            Finset.sum_congr rfl fun z hz => by simp only [hz, ↓reduceIte]
      _ = ∑ z : β, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) := by
            refine Finset.sum_subset (Finset.subset_univ A₁) fun z _ hz => ?_
            simp [hz, Real.negMulLog]
  rw [hsub, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
  field_simp [ne_of_gt hpos]

/-- **Quotient Jensen–Gibbs Level-Set Transfer (Natural-Log Form)**:
For any finite abelian group `G`, subgroup `H : AddSubgroup G`, `1 < q`, probability distribution
`μ : G → ℝ`, and nonempty factor-2 constant level set `A₁ : Finset G` (`∃ ρ > 0, ∀ x ∈ A₁,
ρ ≤ μ x ∧ μ x ≤ 2 * ρ`) capturing `Real.exp (-η) * ∑ x, (μ x) ^ q ≤ ∑ x ∈ A₁, (μ x) ^ q`,
letting `uA₁ := uniformFinset A₁`:
`renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ ≤
  (shannonEntropy (addConv uA₁ (uniformSubgroup H)) - shannonEntropy uA₁) +
    η / (q - 1) + (q / (q - 1)) * Real.log 2`.
(Independent of PFR/BSG; specializes `quotient_jensen_gibbs_inequality_nat` to `uA₁`.) -/
theorem quotient_jensen_gibbs_level_set_transfer_nat {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {q η : ℝ} (hq : 1 < q)
    {μ : G → ℝ} (hμ : IsProbDist μ)
    {A₁ : Finset G} (hA₁ : A₁.Nonempty)
    (hlevel : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ A₁, ρ ≤ μ x ∧ μ x ≤ 2 * ρ)
    (hcap : Real.exp (-η) * (∑ x : G, (μ x) ^ q) ≤ ∑ x ∈ A₁, (μ x) ^ q) :
    renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ ≤
      (shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) -
        shannonEntropy (uniformFinset A₁)) +
        η / (q - 1) + (q / (q - 1)) * Real.log 2 := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := hlevel
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hqm1_pos : 0 < q - 1 := by linarith
  have hcard_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hu : IsProbDist (uniformFinset A₁) := uniformFinset_isProbDist hA₁
  have hsupp : ∀ x : G, uniformFinset A₁ x ≠ 0 → μ x ≠ 0 := by
    intro x hx
    have hxA : x ∈ A₁ := by
      by_contra hnot
      exact hx (by simp [uniformFinset, hnot])
    exact ne_of_gt (lt_of_lt_of_le hρ_pos (hρ x hxA).1)
  have hqjg := quotient_jensen_gibbs_inequality_nat H hq hu hμ hsupp
  -- Lower bound on ∑ y, uA₁ y * log (μ y)
  have hexp_ge : Real.log ρ ≤ ∑ y : G, uniformFinset A₁ y * Real.log (μ y) := by
    calc
      Real.log ρ = (∑ y : G, uniformFinset A₁ y) * Real.log ρ := by rw [hu.2, one_mul]
      _ = ∑ y : G, uniformFinset A₁ y * Real.log ρ := Finset.sum_mul _ _ _
      _ ≤ ∑ y : G, uniformFinset A₁ y * Real.log (μ y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hy : y ∈ A₁
            · exact mul_le_mul_of_nonneg_left
                (Real.log_le_log hρ_pos (hρ y hy).1) (hu.1 y)
            · simp [uniformFinset, hy]
  -- Upper bound on ∑ x ∈ A₁, (μ x)^q
  have hsumA_le : ∑ x ∈ A₁, (μ x) ^ q ≤ (A₁.card : ℝ) * (2 * ρ) ^ q := by
    calc
      ∑ x ∈ A₁, (μ x) ^ q
          ≤ ∑ _x ∈ A₁, (2 * ρ) ^ q :=
            Finset.sum_le_sum fun x hx =>
              Real.rpow_le_rpow (hμ.1 x) (hρ x hx).2 (le_of_lt hq_pos)
      _ = (A₁.card : ℝ) * (2 * ρ) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsumG_pos : 0 < ∑ x : G, (μ x) ^ q := by
    obtain ⟨x₀, hx₀⟩ := hA₁
    exact Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hμ.1 x) q)
      ⟨x₀, Finset.mem_univ x₀, Real.rpow_pos_of_pos (lt_of_lt_of_le hρ_pos (hρ x₀ hx₀).1) q⟩
  have hlog_cap :
      -η + Real.log (∑ x : G, (μ x) ^ q) ≤
        Real.log (A₁.card : ℝ) + q * Real.log 2 + q * Real.log ρ := by
    have h1 : Real.log (Real.exp (-η) * ∑ x : G, (μ x) ^ q) ≤
        Real.log ((A₁.card : ℝ) * (2 * ρ) ^ q) :=
      Real.log_le_log (mul_pos (Real.exp_pos _) hsumG_pos) (le_trans hcap hsumA_le)
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hsumG_pos), Real.log_exp,
      Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) q)),
      Real.log_rpow (by positivity : (0 : ℝ) < 2 * ρ),
      Real.log_mul (ne_of_gt zero_lt_two) (ne_of_gt hρ_pos)] at h1
    linarith
  have hrenyi_μ : Real.log (∑ x : G, (μ x) ^ q) = -(q - 1) * renyiEntropy q μ := by
    unfold renyiEntropy
    have hne : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hH_uA : shannonEntropy (uniformFinset A₁) = Real.log (A₁.card : ℝ) :=
    shannonEntropy_uniformFinset_eq hA₁
  have hcomb :
      (q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ) ≤
        (q - 1) * (shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) -
          shannonEntropy (uniformFinset A₁)) + η + q * Real.log 2 := by
    have hq_exp : q * Real.log ρ ≤ q * ∑ y : G, uniformFinset A₁ y * Real.log (μ y) :=
      mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hq_pos)
    linarith [hqjg, hlog_cap, hrenyi_μ, hH_uA, hq_exp]
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hqm1_pos)
  have hL :
      ((q - 1) * (renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ)) / (q - 1) =
        renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ := by
    field_simp [ne_of_gt hqm1_pos]
  have hR :
      ((q - 1) * (shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) -
          shannonEntropy (uniformFinset A₁)) + η + q * Real.log 2) / (q - 1) =
        (shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) -
          shannonEntropy (uniformFinset A₁)) + η / (q - 1) + (q / (q - 1)) * Real.log 2 := by
    field_simp [ne_of_gt hqm1_pos]
  rw [hL, hR] at hdiv
  exact hdiv

/-- **Quotient Jensen–Gibbs Level-Set Transfer (Base-`Q` Form)**:
For any finite abelian group `G`, subgroup `H : AddSubgroup G`, base `Q : ℝ` (`1 < Q`),
exponent `q : ℝ` (`1 < q`), probability distribution `μ : G → ℝ`, `0 ≤ ε`, and nonempty factor-2
constant level set `A₁ : Finset G` (`∃ ρ > 0, ∀ x ∈ A₁, ρ ≤ μ x ∧ μ x ≤ 2 * ρ`) capturing
`Q ^ (-ε) * ∑ x, (μ x) ^ q ≤ ∑ x ∈ A₁, (μ x) ^ q`, letting `uA₁ := uniformFinset A₁`:
`renyiEntropyQ Q q (addConv μ (uniformSubgroup H)) - renyiEntropyQ Q q μ ≤
  (shannonEntropyQ Q (addConv uA₁ (uniformSubgroup H)) - shannonEntropyQ Q uA₁) +
    ε / (q - 1) + (q / (q - 1)) * (Real.log 2 / Real.log Q)`.
(Independent of PFR/BSG; specializes `quotient_jensen_gibbs_inequality` to `uA₁`.) -/
theorem quotient_jensen_gibbs_level_set_transfer {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {Q q ε : ℝ} (hQ : 1 < Q) (hq : 1 < q) (_hε : 0 ≤ ε)
    {μ : G → ℝ} (hμ : IsProbDist μ)
    {A₁ : Finset G} (hA₁ : A₁.Nonempty)
    (hlevel : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ A₁, ρ ≤ μ x ∧ μ x ≤ 2 * ρ)
    (hcap : Q ^ (-ε) * (∑ x : G, (μ x) ^ q) ≤ ∑ x ∈ A₁, (μ x) ^ q) :
    renyiEntropyQ Q q (addConv μ (uniformSubgroup H)) - renyiEntropyQ Q q μ ≤
      (shannonEntropyQ Q (addConv (uniformFinset A₁) (uniformSubgroup H)) -
        shannonEntropyQ Q (uniformFinset A₁)) +
        ε / (q - 1) + (q / (q - 1)) * (Real.log 2 / Real.log Q) := by
  have hQ_pos : 0 < Q := lt_trans zero_lt_one hQ
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hcap' : Real.exp (-(ε * Real.log Q)) * (∑ x : G, (μ x) ^ q) ≤ ∑ x ∈ A₁, (μ x) ^ q := by
    have heq : Real.exp (-(ε * Real.log Q)) = Q ^ (-ε) := by
      rw [Real.rpow_def_of_pos hQ_pos]
      congr 1; ring
    rwa [heq]
  have hnat := quotient_jensen_gibbs_level_set_transfer_nat H hq hμ hA₁ hlevel hcap'
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlogQ_pos)
  unfold renyiEntropyQ shannonEntropyQ
  have hL :
      (renyiEntropy q (addConv μ (uniformSubgroup H)) - renyiEntropy q μ) / Real.log Q =
        renyiEntropy q (addConv μ (uniformSubgroup H)) / Real.log Q -
          renyiEntropy q μ / Real.log Q := by
    ring
  have hR :
      ((shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) -
          shannonEntropy (uniformFinset A₁)) +
          ε * Real.log Q / (q - 1) + q / (q - 1) * Real.log 2) / Real.log Q =
        (shannonEntropy (addConv (uniformFinset A₁) (uniformSubgroup H)) / Real.log Q -
          shannonEntropy (uniformFinset A₁) / Real.log Q) +
          ε / (q - 1) + (q / (q - 1)) * (Real.log 2 / Real.log Q) := by
    field_simp [ne_of_gt hlogQ_pos]
  rw [hL, hR] at hdiv
  exact hdiv

/-! ## Part 2: $L^q$ Backward Homomorphism Pullback -/

/-- Pushforward `f_* μ` of a function `μ : α → ℝ` along any map `f : α → β` between finite types. -/
noncomputable def pushforward {α β : Type*} [Fintype α] (f : α → β) (μ : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), μ x

lemma pushforward_nonneg {α β : Type*} [Fintype α] (f : α → β) {μ : α → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (y : β) :
    0 ≤ pushforward f μ y :=
  Finset.sum_nonneg fun x _ => hμ x

lemma sum_pushforward {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (μ : α → ℝ) :
    ∑ y : β, pushforward f μ y = ∑ x : α, μ x := by
  unfold pushforward
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _) μ

lemma pushforward_isProbDist {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    {μ : α → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (pushforward f μ) :=
  ⟨pushforward_nonneg f hμ.1, by rw [sum_pushforward, hμ.2]⟩

lemma pushforward_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (g : β → γ) (f : α → β) (μ : α → ℝ) :
    pushforward g (pushforward f μ) = pushforward (g ∘ f) μ := by
  funext z
  unfold pushforward
  have hfib :
      ∑ y ∈ Finset.univ.filter (fun y : β => g y = z),
        ∑ x ∈ (Finset.univ.filter (fun x : α => g (f x) = z)).filter (fun x => f x = y), μ x =
      ∑ x ∈ Finset.univ.filter (fun x : α => g (f x) = z), μ x :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : α => g (f x) = z))
      (t := Finset.univ.filter (fun y : β => g y = z)) (g := f)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
      μ
  simp only [Function.comp_apply]
  rw [← hfib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyz : g y = z := (Finset.mem_filter.mp hy).2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hfx; exact ⟨by rw [hfx, hyz], hfx⟩
  · intro h; exact h.2

lemma addConv_assoc {G : Type*} [AddCommGroup G] [Fintype G] (p q r : G → ℝ) :
    addConv (addConv p q) r = addConv p (addConv q r) := by
  funext y
  unfold addConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun a => ?_
  have hsub : y - b - (a - b) = y - a := by abel
  simp only [Equiv.subRight_apply, hsub, mul_assoc]

lemma pushforward_addConv {G₂ G₃ : Type*} [AddCommGroup G₂] [AddCommGroup G₃]
    [Fintype G₂] [Fintype G₃] (ρ : G₂ →+ G₃) (f g : G₂ → ℝ) :
    pushforward ρ (addConv f g) = addConv (pushforward ρ f) (pushforward ρ g) := by
  funext z
  unfold pushforward addConv
  rw [Finset.sum_comm]
  have hshift : ∀ x : G₂,
      ∑ y ∈ Finset.univ.filter (fun y : G₂ => ρ y = z), f x * g (y - x) =
        f x * ∑ w ∈ Finset.univ.filter (fun w : G₂ => ρ w = z - ρ x), g w := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun y _ => y - x) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_sub, hy]
    · intro y₁ _ y₂ _ heq; exact sub_left_inj.mp heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨w + x, ?_, add_sub_cancel_right w x⟩
      rw [map_add, hw, sub_add_cancel]
    · intro _ _; rfl
  simp_rw [hshift]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun x : G₂ => ρ x) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxu : ρ x = u := (Finset.mem_filter.mp hx).2
  rw [hxu]

lemma pushforward_uniformSubgroup {G₂ G₃ : Type*} [AddCommGroup G₂] [AddCommGroup G₃]
    [Fintype G₂] [Fintype G₃] (ρ : G₂ →+ G₃) (K : AddSubgroup G₂) :
    pushforward ρ (uniformSubgroup K) = uniformSubgroup (K.map ρ) := by
  funext z
  unfold pushforward uniformSubgroup
  by_cases hz : z ∈ K.map ρ
  · simp only [hz, ↓reduceIte]
    obtain ⟨k₀, hk₀, hρk₀⟩ := hz
    have hfilt :
        ∑ x ∈ Finset.univ.filter (fun x : G₂ => ρ x = z),
          (if x ∈ K then (1 : ℝ) / (Nat.card K : ℝ) else 0) =
        ((Finset.univ.filter (fun x : G₂ => ρ x = z ∧ x ∈ K)).card : ℝ) *
          ((1 : ℝ) / (Nat.card K : ℝ)) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_fib :
        (Finset.univ.filter (fun x : G₂ => ρ x = z ∧ x ∈ K)).card = Nat.card ↥(K ⊓ ρ.ker) := by
      rw [Nat.card_eq_fintype_card]
      symm
      refine Finset.card_bij (fun (t : ↥(K ⊓ ρ.ker)) _ => k₀ + t.1) ?_ ?_ ?_
      · intro t _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [map_add, hρk₀, AddMonoidHom.mem_ker.mp t.2.2, add_zero],
          K.add_mem hk₀ t.2.1⟩
      · intro t₁ _ t₂ _ heq
        exact Subtype.ext (add_left_cancel heq)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hmem : x - k₀ ∈ K ⊓ ρ.ker := by
          refine ⟨K.sub_mem hx.2 hk₀, ?_⟩
          change ρ (x - k₀) = 0
          rw [map_sub, hx.1, hρk₀, sub_self]
        exact ⟨⟨x - k₀, hmem⟩, Finset.mem_univ _, add_sub_cancel k₀ x⟩
    have hcard_eq : (Nat.card K : ℝ) =
        (Nat.card (K.map ρ) : ℝ) * (Nat.card ↥(K ⊓ ρ.ker) : ℝ) := by
      exact_mod_cast card_addSubgroup_eq_mul_map_inf_ker ρ K
    have hker_pos : (0 : ℝ) < (Nat.card ↥(K ⊓ ρ.ker) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hmap_pos : (0 : ℝ) < (Nat.card (K.map ρ) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [hfilt, hcard_fib, hcard_eq]
    field_simp [ne_of_gt hker_pos, ne_of_gt hmap_pos]
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hρx : ρ x = z := (Finset.mem_filter.mp hx).2
    have hxnot : x ∉ K := fun hxK => hz ⟨x, hxK, hρx⟩
    simp [hxnot]

private lemma sum_rpow_pos_of_probDist {α : Type*} [Fintype α] {p : α → ℝ} {q : ℝ}
    (hp : IsProbDist p) : 0 < ∑ x : α, (p x) ^ q := by
  have hex : ∃ x : α, 0 < p x := by
    by_contra h
    push Not at h
    have h0 : ∀ x, p x = 0 := fun x => le_antisymm (h x) (hp.1 x)
    have hsum := hp.2
    simp [h0] at hsum
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hp.1 x) q)
    ⟨x₀, Finset.mem_univ x₀, Real.rpow_pos_of_pos hx₀ q⟩

/-- **Young's Inequality for Rényi Entropy**:
For `1 < q` and probability distributions `ν, μ` on a finite additive group `G`:
`renyiEntropy q μ ≤ renyiEntropy q (addConv ν μ)`. -/
theorem renyiEntropy_addConv_ge {G : Type*} [AddGroup G] [Fintype G]
    {q : ℝ} (hq : 1 < q) {ν μ : G → ℝ} (hν : IsProbDist ν) (hμ : IsProbDist μ) :
    renyiEntropy q μ ≤ renyiEntropy q (addConv ν μ) := by
  have hconv_prob : IsProbDist (addConv ν μ) :=
    ⟨addConv_nonneg hν.1 hμ.1, by rw [sum_addConv, hν.2, hμ.2, mul_one]⟩
  have hpos_conv : 0 < ∑ y : G, (addConv ν μ y) ^ q := sum_rpow_pos_of_probDist hconv_prob
  have hle := sum_addConv_rpow_le (le_of_lt hq) hν.1 hν.2 hμ.1
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  unfold renyiEntropy
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hpos_conv hle) hcoeff

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ q ≤ (∑ x ∈ s, f x) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set S : ℝ := ∑ x ∈ s, f x
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hf0 : ∀ x ∈ s, f x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    have hzero : ∑ x ∈ s, (f x) ^ q = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hf0 x hx, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [hzero, ← hS0, Real.zero_rpow (ne_of_gt hq_pos)]
  · have hterm : ∀ x ∈ s, (f x) ^ q ≤ S ^ q * (f x / S) := by
      intro x hx
      have hfx : 0 ≤ f x := hf x hx
      have hleS : f x ≤ S := Finset.single_le_sum hf hx
      rcases eq_or_lt_of_le hfx with hfx0 | hfx_pos
      · rw [← hfx0, Real.zero_rpow (ne_of_gt hq_pos), zero_div, mul_zero]
      · have hdiv_pos : 0 < f x / S := div_pos hfx_pos hS_pos
        have hdiv_le : f x / S ≤ 1 := (div_le_one hS_pos).mpr hleS
        have hrpow_le : (f x / S) ^ q ≤ f x / S := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hq
        have hmul := mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (le_of_lt hS_pos) q)
        have heq : S ^ q * (f x / S) ^ q = (f x) ^ q := by
          rw [Real.div_rpow (le_of_lt hfx_pos) (le_of_lt hS_pos)]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hS_pos q)]
        linarith
    calc
      ∑ x ∈ s, (f x) ^ q ≤ ∑ x ∈ s, S ^ q * (f x / S) := Finset.sum_le_sum hterm
      _ = S ^ q * ((∑ x ∈ s, f x) / S) := by rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = S ^ q := by rw [div_self (ne_of_gt hS_pos), mul_one]

/-- **Pushforward Monotonicity of Rényi Entropy**:
For `1 < q`, any map `f : α → β` between finite types, and any probability distribution `μ` on `α`:
`renyiEntropy q (pushforward f μ) ≤ renyiEntropy q μ`. -/
theorem renyiEntropy_pushforward_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) {q : ℝ} (hq : 1 < q) {μ : α → ℝ} (hμ : IsProbDist μ) :
    renyiEntropy q (pushforward f μ) ≤ renyiEntropy q μ := by
  have hpos_μ : 0 < ∑ x : α, (μ x) ^ q := sum_rpow_pos_of_probDist hμ
  have hsum_le : ∑ x : α, (μ x) ^ q ≤ ∑ y : β, (pushforward f μ y) ^ q := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (fun x => (μ x) ^ q)]
    refine Finset.sum_le_sum fun y _ => ?_
    exact sum_rpow_le_rpow_sum _ (le_of_lt hq) (fun x _ => hμ.1 x)
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  unfold renyiEntropy
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hpos_μ hsum_le) hcoeff

/-- **Injectivity Invariance of Rényi Entropy**:
For `1 < q` (in fact any `q ≠ 0`), any injective map `f : α → β`, and any function `μ : α → ℝ`:
`renyiEntropy q (pushforward f μ) = renyiEntropy q μ`. -/
theorem renyiEntropy_pushforward_eq_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) {q : ℝ} (hq : 1 < q) (μ : α → ℝ) :
    renyiEntropy q (pushforward f μ) = renyiEntropy q μ := by
  have hq_ne : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  unfold renyiEntropy
  congr 2
  have hsub :
      ∑ y : β, (pushforward f μ y) ^ q =
        ∑ y ∈ Finset.univ.image f, (pushforward f μ y) ^ q := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hempty : Finset.univ.filter (fun x : α => f x = y) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hfx
      exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hfx⟩)
    simp [pushforward, hempty, Real.zero_rpow hq_ne]
  rw [hsub, Finset.sum_image (fun x₁ _ x₂ _ h => hf h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsing : Finset.univ.filter (fun z : α => f z = f x) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hf h, fun h => by rw [h]⟩
  simp [pushforward, hsing]

/-- **Subadditivity of Rényi Entropy under Convolution**:
For `1 < q` and probability distributions `ν, μ` on a finite abelian group `G`:
`renyiEntropy q (addConv ν μ) ≤ renyiEntropy q ν + renyiEntropy q μ`. -/
theorem renyiEntropy_addConv_le_add {G : Type*} [AddCommGroup G] [Fintype G]
    {q : ℝ} (hq : 1 < q) {ν μ : G → ℝ} (hν : IsProbDist ν) (hμ : IsProbDist μ) :
    renyiEntropy q (addConv ν μ) ≤ renyiEntropy q ν + renyiEntropy q μ := by
  let prodDist : G × G → ℝ := fun p => ν p.1 * μ p.2
  have hprod_prob : IsProbDist prodDist := by
    refine ⟨fun p => mul_nonneg (hν.1 p.1) (hμ.1 p.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [prodDist, ← Finset.mul_sum, hμ.2, mul_one, hν.2]
  have hpush_eq : pushforward (fun p : G × G => p.1 + p.2) prodDist = addConv ν μ := by
    funext y
    unfold pushforward addConv
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 + p₁.2 = y := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 + p₂.2 = y := (Finset.mem_filter.mp hp₂).2
      ext
      · exact heq
      · calc
          p₁.2 = y - p₁.1 := eq_sub_of_add_eq' h1
          _ = y - p₂.1 := by rw [heq]
          _ = p₂.2 := (eq_sub_of_add_eq' h2).symm
    · intro x _
      exact ⟨(x, y - x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel x y⟩, rfl⟩
    · intro p hp
      have hpy : p.1 + p.2 = y := (Finset.mem_filter.mp hp).2
      have hp2 : p.2 = y - p.1 := eq_sub_of_add_eq' hpy
      simp [prodDist, hp2]
  have hprod_renyi : renyiEntropy q prodDist = renyiEntropy q ν + renyiEntropy q μ := by
    have hpos_ν : 0 < ∑ x : G, (ν x) ^ q := sum_rpow_pos_of_probDist hν
    have hpos_μ : 0 < ∑ x : G, (μ x) ^ q := sum_rpow_pos_of_probDist hμ
    have hsum : ∑ p : G × G, (prodDist p) ^ q =
        (∑ x : G, (ν x) ^ q) * (∑ y : G, (μ y) ^ q) := by
      rw [Fintype.sum_prod_type]
      simp_rw [prodDist]
      have hterm : ∀ x : G,
          ∑ y : G, (ν x * μ y) ^ q = (ν x) ^ q * ∑ y : G, (μ y) ^ q := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Real.mul_rpow (hν.1 x) (hμ.1 y)
      simp_rw [hterm, ← Finset.sum_mul]
    unfold renyiEntropy
    rw [hsum, Real.log_mul (ne_of_gt hpos_ν) (ne_of_gt hpos_μ), mul_add]
  have hle := renyiEntropy_pushforward_le (fun p : G × G => p.1 + p.2) hq hprod_prob
  rw [hpush_eq, hprod_renyi] at hle
  exact hle

/-- **Fiber-Cardinality Rényi Entropy Bound for Surjective Homomorphisms**:
For `1 < q`, any surjective homomorphism `ρ : G₂ →+ G₃` between finite abelian groups, and any
probability distribution `μ₂` on `G₂`:
`renyiEntropy q μ₂ ≤ renyiEntropy q (pushforward ρ μ₂) +
  Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ))`. -/
theorem renyiEntropy_le_pushforward_add_log_card_div {G₂ G₃ : Type*}
    [AddCommGroup G₂] [AddCommGroup G₃] [Fintype G₂] [Fintype G₃]
    {ρ : G₂ →+ G₃} (hρ : Function.Surjective ρ) {q : ℝ} (hq : 1 < q)
    {μ₂ : G₂ → ℝ} (hμ₂ : IsProbDist μ₂) :
    renyiEntropy q μ₂ ≤
      renyiEntropy q (pushforward ρ μ₂) +
        Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ)) := by
  have hfib_card : ∀ z : G₃,
      (Finset.univ.filter (fun x : G₂ => ρ x = z)).card = Nat.card ρ.ker := by
    intro z
    obtain ⟨x₀, hx₀⟩ := hρ z
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_bij (fun (k : ρ.ker) _ => x₀ + k.1) ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hx₀, AddMonoidHom.mem_ker.mp k.2, add_zero]
    · intro k₁ _ k₂ _ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hmem : x - x₀ ∈ ρ.ker := by
        change ρ (x - x₀) = 0
        rw [map_sub, hx, hx₀, sub_self]
      exact ⟨⟨x - x₀, hmem⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩
  have hcard_mul : Fintype.card G₂ = Fintype.card G₃ * Nat.card ρ.ker := by
    calc
      Fintype.card G₂ = ∑ _x : G₂, (1 : ℕ) := by simp
      _ = ∑ z : G₃, ∑ _x ∈ Finset.univ.filter (fun x : G₂ => ρ x = z), (1 : ℕ) :=
            (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun x : G₂ => ρ x) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))).symm
      _ = ∑ z : G₃, (Finset.univ.filter (fun x : G₂ => ρ x = z)).card := by simp
      _ = ∑ _z : G₃, Nat.card ρ.ker := Finset.sum_congr rfl fun z _ => hfib_card z
      _ = Fintype.card G₃ * Nat.card ρ.ker := by simp
  have hker_pos : (0 : ℝ) < (Nat.card ρ.ker : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hG₃_pos : (0 : ℝ) < (Fintype.card G₃ : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hker_eq : (Nat.card ρ.ker : ℝ) = (Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ) := by
    have hm : (Fintype.card G₂ : ℝ) = (Fintype.card G₃ : ℝ) * (Nat.card ρ.ker : ℝ) := by
      exact_mod_cast hcard_mul
    rw [hm, mul_div_cancel_left₀ _ (ne_of_gt hG₃_pos)]
  have hjensen_fib : ∀ z : G₃,
      (pushforward ρ μ₂ z) ^ q ≤
        (Nat.card ρ.ker : ℝ) ^ (q - 1) *
          ∑ x ∈ Finset.univ.filter (fun x : G₂ => ρ x = z), (μ₂ x) ^ q := by
    intro z
    set F := Finset.univ.filter (fun x : G₂ => ρ x = z)
    have hFcard : (F.card : ℝ) = (Nat.card ρ.ker : ℝ) := by exact_mod_cast hfib_card z
    have hw_nonneg : ∀ x ∈ F, 0 ≤ (1 : ℝ) / (Nat.card ρ.ker : ℝ) := fun _ _ =>
      div_nonneg zero_le_one (le_of_lt hker_pos)
    have hw_sum : ∑ _x ∈ F, (1 : ℝ) / (Nat.card ρ.ker : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hFcard, mul_one_div_cancel (ne_of_gt hker_pos)]
    have hconv := (convexOn_rpow (le_of_lt hq)).map_sum_le (t := F)
      (w := fun _ => (1 : ℝ) / (Nat.card ρ.ker : ℝ)) (p := μ₂)
      hw_nonneg hw_sum (fun x _ => hμ₂.1 x)
    simp only [smul_eq_mul] at hconv
    have hL : (∑ x ∈ F, (1 : ℝ) / (Nat.card ρ.ker : ℝ) * μ₂ x) ^ q =
        (pushforward ρ μ₂ z) ^ q / (Nat.card ρ.ker : ℝ) ^ q := by
      have hFsum : ∑ x ∈ F, μ₂ x = pushforward ρ μ₂ z := rfl
      rw [← Finset.mul_sum, hFsum, one_div_mul_eq_div,
        Real.div_rpow (pushforward_nonneg ρ hμ₂.1 z) (le_of_lt hker_pos)]
    have hR : ∑ x ∈ F, (1 : ℝ) / (Nat.card ρ.ker : ℝ) * (μ₂ x) ^ q =
        (∑ x ∈ F, (μ₂ x) ^ q) / (Nat.card ρ.ker : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [hL, hR] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (le_of_lt hker_pos) q)
    have hkerq_pos : 0 < (Nat.card ρ.ker : ℝ) ^ q := Real.rpow_pos_of_pos hker_pos q
    have hL' : (Nat.card ρ.ker : ℝ) ^ q *
        ((pushforward ρ μ₂ z) ^ q / (Nat.card ρ.ker : ℝ) ^ q) = (pushforward ρ μ₂ z) ^ q :=
      mul_div_cancel₀ _ (ne_of_gt hkerq_pos)
    have hR' : (Nat.card ρ.ker : ℝ) ^ q * ((∑ x ∈ F, (μ₂ x) ^ q) / (Nat.card ρ.ker : ℝ)) =
        (Nat.card ρ.ker : ℝ) ^ (q - 1) * ∑ x ∈ F, (μ₂ x) ^ q := by
      rw [Real.rpow_sub hker_pos, Real.rpow_one]
      ring
    linarith
  have hsum_le :
      ∑ z : G₃, (pushforward ρ μ₂ z) ^ q ≤
        (Nat.card ρ.ker : ℝ) ^ (q - 1) * ∑ x : G₂, (μ₂ x) ^ q := by
    calc
      ∑ z : G₃, (pushforward ρ μ₂ z) ^ q
          ≤ ∑ z : G₃, (Nat.card ρ.ker : ℝ) ^ (q - 1) *
              ∑ x ∈ Finset.univ.filter (fun x : G₂ => ρ x = z), (μ₂ x) ^ q :=
            Finset.sum_le_sum fun z _ => hjensen_fib z
      _ = (Nat.card ρ.ker : ℝ) ^ (q - 1) *
            ∑ z : G₃, ∑ x ∈ Finset.univ.filter (fun x : G₂ => ρ x = z), (μ₂ x) ^ q := by
            rw [← Finset.mul_sum]
      _ = (Nat.card ρ.ker : ℝ) ^ (q - 1) * ∑ x : G₂, (μ₂ x) ^ q := by
            rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun x : G₂ => ρ x) (fun _ _ => Finset.mem_univ _) (fun x => (μ₂ x) ^ q)]
  have hpos_push : 0 < ∑ z : G₃, (pushforward ρ μ₂ z) ^ q :=
    sum_rpow_pos_of_probDist (pushforward_isProbDist ρ hμ₂)
  have hpos_μ₂ : 0 < ∑ x : G₂, (μ₂ x) ^ q := sum_rpow_pos_of_probDist hμ₂
  have hpos_ker_pow : 0 < (Nat.card ρ.ker : ℝ) ^ (q - 1) :=
    Real.rpow_pos_of_pos hker_pos (q - 1)
  have hlog : Real.log (∑ z : G₃, (pushforward ρ μ₂ z) ^ q) ≤
      (q - 1) * Real.log (Nat.card ρ.ker : ℝ) + Real.log (∑ x : G₂, (μ₂ x) ^ q) := by
    have h1 := Real.log_le_log hpos_push hsum_le
    rw [Real.log_mul (ne_of_gt hpos_ker_pow) (ne_of_gt hpos_μ₂),
      Real.log_rpow hker_pos] at h1
    exact h1
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  have hmul := mul_le_mul_of_nonpos_left hlog hcoeff
  have hne : (1 : ℝ) - q ≠ 0 := by linarith
  have hsimp :
      1 / (1 - q) * ((q - 1) * Real.log (Nat.card ρ.ker : ℝ) + Real.log (∑ x : G₂, (μ₂ x) ^ q)) =
        -Real.log (Nat.card ρ.ker : ℝ) + renyiEntropy q μ₂ := by
    unfold renyiEntropy
    field_simp [hne]
    ring
  rw [← hker_eq]
  change renyiEntropy q μ₂ ≤ renyiEntropy q (pushforward ρ μ₂) + Real.log (Nat.card ρ.ker : ℝ)
  unfold renyiEntropy at hsimp hmul ⊢
  linarith [hmul, hsimp]

/-- **Core $L^q$ Backward Homomorphism Pullback (Natural-Log Form)**:
For finite abelian groups `G₁, G₂, G₃`, an injective homomorphism `ι : G₂ →+ G₁`, any homomorphism
`ρ : G₂ →+ G₃`, probability laws `ν₁` on `G₁` and `μ₂` on `G₂`, subgroup `H : AddSubgroup G₁`,
`H_pull := H.comap ι`, and `G_push := H_pull.map ρ`:
`renyiEntropy q (addConv (pushforward ρ μ₂) (uniformSubgroup G_push)) ≤
  renyiEntropy q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H))`. -/
theorem lq_backward_hom_pullback_core_nat {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Fintype G₁] [Fintype G₂] [Fintype G₃]
    {ι : G₂ →+ G₁} (hι : Function.Injective ι) (ρ : G₂ →+ G₃)
    {q : ℝ} (hq : 1 < q)
    {ν₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hν₁ : IsProbDist ν₁) (hμ₂ : IsProbDist μ₂)
    (H : AddSubgroup G₁) :
    renyiEntropy q (addConv (pushforward ρ μ₂) (uniformSubgroup ((H.comap ι).map ρ))) ≤
      renyiEntropy q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) := by
  let H_pull : AddSubgroup G₂ := H.comap ι
  let G_push : AddSubgroup G₃ := H_pull.map ρ
  -- Step 1: Pushforward along ρ reduces Rényi entropy
  have hstep1 :
      renyiEntropy q (addConv (pushforward ρ μ₂) (uniformSubgroup G_push)) ≤
        renyiEntropy q (addConv μ₂ (uniformSubgroup H_pull)) := by
    have hpush :
        pushforward ρ (addConv μ₂ (uniformSubgroup H_pull)) =
          addConv (pushforward ρ μ₂) (uniformSubgroup G_push) := by
      rw [pushforward_addConv, pushforward_uniformSubgroup]
    have hconv_prob : IsProbDist (addConv μ₂ (uniformSubgroup H_pull)) :=
      ⟨addConv_nonneg hμ₂.1 (uniformSubgroup_nonneg _),
        by rw [sum_addConv, hμ₂.2, sum_uniformSubgroup, mul_one]⟩
    rw [← hpush]
    exact renyiEntropy_pushforward_le ρ hq hconv_prob
  -- Step 2: Subgroup quotient identity + injective quotient map + |H_pull| ≤ |H|
  have hstep2 :
      renyiEntropy q (addConv μ₂ (uniformSubgroup H_pull)) ≤
        renyiEntropy q (addConv (pushforward ι μ₂) (uniformSubgroup H)) := by
    have hιμ₂ : IsProbDist (pushforward ι μ₂) := pushforward_isProbDist ι hμ₂
    rw [subgroup_quotient_renyi_identity H_pull hq hμ₂.1 hμ₂.2,
      subgroup_quotient_renyi_identity H hq hιμ₂.1 hιμ₂.2]
    let ιbar : G₂ ⧸ H_pull →+ G₁ ⧸ H := QuotientAddGroup.map H_pull H ι le_rfl
    have hιbar_inj : Function.Injective ιbar := by
      intro c₁ c₂ heq
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective c₂
      change (QuotientAddGroup.mk (ι x₁) : G₁ ⧸ H) = QuotientAddGroup.mk (ι x₂) at heq
      rw [QuotientAddGroup.eq] at heq ⊢
      change ι (-x₁ + x₂) ∈ H
      rw [map_add, map_neg]
      exact heq
    have hquot_push :
        pushforward ιbar (quotPush H_pull μ₂) = quotPush H (pushforward ι μ₂) := by
      have hqp1 : quotPush H_pull μ₂ =
          pushforward (QuotientAddGroup.mk : G₂ → G₂ ⧸ H_pull) μ₂ := by
        funext c; unfold quotPush pushforward; congr 1; ext x; simp
      have hqp2 : quotPush H (pushforward ι μ₂) =
          pushforward (QuotientAddGroup.mk : G₁ → G₁ ⧸ H) (pushforward ι μ₂) := by
        funext c; unfold quotPush pushforward; congr 1; ext x; simp
      rw [hqp1, hqp2, pushforward_comp, pushforward_comp]
      rfl
    have hrenyi_quot :
        renyiEntropy q (quotPush H_pull μ₂) = renyiEntropy q (quotPush H (pushforward ι μ₂)) := by
      rw [← hquot_push]
      exact (renyiEntropy_pushforward_eq_of_injective hιbar_inj hq _).symm
    have hcard_le : Nat.card H_pull ≤ Nat.card H := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective (fun x : H_pull => (⟨ι x.1, x.2⟩ : H)) ?_
      intro x₁ x₂ h
      exact Subtype.ext (hι (congrArg Subtype.val h))
    have hlog_le : Real.log (Nat.card H_pull : ℝ) ≤ Real.log (Nat.card H : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast hcard_le)
    linarith
  -- Step 3: Young's inequality for convolution with ν₁
  have hstep3 :
      renyiEntropy q (addConv (pushforward ι μ₂) (uniformSubgroup H)) ≤
        renyiEntropy q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) := by
    have hιμ₂ : IsProbDist (pushforward ι μ₂) := pushforward_isProbDist ι hμ₂
    have hconv_prob : IsProbDist (addConv (pushforward ι μ₂) (uniformSubgroup H)) :=
      ⟨addConv_nonneg hιμ₂.1 (uniformSubgroup_nonneg _),
        by rw [sum_addConv, hιμ₂.2, sum_uniformSubgroup, mul_one]⟩
    rw [addConv_assoc]
    exact renyiEntropy_addConv_ge hq hν₁ hconv_prob
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- **$L^q$ Backward Homomorphism Pullback (Base-`Q` Form)**:
For finite abelian groups `G₁, G₂, G₃`, an injective homomorphism `ι : G₂ →+ G₁`, a surjective
homomorphism `ρ : G₂ →+ G₃`, probability laws `ν₁` on `G₁` and `μ₂` on `G₂`, subgroup
`H : AddSubgroup G₁`, `H_pull := H.comap ι`, `G_push := H_pull.map ρ`, base `Q > 1`, `q > 1`,
and scale-shift bound
`renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂)) ≤ renyiEntropyQ Q q (pushforward ρ μ₂) + Δ_scale`,
yields BOTH:
1. The raw pullback inequality:
   `renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup G_push)) ≤
     renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H))`, and
2. The exact 5-line $L^q$ Backward $\lambda$-Pullback inequality:
   `renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup G_push)) -
      renyiEntropyQ Q q (pushforward ρ μ₂) ≤
    (renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) -
      renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂))) + Δ_scale`. -/
theorem lq_backward_hom_pullback {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Fintype G₁] [Fintype G₂] [Fintype G₃]
    {ι : G₂ →+ G₁} (hι : Function.Injective ι)
    (ρ : G₂ →+ G₃)
    {Q q Δ_scale : ℝ} (hQ : 1 < Q) (hq : 1 < q)
    {ν₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hν₁ : IsProbDist ν₁) (hμ₂ : IsProbDist μ₂)
    (H : AddSubgroup G₁)
    (hscale : renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂)) ≤
      renyiEntropyQ Q q (pushforward ρ μ₂) + Δ_scale) :
    renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup ((H.comap ι).map ρ))) ≤
      renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) ∧
    renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup ((H.comap ι).map ρ))) -
        renyiEntropyQ Q q (pushforward ρ μ₂) ≤
      (renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) -
        renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂))) + Δ_scale := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hcore :
      renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup ((H.comap ι).map ρ))) ≤
        renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) :=
    div_le_div_of_nonneg_right
      (lq_backward_hom_pullback_core_nat hι ρ hq hν₁ hμ₂ H) (le_of_lt hlogQ_pos)
  exact ⟨hcore, by linarith⟩

/-- **Unconditional Subadditive + Fiber-Cardinality $L^q$ Backward Homomorphism Pullback**:
Automatically discharges `Δ_scale = renyiEntropyQ Q q ν₁ + Real.log (|G₂| / |G₃|) / Real.log Q`
using convolution subadditivity, injectivity invariance of `ι`, and the surjective fiber-cardinality
bound for `ρ`. -/
theorem lq_backward_hom_pullback_subadditive {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Fintype G₁] [Fintype G₂] [Fintype G₃]
    {ι : G₂ →+ G₁} (hι : Function.Injective ι)
    {ρ : G₂ →+ G₃} (hρ : Function.Surjective ρ)
    {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q)
    {ν₁ : G₁ → ℝ} {μ₂ : G₂ → ℝ} (hν₁ : IsProbDist ν₁) (hμ₂ : IsProbDist μ₂)
    (H : AddSubgroup G₁) :
    renyiEntropyQ Q q (addConv (pushforward ρ μ₂) (uniformSubgroup ((H.comap ι).map ρ))) -
        renyiEntropyQ Q q (pushforward ρ μ₂) ≤
      (renyiEntropyQ Q q (addConv (addConv ν₁ (pushforward ι μ₂)) (uniformSubgroup H)) -
        renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂))) +
      renyiEntropyQ Q q ν₁ +
      Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ)) / Real.log Q := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hscale_nat :
      renyiEntropy q (addConv ν₁ (pushforward ι μ₂)) ≤
        renyiEntropy q (pushforward ρ μ₂) +
          (renyiEntropy q ν₁ + Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ))) := by
    have hsub := renyiEntropy_addConv_le_add hq hν₁ (pushforward_isProbDist ι hμ₂)
    have hinj := renyiEntropy_pushforward_eq_of_injective hι hq μ₂
    have hfib := renyiEntropy_le_pushforward_add_log_card_div hρ hq hμ₂
    linarith
  have hscale :
      renyiEntropyQ Q q (addConv ν₁ (pushforward ι μ₂)) ≤
        renyiEntropyQ Q q (pushforward ρ μ₂) +
          (renyiEntropyQ Q q ν₁ +
            Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ)) / Real.log Q) := by
    have hdiv := div_le_div_of_nonneg_right hscale_nat (le_of_lt hlogQ_pos)
    unfold renyiEntropyQ
    have hR :
        (renyiEntropy q (pushforward ρ μ₂) +
            (renyiEntropy q ν₁ + Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ)))) /
            Real.log Q =
          renyiEntropy q (pushforward ρ μ₂) / Real.log Q +
            (renyiEntropy q ν₁ / Real.log Q +
              Real.log ((Fintype.card G₂ : ℝ) / (Fintype.card G₃ : ℝ)) / Real.log Q) := by
      ring
    linarith
  have hres := (lq_backward_hom_pullback hι ρ hQ hq hν₁ hμ₂ H hscale).2
  linarith

/-! ## Part 3: Rank-2 $\mathbb{F}_4$ Shift-Triangular Linear Independence -/

/-- Shifted dual vector `shiftDual ξ j : Fin m → ZMod 2` defined by
`(shiftDual ξ j) k = ξ (k + j)` if `k.val + j.val < m`, and `0` otherwise. -/
def shiftDual {m n : ℕ} (ξ : Fin m → ZMod 2) (j : Fin n) (k : Fin m) : ZMod 2 :=
  if h : k.val + j.val < m then ξ ⟨k.val + j.val, h⟩ else 0

/-- **Strict Shift-Triangular Linear Independence over `ZMod 2`**:
For any `m : ℕ` and nonzero vector `ξ : Fin m → ZMod 2` with highest nonzero index `L : Fin m`
(`ξ L ≠ 0` and `∀ i : Fin m, L < i → ξ i = 0`), the shifted dual vectors
`fun j : Fin (L.val + 1) => shiftDual ξ j` are linearly independent over `ZMod 2`
(since `shiftDual ξ j` has top nonzero coordinate `L - j`, strictly decreasing in `j`). -/
theorem rank2_f4_shift_triangular_linear_indep {m : ℕ} (ξ : Fin m → ZMod 2) (L : Fin m)
    (hL_ne : ξ L ≠ 0) (hL_top : ∀ i : Fin m, L < i → ξ i = 0) :
    LinearIndependent (ZMod 2) (fun j : Fin (L.val + 1) => shiftDual ξ j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ (t : ℕ) (ht : t < L.val + 1), c ⟨t, ht⟩ = 0 := by
    intro t
    refine Nat.strongRecOn t fun n ih hn => ?_
    let k : Fin m := ⟨L.val - n, by omega⟩
    have hEval : (∑ j : Fin (L.val + 1), c j • shiftDual ξ j) k = 0 := by
      rw [hc]; rfl
    rw [Finset.sum_apply] at hEval
    have hsingle :
        ∑ j : Fin (L.val + 1), (c j • shiftDual ξ j) k =
          (c ⟨n, hn⟩ • shiftDual ξ ⟨n, hn⟩) k := by
      refine Finset.sum_eq_single (⟨n, hn⟩ : Fin (L.val + 1)) ?_ ?_
      · intro j _ hjne
        have hjval : j.val ≠ n := fun h => hjne (Fin.ext h)
        rcases lt_or_gt_of_ne hjval with hlt | hgt
        · have hcj : c j = 0 := by
            have := ih j.val hlt j.isLt
            simpa using this
          simp [hcj]
        · have hshift0 : shiftDual ξ j k = 0 := by
            unfold shiftDual
            split_ifs with hltm
            · exact hL_top ⟨k.val + j.val, hltm⟩ (by
                change L.val < k.val + j.val
                dsimp only [k]
                omega)
            · rfl
          simp [hshift0]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hsingle] at hEval
    have hdiag : shiftDual ξ ⟨n, hn⟩ k = ξ L := by
      unfold shiftDual
      have hsum_eq : k.val + n = L.val := by
        dsimp only [k]
        omega
      have hltm : k.val + n < m := by omega
      simp only [hltm, ↓reduceDIte]
      congr 1
      exact Fin.ext hsum_eq
    change c ⟨n, hn⟩ * shiftDual ξ ⟨n, hn⟩ k = 0 at hEval
    rw [hdiag] at hEval
    exact (mul_eq_zero.mp hEval).resolve_right hL_ne
  intro j
  exact hzero j.val j.isLt

end LocalFieldLqSlicing
