module

public import LocalFieldLqSlicing.V2QuotientJensenAndCharpNonClosure
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# V5 Analytic & Combinatorial Core Lemmas for Higher-Dimensional Ultrametric $L^q$-Inverse Theory

This module formalizes five clean, non-vacuous analytic and algebraic helper theorems used in
Section 5 of Paper II unconditionally
(0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings):

1. `elementary_nakayama_p_torsion_eq`:
   Elementary $L$-fold Nakayama iteration on `p^L`-torsion abelian groups (`H ≤ N + p • H`
   and `p^L • H = 0` imply `H = N`).
2. `pair_mass_coset_concentration_avg`:
   Pair-collision averaging bound (`P(X - X' ∈ W) ≥ 1 - δ` implies `∃ x₀, ν(x₀ + W) ≥ 1 - δ`).
3. `interval_transition_block_count_le_d`:
   Interval pigeonhole bound on scale-block transitions (`S.card ≤ d`).
4. `quotient_fiber_jensen_gibbs_step`:
   Exact base-`b` Quotient–Fiber Jensen–Gibbs inequality for any finite map `f : G → Q`.
5. `near_far_all_q_rpow_ineq`:
   All-$q \in (1, \infty)$ near/far $L^q$ power inequality
   `(A + B)^(q - 1) ≤ 2^(max 0 (q - 2)) * (A^(q - 1) + B^(min 1 (q - 1)))`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace LocalFieldLqSlicing

/-! ## Theorem 1: Elementary $L$-Fold Nakayama Iteration on $p^L$-Torsion Groups -/

/-- **Elementary $L$-Fold Nakayama Lemma on $p^L$-Torsion Abelian Groups**:
If `N ≤ H` are subgroups of an `AddCommGroup G` such that `H ≤ N + p • H` and every element
of `H` is annihilated by `p ^ L`, then `H = N`. -/
theorem elementary_nakayama_p_torsion_eq {G : Type*} [AddCommGroup G]
    {H N : AddSubgroup G} (hNH : N ≤ H) (p L : ℕ)
    (hstep : ∀ h ∈ H, ∃ n ∈ N, ∃ h' ∈ H, h = n + p • h')
    (htors : ∀ h ∈ H, (p ^ L) • h = 0) :
    H = N := by
  have hiter : ∀ k : ℕ, ∀ h ∈ H, ∃ n ∈ N, ∃ h' ∈ H, h = n + (p ^ k) • h' := by
    intro k
    induction k with
    | zero =>
      intro h hh
      exact ⟨0, N.zero_mem, h, hh, by simp⟩
    | succ k ih =>
      intro h hh
      obtain ⟨n₁, hn₁, h₁, hh₁, rfl⟩ := ih h hh
      obtain ⟨n₂, hn₂, h₂, hh₂, hh₁_eq⟩ := hstep h₁ hh₁
      refine ⟨n₁ + (p ^ k) • n₂, N.add_mem hn₁ (N.nsmul_mem hn₂ (p ^ k)), h₂, hh₂, ?_⟩
      rw [hh₁_eq, smul_add, ← add_assoc, pow_succ', mul_nsmul]
  refine le_antisymm ?_ hNH
  intro h hh
  obtain ⟨n, hn, h', hh', rfl⟩ := hiter L h hh
  rw [htors h' hh', add_zero]
  exact hn

/-! ## Theorem 2: Collision-to-Maximum-Coset Concentration -/

/-- **Pair-Collision Coset Concentration Averaging**:
If a probability distribution `ν` on a finite `AddCommGroup G` satisfies the pair-collision bound
`∑ x, ∑ y, (if x - y ∈ W then ν x * ν y else 0) ≥ 1 - δ` for a subgroup `W : AddSubgroup G`,
then there exists a coset representative `x₀ : G` with `ν(x₀ + W) ≥ 1 - δ`. -/
theorem pair_mass_coset_concentration_avg {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν) (W : AddSubgroup G) {δ : ℝ}
    (hpair : ∑ x : G, ∑ y : G, (if x - y ∈ W then ν x * ν y else 0) ≥ 1 - δ) :
    ∃ x₀ : G, (∑ z ∈ Finset.univ.filter (fun z : G => z - x₀ ∈ W), ν z) ≥ 1 - δ := by
  let f : G → ℝ := fun x => ∑ z ∈ Finset.univ.filter (fun z : G => z - x ∈ W), ν z
  have hpair_eq :
      ∑ x : G, ∑ y : G, (if x - y ∈ W then ν x * ν y else 0) = ∑ x : G, ν x * f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmem : ∀ y : G, (x - y ∈ W) ↔ (y - x ∈ W) := fun y => by
      rw [← W.neg_mem_iff, neg_sub]
    calc
      ∑ y : G, (if x - y ∈ W then ν x * ν y else 0)
          = ∑ y : G, (if y - x ∈ W then ν x * ν y else 0) :=
            Finset.sum_congr rfl fun y _ => by simp only [hmem y]
      _ = ∑ y ∈ Finset.univ.filter (fun y : G => y - x ∈ W), ν x * ν y :=
            (Finset.sum_filter (fun y : G => y - x ∈ W) (fun y => ν x * ν y)).symm
      _ = ν x * f x := (Finset.mul_sum _ _ _).symm
  have huniv : (Finset.univ : Finset G).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ x : G, ν x = 0 := by
      rw [h, Finset.sum_empty]
    linarith [hν.2]
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ f huniv
  refine ⟨x₀, ?_⟩
  have hbound : ∑ x : G, ν x * f x ≤ f x₀ := by
    calc
      ∑ x : G, ν x * f x
          ≤ ∑ x : G, ν x * f x₀ :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hx₀_max x (Finset.mem_univ x)) (hν.1 x)
      _ = (∑ x : G, ν x) * f x₀ := (Finset.sum_mul _ _ _).symm
      _ = f x₀ := by rw [hν.2, one_mul]
  linarith [hpair, hpair_eq, hbound]

/-! ## Theorem 3: Interval Pigeonhole Bound on Scale-Block Transitions -/

/-- **Interval Transition-Block Count Bound**:
For `L₀ > 0` and any `d`-tuple of exponents `a : Fin d → ℕ`, the set of scale blocks
`j : Fin T` whose open interval `(j * L₀, (j + 1) * L₀)` strictly contains at least one
exponent `a i` has cardinality at most `d`. -/
theorem interval_transition_block_count_le_d (d T L₀ : ℕ) (hL₀ : 0 < L₀) (a : Fin d → ℕ) :
    (Finset.univ.filter (fun j : Fin T =>
      ∃ i : Fin d, j.1 * L₀ < a i ∧ a i < (j.1 + 1) * L₀)).card ≤ d := by
  set S := Finset.univ.filter (fun j : Fin T =>
    ∃ i : Fin d, j.1 * L₀ < a i ∧ a i < (j.1 + 1) * L₀)
  let g : ↥S → Fin d := fun x => Classical.choose (Finset.mem_filter.mp x.2).2
  have hg_spec : ∀ x : ↥S, x.1.1 * L₀ < a (g x) ∧ a (g x) < (x.1.1 + 1) * L₀ :=
    fun x => Classical.choose_spec (Finset.mem_filter.mp x.2).2
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hx := hg_spec x
    have hy := hg_spec y
    rw [hxy] at hx
    have hlt1 : x.1.1 * L₀ < (y.1.1 + 1) * L₀ := lt_trans hx.1 hy.2
    have hlt2 : y.1.1 * L₀ < (x.1.1 + 1) * L₀ := lt_trans hy.1 hx.2
    have h1 : x.1.1 < y.1.1 + 1 := (Nat.mul_lt_mul_right hL₀).mp hlt1
    have h2 : y.1.1 < x.1.1 + 1 := (Nat.mul_lt_mul_right hL₀).mp hlt2
    exact Subtype.ext (Fin.ext (by omega))
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin d) := Fintype.card_le_of_injective g hg_inj
    _ = d := Fintype.card_fin d

/-! ## Theorem 4: Exact Base-`b` Quotient–Fiber Jensen–Gibbs Inequality -/

/-- Pushforward of `p : G → ℝ` along a map `f : G → Q`. -/
def fiberPush {G Q : Type*} [Fintype G] [DecidableEq Q] (f : G → Q) (p : G → ℝ) (c : Q) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), p z

/-- Conditional distribution of `p : G → ℝ` on the `f`-fiber over `c : Q`. -/
noncomputable def fiberCondDist {G Q : Type*} [Fintype G] [DecidableEq Q]
    (f : G → Q) (p : G → ℝ) (c : Q) (z : G) : ℝ :=
  if f z = c then p z / fiberPush f p c else 0

private lemma fiberPush_nonneg {G Q : Type*} [Fintype G] [DecidableEq Q]
    (f : G → Q) {p : G → ℝ} (hp : ∀ z, 0 ≤ p z) (c : Q) :
    0 ≤ fiberPush f p c :=
  Finset.sum_nonneg fun z _ => hp z

private lemma sum_fiberPush {G Q : Type*} [Fintype G] [Fintype Q] [DecidableEq Q]
    (f : G → Q) (p : G → ℝ) :
    ∑ c : Q, fiberPush f p c = ∑ z : G, p z := by
  unfold fiberPush
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

private lemma fiberCondDist_nonneg {G Q : Type*} [Fintype G] [DecidableEq Q]
    (f : G → Q) {p : G → ℝ} (hp : ∀ z, 0 ≤ p z) (c : Q) (z : G) :
    0 ≤ fiberCondDist f p c z := by
  unfold fiberCondDist
  split_ifs
  · exact div_nonneg (hp z) (fiberPush_nonneg f hp c)
  · exact le_rfl

private lemma sum_fiberCondDist {G Q : Type*} [Fintype G] [DecidableEq Q]
    (f : G → Q) (p : G → ℝ) (c : Q) (hpos : 0 < fiberPush f p c) :
    ∑ z : G, fiberCondDist f p c z = 1 := by
  unfold fiberCondDist
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

private lemma negMulLog_mul_nonneg_v5 {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.negMulLog (c * t) = t * Real.negMulLog c + c * Real.negMulLog t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.negMulLog]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt ht_pos)]
      ring

private lemma shannonEntropy_fiber_decomp {G Q : Type*} [Fintype G] [Fintype Q] [DecidableEq Q]
    (f : G → Q) {α : G → ℝ} (hα : ∀ z, 0 ≤ α z) :
    shannonEntropy α =
      shannonEntropy (fiberPush f α) +
        ∑ c ∈ Finset.univ.filter (fun c : Q => 0 < fiberPush f α c),
          fiberPush f α c * shannonEntropy (fiberCondDist f α c) := by
  have hfib : ∀ c : Q,
      ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), Real.negMulLog (α z) =
      Real.negMulLog (fiberPush f α c) +
        if 0 < fiberPush f α c then fiberPush f α c * shannonEntropy (fiberCondDist f α c) else 0 := by
    intro c
    rcases eq_or_lt_of_le (fiberPush_nonneg f hα c) with h0 | hpos
    · have hα0 : ∀ z ∈ Finset.univ.filter (fun z : G => f z = c), α z = 0 := fun z hz =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hα w)).mp h0.symm z hz
      have hsum0 : ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), Real.negMulLog (α z) = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [hα0 z hz, Real.negMulLog]
      rw [hsum0]
      simp [← h0, Real.negMulLog]
    · simp only [hpos, ↓reduceIte]
      have hsh :
          shannonEntropy (fiberCondDist f α c) =
            ∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              Real.negMulLog (fiberCondDist f α c z) := by
        unfold shannonEntropy
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [fiberCondDist, hz, Real.negMulLog]
      have hterm : ∀ z ∈ Finset.univ.filter (fun z : G => f z = c),
          Real.negMulLog (α z) =
            fiberCondDist f α c z * Real.negMulLog (fiberPush f α c) +
              fiberPush f α c * Real.negMulLog (fiberCondDist f α c z) := by
        intro z hz
        have hzc : f z = c := (Finset.mem_filter.mp hz).2
        have hmul : α z = fiberPush f α c * fiberCondDist f α c z := by
          simp [fiberCondDist, hzc, mul_div_cancel₀ _ (ne_of_gt hpos)]
        rw [hmul, negMulLog_mul_nonneg_v5 (le_of_lt hpos) (fiberCondDist_nonneg f hα c z)]
      have hsum_c :
          ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), fiberCondDist f α c z = 1 := by
        rw [← sum_fiberCondDist f α c hpos]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [fiberCondDist, hz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hsum_c, one_mul, hsh]
  unfold shannonEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

private lemma log_expect_fiber_decomp {G Q : Type*} [Fintype G] [Fintype Q] [DecidableEq Q]
    (f : G → Q) {α β : G → ℝ}
    (hα : ∀ z, 0 ≤ α z) (hβ : ∀ z, 0 ≤ β z) (hsupp : ∀ z, 0 < α z → 0 < β z) :
    ∑ z : G, α z * Real.log (β z) =
      (∑ c : Q, fiberPush f α c * Real.log (fiberPush f β c)) +
        ∑ c ∈ Finset.univ.filter (fun c : Q => 0 < fiberPush f α c),
          fiberPush f α c * ∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z) := by
  have hfib : ∀ c : Q,
      ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), α z * Real.log (β z) =
      fiberPush f α c * Real.log (fiberPush f β c) +
        if 0 < fiberPush f α c then
          fiberPush f α c * ∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z)
        else 0 := by
    intro c
    rcases eq_or_lt_of_le (fiberPush_nonneg f hα c) with h0 | hpos
    · have hα0 : ∀ z ∈ Finset.univ.filter (fun z : G => f z = c), α z = 0 := fun z hz =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hα w)).mp h0.symm z hz
      have hsum0 : ∑ z ∈ Finset.univ.filter (fun z : G => f z = c), α z * Real.log (β z) = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [hα0 z hz]
      simp [hsum0, ← h0]
    · simp only [hpos, ↓reduceIte]
      have hβc_pos : 0 < fiberPush f β c := by
        unfold fiberPush at hpos ⊢
        obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have hz₀_pos : 0 < α z₀ := lt_of_le_of_ne (hα z₀) (Ne.symm hz₀_ne)
        exact Finset.sum_pos' (fun w _ => hβ w) ⟨z₀, hz₀_mem, hsupp z₀ hz₀_pos⟩
      have hinner :
          ∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z) =
            ∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              fiberCondDist f α c z * Real.log (fiberCondDist f β c z) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [fiberCondDist, hz]
      have hterm : ∀ z ∈ Finset.univ.filter (fun z : G => f z = c),
          α z * Real.log (β z) =
            α z * Real.log (fiberPush f β c) +
              fiberPush f α c * (fiberCondDist f α c z * Real.log (fiberCondDist f β c z)) := by
        intro z hz
        have hzc : f z = c := (Finset.mem_filter.mp hz).2
        rcases eq_or_lt_of_le (hα z) with hαz0 | hαz_pos
        · simp [← hαz0, fiberCondDist, hzc]
        · have hβz_pos : 0 < β z := hsupp z hαz_pos
          have hcond_β_pos : 0 < fiberCondDist f β c z := by
            simp only [fiberCondDist, hzc, ↓reduceIte]
            exact div_pos hβz_pos hβc_pos
          have hβ_eq : β z = fiberPush f β c * fiberCondDist f β c z := by
            simp [fiberCondDist, hzc, mul_div_cancel₀ _ (ne_of_gt hβc_pos)]
          have hα_eq : α z = fiberPush f α c * fiberCondDist f α c z := by
            simp [fiberCondDist, hzc, mul_div_cancel₀ _ (ne_of_gt hpos)]
          rw [hβ_eq, Real.log_mul (ne_of_gt hβc_pos) (ne_of_gt hcond_β_pos), mul_add]
          congr 1
          rw [hα_eq, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hinner]
      rfl
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]

private lemma fiber_cond_shannon_eq_nat {G Q : Type*} [Fintype G] [DecidableEq Q]
    (f : G → Q) {α : G → ℝ} (hα : ∀ z, 0 ≤ α z) (c : Q) (hc : 0 < fiberPush f α c) :
    -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
        if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) =
      fiberPush f α c * shannonEntropy (fiberCondDist f α c) := by
  have hsh :
      shannonEntropy (fiberCondDist f α c) =
        ∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
          Real.negMulLog (fiberCondDist f α c z) := by
    unfold shannonEntropy
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp [fiberCondDist, hz, Real.negMulLog]
  rw [hsh, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzc : f z = c := (Finset.mem_filter.mp hz).2
  by_cases hαz : 0 < α z
  · simp only [gt_iff_lt, hαz, ↓reduceIte, fiberCondDist, hzc, Real.negMulLog]
    field_simp [ne_of_gt hc]
  · have hαz0 : α z = 0 := le_antisymm (not_lt.mp hαz) (hα z)
    simp [gt_iff_lt, hαz0, fiberCondDist, hzc, Real.negMulLog]

private lemma quotient_fiber_jensen_gibbs_step_nat {G Q : Type*} [Fintype G] [Fintype Q]
    [DecidableEq Q] (f : G → Q) {q : ℝ} (hq : 1 < q)
    {α β : G → ℝ} (hα : IsProbDist α) (hβ : IsProbDist β)
    (hsupp : ∀ z : G, α z > 0 → β z > 0) :
    (∑ z : G, if α z > 0 then α z * Real.log ((β z) ^ q / α z) else 0) ≤
      Real.log (∑ c : Q, (fiberPush f β c) ^ q) -
        (q - 1) * (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) else 0) := by
  have hpush_supp : ∀ c : Q, 0 < fiberPush f α c → 0 < fiberPush f β c := by
    intro c hc
    unfold fiberPush at hc ⊢
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hc)
    have hz₀_pos : 0 < α z₀ := lt_of_le_of_ne (hα.1 z₀) (Ne.symm hz₀_ne)
    exact Finset.sum_pos' (fun w _ => hβ.1 w) ⟨z₀, hz₀_mem, hsupp z₀ hz₀_pos⟩
  have hcond_supp : ∀ c : Q, 0 < fiberPush f α c →
      ∀ z : G, 0 < fiberCondDist f α c z → 0 < fiberCondDist f β c z := by
    intro c hc z hz
    have hβc := hpush_supp c hc
    unfold fiberCondDist at hz ⊢
    split_ifs at hz ⊢ with hzc
    · exact div_pos (hsupp z ((div_pos_iff_of_pos_right hc).mp hz)) hβc
    · exact (lt_irrefl (0 : ℝ) hz).elim
  have hLHS_rew :
      (∑ z : G, if α z > 0 then α z * Real.log ((β z) ^ q / α z) else 0) =
        q * (∑ z : G, α z * Real.log (β z)) + shannonEntropy α := by
    unfold shannonEntropy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < α z
    · have hβz : 0 < β z := hsupp z hz
      simp only [gt_iff_lt, hz, ↓reduceIte, Real.negMulLog]
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hβz q)) (ne_of_gt hz), Real.log_rpow hβz]
      ring
    · have hz0 : α z = 0 := le_antisymm (not_lt.mp hz) (hα.1 z)
      simp [gt_iff_lt, hz0, Real.negMulLog]
  have hjensen :
      q * (∑ c : Q, fiberPush f α c * Real.log (fiberPush f β c)) +
          shannonEntropy (fiberPush f α) ≤
        Real.log (∑ c : Q, (fiberPush f β c) ^ q) :=
    jensen_gibbs_lq_step_bound1 hq (fiberPush_nonneg f hα.1) (by rw [sum_fiberPush, hα.2])
      (fiberPush_nonneg f hβ.1) hpush_supp
  set Cpos := Finset.univ.filter (fun c : Q => 0 < fiberPush f α c)
  have hgibbs :
      ∑ c ∈ Cpos, fiberPush f α c *
          (q * (∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z)) +
            shannonEntropy (fiberCondDist f α c)) ≤
        -(q - 1) * ∑ c ∈ Cpos, fiberPush f α c * shannonEntropy (fiberCondDist f α c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc_pos : 0 < fiberPush f α c := (Finset.mem_filter.mp hc).2
    have hβc_pos : 0 < fiberPush f β c := hpush_supp c hc_pos
    have hb2 := jensen_gibbs_lq_step_bound2 hq
      (fiberCondDist_nonneg f hα.1 c) (sum_fiberCondDist f α c hc_pos)
      (fiberCondDist_nonneg f hβ.1 c) (sum_fiberCondDist f β c hβc_pos)
      (hcond_supp c hc_pos)
    calc
      fiberPush f α c *
          (q * (∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z)) +
            shannonEntropy (fiberCondDist f α c))
          ≤ fiberPush f α c * (-(q - 1) * shannonEntropy (fiberCondDist f α c)) :=
            mul_le_mul_of_nonneg_left hb2 (le_of_lt hc_pos)
      _ = -(q - 1) * (fiberPush f α c * shannonEntropy (fiberCondDist f α c)) := by ring
  have hH_decomp := shannonEntropy_fiber_decomp f hα.1
  have hL_decomp := log_expect_fiber_decomp f hα.1 hβ.1 hsupp
  have hcond_sum_eq :
      (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) else 0) =
        ∑ c ∈ Cpos, fiberPush f α c * shannonEntropy (fiberCondDist f α c) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact fiber_cond_shannon_eq_nat f hα.1 c (Finset.mem_filter.mp hc).2
  have hLHS_split :
      q * (∑ z : G, α z * Real.log (β z)) + shannonEntropy α =
        (q * (∑ c : Q, fiberPush f α c * Real.log (fiberPush f β c)) +
          shannonEntropy (fiberPush f α)) +
        ∑ c ∈ Cpos, fiberPush f α c *
          (q * (∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z)) +
            shannonEntropy (fiberCondDist f α c)) := by
    rw [hH_decomp, hL_decomp]
    have hmul :
        q * ∑ c ∈ Cpos, fiberPush f α c *
            ∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z) +
          ∑ c ∈ Cpos, fiberPush f α c * shannonEntropy (fiberCondDist f α c) =
        ∑ c ∈ Cpos, fiberPush f α c *
            (q * (∑ z : G, fiberCondDist f α c z * Real.log (fiberCondDist f β c z)) +
              shannonEntropy (fiberCondDist f α c)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  rw [hLHS_rew, hcond_sum_eq]
  linarith [hLHS_split, hjensen, hgibbs]

/-- **Quotient–Fiber Jensen–Gibbs Step (Base-`b` Form)**:
For any finite types `G, Q`, map `f : G → Q`, base `b > 1`, exponent `q > 1`, and probability
distributions `α, β : G → ℝ` with `∀ z, α z > 0 → β z > 0`, letting `barα := fiberPush f α`
and `barβ := fiberPush f β`:
```
(∑ z : G, if α z > 0 then α z * Real.logb b ((β z) ^ q / α z) else 0)
  ≤ Real.logb b (∑ c : Q, (barβ c) ^ q)
    - (q - 1) * (∑ c : Q, if barα c > 0 then
        - (∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
            if α z > 0 then α z * Real.logb b (α z / barα c) else 0) else 0)
``` -/
theorem quotient_fiber_jensen_gibbs_step {G Q : Type*} [Fintype G] [Fintype Q] [DecidableEq Q]
    (f : G → Q) {b q : ℝ} (hb : 1 < b) (hq : 1 < q)
    {α β : G → ℝ} (hα : IsProbDist α) (hβ : IsProbDist β)
    (hsupp : ∀ z : G, α z > 0 → β z > 0) :
    (∑ z : G, if α z > 0 then α z * Real.logb b ((β z) ^ q / α z) else 0) ≤
      Real.logb b (∑ c : Q, (fiberPush f β c) ^ q) -
        (q - 1) * (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.logb b (α z / fiberPush f α c) else 0) else 0) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have hnat := quotient_fiber_jensen_gibbs_step_nat f hq hα hβ hsupp
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlogb_pos)
  have hLHS_eq :
      (∑ z : G, if α z > 0 then α z * Real.logb b ((β z) ^ q / α z) else 0) =
        (∑ z : G, if α z > 0 then α z * Real.log ((β z) ^ q / α z) else 0) / Real.log b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Real.logb
    split_ifs <;> ring
  have hRHS_inner_eq :
      (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.logb b (α z / fiberPush f α c) else 0) else 0) =
        (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) else 0) / Real.log b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [neg_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold Real.logb
      split_ifs <;> ring
    · ring
  rw [hLHS_eq, hRHS_inner_eq]
  unfold Real.logb
  linarith [hdiv, show
      (Real.log (∑ c : Q, (fiberPush f β c) ^ q) -
        (q - 1) * (∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) else 0)) / Real.log b =
      Real.log (∑ c : Q, (fiberPush f β c) ^ q) / Real.log b -
        (q - 1) * ((∑ c : Q, if fiberPush f α c > 0 then
          -(∑ z ∈ Finset.univ.filter (fun z : G => f z = c),
              if α z > 0 then α z * Real.log (α z / fiberPush f α c) else 0) else 0) / Real.log b)
    by ring]

/-! ## Theorem 5: All-$q \in (1, \infty)$ Near/Far $L^q$ Power Inequality -/

private lemma rpow_add_le_add_rpow_unit {r A B : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B) ^ r ≤ A ^ r + B ^ r := by
  rcases eq_or_lt_of_le (add_nonneg hA hB) with hAB0 | hAB_pos
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [hA0, hB0, add_zero, Real.zero_rpow (ne_of_gt hr0), add_zero]
  · have hstep : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ r := by
      intro x hx0 hx1
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · rw [Real.zero_rpow (ne_of_gt hr0)]
      · calc
          x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hr1
    have ha : A / (A + B) ≤ (A / (A + B)) ^ r :=
      hstep (A / (A + B)) (div_nonneg hA (le_of_lt hAB_pos))
        ((div_le_one hAB_pos).mpr (by linarith))
    have hb : B / (A + B) ≤ (B / (A + B)) ^ r :=
      hstep (B / (A + B)) (div_nonneg hB (le_of_lt hAB_pos))
        ((div_le_one hAB_pos).mpr (by linarith))
    have hsum1 : A / (A + B) + B / (A + B) = 1 := by
      rw [← add_div, div_self (ne_of_gt hAB_pos)]
    have hdiv_le : 1 ≤ (A ^ r + B ^ r) / (A + B) ^ r := by
      rw [add_div, ← Real.div_rpow hA (le_of_lt hAB_pos), ← Real.div_rpow hB (le_of_lt hAB_pos)]
      linarith
    have hpow_pos : 0 < (A + B) ^ r := Real.rpow_pos_of_pos hAB_pos r
    exact (one_le_div hpow_pos).mp hdiv_le

/-- **All-$q \in (1, \infty)$ Near/Far $L^q$ Power Inequality**:
For all `1 < q`, `0 ≤ A`, `0 ≤ B ≤ 1`:
`(A + B) ^ (q - 1) ≤ (2 : ℝ) ^ max 0 (q - 2) * (A ^ (q - 1) + B ^ min 1 (q - 1))`. -/
theorem near_far_all_q_rpow_ineq {q A B : ℝ} (hq : 1 < q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    (A + B) ^ (q - 1) ≤
      (2 : ℝ) ^ max (0 : ℝ) (q - 2) * (A ^ (q - 1) + B ^ min (1 : ℝ) (q - 1)) := by
  by_cases hq2 : q ≤ 2
  · have hmax : max (0 : ℝ) (q - 2) = 0 := max_eq_left (by linarith)
    have hmin : min (1 : ℝ) (q - 1) = q - 1 := min_eq_right (by linarith)
    rw [hmax, hmin, Real.rpow_zero, one_mul]
    exact rpow_add_le_add_rpow_unit (by linarith) (by linarith) hA hB
  · have hq2_ge : 2 ≤ q := le_of_not_ge hq2
    have hr1 : 1 ≤ q - 1 := by linarith
    have hmax : max (0 : ℝ) (q - 2) = q - 2 := max_eq_right (by linarith)
    have hmin : min (1 : ℝ) (q - 1) = 1 := min_eq_left hr1
    rw [hmax, hmin, Real.rpow_one]
    have hconv := (convexOn_rpow hr1).2 (Set.mem_Ici.mpr hA) (Set.mem_Ici.mpr hB)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have havg_eq : (1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B = (A + B) / 2 := by ring
    rw [havg_eq, Real.div_rpow (add_nonneg hA hB) zero_le_two] at hconv
    have h2r_pos : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos zero_lt_two (q - 1)
    have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt h2r_pos)
    have hLHS_eq : (2 : ℝ) ^ (q - 1) * ((A + B) ^ (q - 1) / (2 : ℝ) ^ (q - 1)) =
        (A + B) ^ (q - 1) := by
      field_simp [ne_of_gt h2r_pos]
    have h2sub : (2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (q - 1) / 2 := by
      have hsub : q - 2 = (q - 1) - 1 := by ring
      rw [hsub, Real.rpow_sub zero_lt_two, Real.rpow_one]
    have hRHS_eq :
        (2 : ℝ) ^ (q - 1) * ((1 / 2 : ℝ) * A ^ (q - 1) + (1 / 2 : ℝ) * B ^ (q - 1)) =
          (2 : ℝ) ^ (q - 2) * (A ^ (q - 1) + B ^ (q - 1)) := by
      rw [h2sub]; ring
    have hB_le : B ^ (q - 1) ≤ B := by
      rcases eq_or_lt_of_le hB with rfl | hB_pos
      · rw [Real.zero_rpow (by linarith)]
      · calc
          B ^ (q - 1) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB_pos hB1 hr1
          _ = B := Real.rpow_one B
    have h2_nonneg : 0 ≤ (2 : ℝ) ^ (q - 2) := Real.rpow_nonneg zero_le_two (q - 2)
    calc
      (A + B) ^ (q - 1)
          ≤ (2 : ℝ) ^ (q - 2) * (A ^ (q - 1) + B ^ (q - 1)) := by
            rw [← hLHS_eq, ← hRHS_eq]; exact hmul
      _ ≤ (2 : ℝ) ^ (q - 2) * (A ^ (q - 1) + B) :=
            mul_le_mul_of_nonneg_left (by linarith) h2_nonneg

end LocalFieldLqSlicing
