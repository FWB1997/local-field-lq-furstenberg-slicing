module

public import LocalFieldLqSlicing.V2QuotientJensenAndCharpNonClosure
public import LocalFieldLqSlicing.CharpFrobeniusAndAffine
public import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# V3 Rank-1 Characteristic-$p$ Disproof Ingredients

This module formalizes the finite-ring Frobenius-splitting and Artin-Schreier algebraic
ingredients of Theorem `thm:A2-rank1-disproof` unconditionally (0 `sorry`, 0 custom axioms, 0 warnings):

1. `coarse_partition_rpow_sum_ge`: coarse-partition $\ell^q$-sum monotonicity (`1 ≤ q`).
2. `frobenius_even_odd_fiber_renyi_upper`: abstract product fiber-cardinality Rényi upper bound.
3. `truncPolyEvenOddEquiv`, `truncPolyEvenProj`, `truncPolyEvenProj_odd_tVar_pow_eq_zero`, and
   `truncPolyRing_frobenius_even_fiber_renyi_upper`: concrete Frobenius even-odd splitting
   `R_{2M} = F_p[t]/(t^{2M}) ≃ W₀^{(2M)} × W₁^{(2M)}` directly on `TruncPolyRing (ZMod p) (2 * M)`,
   annihilation of odd powers `t^{2k+1}`, and exact Rényi fiber bound `H_q(μ) ≤ M + H_q((Π₀)_* μ)`.
4. `rank1_charp_am_gm_window_nonempty`: nonemptiness of the rank-1 char-$p$ AM-GM window.
5. `artin_schreier_norm_poly_nonzero` & `artin_schreier_norm_natDegree_le`:
   norm-form nonvanishing and degree bound over `Polynomial (ZMod 2)`.
6. `artin_schreier_three_map_log_gap` and `uniform_weight_k_fold_frobenius_ceiling`:
   logarithmic gap for the 3-map Artin-Schreier IFS and general $k$-fold uniform-weight ceiling.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace LocalFieldLqSlicing

/-! ## Part 1: Coarse-Partition $\ell^q$-Sum Monotonicity and Fiber Rényi Upper Bound -/

/-- For `1 ≤ q` and a nonnegative function `a : ι → ℝ` on a `Finset ι`,
`∑ i ∈ s, (a i) ^ q ≤ (∑ i ∈ s, a i) ^ q`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set S : ℝ := ∑ i ∈ s, a i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm
    have hzero : ∑ i ∈ s, (a i) ^ q = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [hzero, ← hS0, Real.zero_rpow (ne_of_gt hq_pos)]
  · have hterm : ∀ i ∈ s, (a i) ^ q ≤ S ^ q * (a i / S) := by
      intro i hi
      have hai : 0 ≤ a i := ha i hi
      have hleS : a i ≤ S := Finset.single_le_sum ha hi
      rcases eq_or_lt_of_le hai with hai0 | hai_pos
      · rw [← hai0, Real.zero_rpow (ne_of_gt hq_pos), zero_div, mul_zero]
      · have hdiv_pos : 0 < a i / S := div_pos hai_pos hS_pos
        have hdiv_le : a i / S ≤ 1 := (div_le_one hS_pos).mpr hleS
        have hrpow_le : (a i / S) ^ q ≤ a i / S := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hq
        have hmul := mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (le_of_lt hS_pos) q)
        have heq : S ^ q * (a i / S) ^ q = (a i) ^ q := by
          rw [Real.div_rpow (le_of_lt hai_pos) (le_of_lt hS_pos)]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hS_pos q)]
        linarith
    calc
      ∑ i ∈ s, (a i) ^ q ≤ ∑ i ∈ s, S ^ q * (a i / S) := Finset.sum_le_sum hterm
      _ = S ^ q * ((∑ i ∈ s, a i) / S) := by rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = S ^ q := by rw [div_self (ne_of_gt hS_pos), mul_one]

/-- **Coarse-Partition $\ell^q$-Sum Monotonicity**:
For any map `f : α → β` between finite types, `1 ≤ q`, and nonnegative `μ : α → ℝ`:
`∑ x : α, (μ x) ^ q ≤ ∑ y : β, (∑ x ∈ Finset.univ.filter (fun x => f x = y), μ x) ^ q`. -/
theorem coarse_partition_rpow_sum_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {q : ℝ} (hq : 1 ≤ q) {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    ∑ x : α, (μ x) ^ q ≤
      ∑ y : β, (∑ x ∈ Finset.univ.filter (fun x => f x = y), μ x) ^ q := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _) (fun x => (μ x) ^ q)]
  exact Finset.sum_le_sum fun y _ => sum_rpow_le_rpow_sum _ hq (fun x _ => hμ x)

private lemma sum_rpow_pos_of_isProbDist {α : Type*} [Fintype α] {p : α → ℝ} {q : ℝ}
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

/-- **Frobenius Even-Odd Fiber Rényi Upper Bound**:
For any finite types `W₀, W₁` with `Nonempty W₁`, base `1 < Q`, exponent `1 < q`, and probability
distribution `μ` on `W₀ × W₁`, letting `π₀μ a := ∑ b : W₁, μ (a, b)`:
`renyiEntropyQ Q q μ ≤ Real.log (Fintype.card W₁ : ℝ) / Real.log Q + renyiEntropyQ Q q π₀μ`. -/
theorem frobenius_even_odd_fiber_renyi_upper {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    [Nonempty W₁] {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q)
    {μ : W₀ × W₁ → ℝ} (hμ : IsProbDist μ) :
    renyiEntropyQ Q q μ ≤
      Real.log (Fintype.card W₁ : ℝ) / Real.log Q +
        renyiEntropyQ Q q (fun a : W₀ => ∑ b : W₁, μ (a, b)) := by
  let π₀μ : W₀ → ℝ := fun a => ∑ b : W₁, μ (a, b)
  have hπ₀_prob : IsProbDist π₀μ := by
    refine ⟨fun a => Finset.sum_nonneg fun b _ => hμ.1 (a, b), ?_⟩
    rw [← Fintype.sum_prod_type]
    exact hμ.2
  have hN_pos : (0 : ℝ) < (Fintype.card W₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card W₁ : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow (le_of_lt hq)
  have hfiber : ∀ a : W₀,
      (Fintype.card W₁ : ℝ) ^ (1 - q) * (π₀μ a) ^ q ≤ ∑ b : W₁, (μ (a, b)) ^ q := by
    intro a
    have hw_nonneg : ∀ b ∈ (Finset.univ : Finset W₁), (0 : ℝ) ≤ 1 / (Fintype.card W₁ : ℝ) :=
      fun _ _ => div_nonneg zero_le_one (le_of_lt hN_pos)
    have hw_sum : ∑ _b : W₁, ((1 : ℝ) / (Fintype.card W₁ : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN_ne]
    have hj := hconv.map_sum_le (t := (Finset.univ : Finset W₁))
      (w := fun _ : W₁ => (1 : ℝ) / (Fintype.card W₁ : ℝ))
      (p := fun b : W₁ => μ (a, b)) hw_nonneg hw_sum (fun b _ => hμ.1 (a, b))
    have hL : (∑ b : W₁, (1 : ℝ) / (Fintype.card W₁ : ℝ) * μ (a, b)) ^ q =
        (π₀μ a) ^ q / (Fintype.card W₁ : ℝ) ^ q := by
      rw [← Finset.mul_sum, one_div_mul_eq_div,
        Real.div_rpow (hπ₀_prob.1 a) (le_of_lt hN_pos)]
    have hR : ∑ b : W₁, (1 : ℝ) / (Fintype.card W₁ : ℝ) * (μ (a, b)) ^ q =
        (∑ b : W₁, (μ (a, b)) ^ q) / (Fintype.card W₁ : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    simp only [smul_eq_mul] at hj
    rw [hL, hR] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hN_pos)
    have hR' : (Fintype.card W₁ : ℝ) * ((∑ b : W₁, (μ (a, b)) ^ q) / (Fintype.card W₁ : ℝ)) =
        ∑ b : W₁, (μ (a, b)) ^ q := mul_div_cancel₀ _ hN_ne
    have hL' : (Fintype.card W₁ : ℝ) * ((π₀μ a) ^ q / (Fintype.card W₁ : ℝ) ^ q) =
        (Fintype.card W₁ : ℝ) ^ (1 - q) * (π₀μ a) ^ q := by
      rw [Real.rpow_sub hN_pos, Real.rpow_one]
      ring
    linarith
  have hsum_le :
      (Fintype.card W₁ : ℝ) ^ (1 - q) * ∑ a : W₀, (π₀μ a) ^ q ≤ ∑ x : W₀ × W₁, (μ x) ^ q := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hfiber a
  have hpos_π₀ : 0 < ∑ a : W₀, (π₀μ a) ^ q := sum_rpow_pos_of_isProbDist hπ₀_prob
  have hpos_N : 0 < (Fintype.card W₁ : ℝ) ^ (1 - q) := Real.rpow_pos_of_pos hN_pos (1 - q)
  have hlog :
      (1 - q) * Real.log (Fintype.card W₁ : ℝ) + Real.log (∑ a : W₀, (π₀μ a) ^ q) ≤
        Real.log (∑ x : W₀ × W₁, (μ x) ^ q) := by
    have h1 := Real.log_le_log (mul_pos hpos_N hpos_π₀) hsum_le
    rw [Real.log_mul (ne_of_gt hpos_N) (ne_of_gt hpos_π₀), Real.log_rpow hN_pos] at h1
    exact h1
  have h1q_neg : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  have h1q_ne : (1 : ℝ) - q ≠ 0 := by linarith
  have hnat : renyiEntropy q μ ≤ Real.log (Fintype.card W₁ : ℝ) + renyiEntropy q π₀μ := by
    have hm := mul_le_mul_of_nonpos_left hlog h1q_neg
    unfold renyiEntropy
    have hEq :
        1 / (1 - q) * ((1 - q) * Real.log (Fintype.card W₁ : ℝ) +
          Real.log (∑ a : W₀, (π₀μ a) ^ q)) =
          Real.log (Fintype.card W₁ : ℝ) + 1 / (1 - q) * Real.log (∑ a : W₀, (π₀μ a) ^ q) := by
      field_simp [h1q_ne]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlogQ_pos)
  unfold renyiEntropyQ
  rw [add_div] at hdiv
  exact hdiv

/-! ## Part 1B: Concrete Frobenius Even-Odd Splitting on `TruncPolyRing (ZMod p) (2 * M)` -/

/-- Explicit `F`-linear coordinate splitting `Fin (2 * M) → F ≃ (Fin M → F) × (Fin M → F)`
into even-degree (`2j`) and odd-degree (`2j + 1`) coefficients. -/
def finTwoMulEvenOddEquiv (F : Type*) (M : ℕ) :
    (Fin (2 * M) → F) ≃ (Fin M → F) × (Fin M → F) where
  toFun v :=
    (fun j : Fin M => v ⟨2 * j.1, by omega⟩,
     fun j : Fin M => v ⟨2 * j.1 + 1, by omega⟩)
  invFun p i :=
    if h : i.1 % 2 = 0 then
      p.1 ⟨i.1 / 2, by omega⟩
    else
      p.2 ⟨i.1 / 2, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    apply Prod.ext
    · funext j
      have h0 : (2 * j.1) % 2 = 0 := by omega
      dsimp only
      simp only [h0, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by change (2 * j.1) / 2 = j.1; omega))
    · funext j
      have h1 : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
      dsimp only
      simp only [h1, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by change (2 * j.1 + 1) / 2 = j.1; omega))

/-- Concrete Frobenius even-odd splitting directly on `R_{2M} = F[t]/(t^{2M})`:
`TruncPolyRing F (2 * M) ≃ (Fin M → F) × (Fin M → F)`. -/
noncomputable def truncPolyEvenOddEquiv (F : Type*) [CommRing F] (M : ℕ) :
    TruncPolyRing F (2 * M) ≃ (Fin M → F) × (Fin M → F) :=
  (truncPolyRingEquivFun F (2 * M)).toEquiv.trans (finTwoMulEvenOddEquiv F M)

/-- Concrete even-power Frobenius projection `Π₀ : F[t]/(t^{2M}) → (Fin M → F)`
extracting the `W₀^{(2M)}` coefficients `[t^{2j}] x`. -/
noncomputable def truncPolyEvenProj (F : Type*) [CommRing F] (M : ℕ) :
    TruncPolyRing F (2 * M) → (Fin M → F) :=
  fun x => (truncPolyEvenOddEquiv F M x).1

/-- `Π₀` annihilates every odd-degree monomial `t^{2k+1}` in `TruncPolyRing F (2 * M)`. -/
theorem truncPolyEvenProj_odd_tVar_pow_eq_zero (F : Type*) [CommRing F] (M k : ℕ) :
    truncPolyEvenProj F M ((tVar F (2 * M)) ^ (2 * k + 1)) = 0 := by
  funext j
  change truncPolyRingEquivFun F (2 * M) ((tVar F (2 * M)) ^ (2 * k + 1)) ⟨2 * j.1, by omega⟩ = 0
  have htpow : (tVar F (2 * M)) ^ (2 * k + 1) = truncMk F (2 * M) (Polynomial.X ^ (2 * k + 1)) := by
    rw [tVar, map_pow]
  rw [htpow]
  change (Polynomial.X ^ (2 * k + 1) : Polynomial F).coeff (2 * j.1) = 0
  rw [Polynomial.coeff_X_pow]
  have hne : 2 * j.1 ≠ 2 * k + 1 := by omega
  simp [hne]

/-- Concrete pushforward `(Π₀)_* μ` of a distribution `μ` on `TruncPolyRing (ZMod p) (2 * M)`
onto `W₀^{(2M)} ≅ (Fin M → ZMod p)`. -/
noncomputable def truncPolyEvenPushforward (p : ℕ) [Fact p.Prime] (M : ℕ)
    (μ : TruncPolyRing (ZMod p) (2 * M) → ℝ) : (Fin M → ZMod p) → ℝ :=
  let _ : Fintype (TruncPolyRing (ZMod p) (2 * M)) := truncPolyRingFintype (ZMod p) (2 * M)
  let _ : DecidableEq (Fin M → ZMod p) := Classical.decEq _
  fun a => ∑ x ∈ Finset.univ.filter (fun x => truncPolyEvenProj (ZMod p) M x = a), μ x

/-- **Concrete Finite-Ring Frobenius Even-Odd Fiber Rényi Upper Bound on `F_p[t]/(t^{2M})`**:
For every prime `p`, integer `M : ℕ`, exponent `1 < q`, and probability distribution `μ` on
`R_{2M} = TruncPolyRing (ZMod p) (2 * M)`:
`H_q(μ) ≤ M + H_q((Π₀)_* μ)` (base-`p` Rényi entropy). -/
theorem truncPolyRing_frobenius_even_fiber_renyi_upper
    (p : ℕ) [Fact p.Prime] (M : ℕ) {q : ℝ} (hq : 1 < q)
    (μ : TruncPolyRing (ZMod p) (2 * M) → ℝ)
    (hμ : @IsProbDist (TruncPolyRing (ZMod p) (2 * M))
      (truncPolyRingFintype (ZMod p) (2 * M)) μ) :
    @renyiEntropyQ (TruncPolyRing (ZMod p) (2 * M))
      (truncPolyRingFintype (ZMod p) (2 * M)) (p : ℝ) q μ ≤
      (M : ℝ) + renyiEntropyQ (p : ℝ) q (truncPolyEvenPushforward p M μ) := by
  let _ : Fintype (TruncPolyRing (ZMod p) (2 * M)) := truncPolyRingFintype (ZMod p) (2 * M)
  let _ : DecidableEq (Fin M → ZMod p) := Classical.decEq _
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  let e : TruncPolyRing (ZMod p) (2 * M) ≃ (Fin M → ZMod p) × (Fin M → ZMod p) :=
    truncPolyEvenOddEquiv (ZMod p) M
  let μ' : (Fin M → ZMod p) × (Fin M → ZMod p) → ℝ := fun z => μ (e.symm z)
  have hμ'_prob : IsProbDist μ' := by
    refine ⟨fun z => hμ.1 (e.symm z), ?_⟩
    calc
      ∑ z : (Fin M → ZMod p) × (Fin M → ZMod p), μ (e.symm z)
          = ∑ x : TruncPolyRing (ZMod p) (2 * M), μ x :=
            Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = 1 := hμ.2
  have hrenyi_eq :
      @renyiEntropyQ (TruncPolyRing (ZMod p) (2 * M))
        (truncPolyRingFintype (ZMod p) (2 * M)) (p : ℝ) q μ =
        renyiEntropyQ (p : ℝ) q μ' := by
    unfold renyiEntropyQ renyiEntropy
    have hsum_eq :
        ∑ z : (Fin M → ZMod p) × (Fin M → ZMod p), (μ' z) ^ q =
          ∑ x : TruncPolyRing (ZMod p) (2 * M), (μ x) ^ q :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hsum_eq]
  have hmarg_eq :
      (fun a : Fin M → ZMod p => ∑ b : Fin M → ZMod p, μ' (a, b)) =
        truncPolyEvenPushforward p M μ := by
    funext a
    unfold truncPolyEvenPushforward truncPolyEvenProj
    let g : (Fin M → ZMod p) → TruncPolyRing (ZMod p) (2 * M) := fun b => e.symm (a, b)
    have hbij :
        ∑ b : Fin M → ZMod p, μ (e.symm (a, b)) =
          ∑ x ∈ Finset.univ.filter (fun x => (e x).1 = a), μ x := by
      refine Finset.sum_nbij g ?_ ?_ ?_ ?_
      · intro b _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, e.apply_symm_apply]
      · intro b₁ _ b₂ _ hEq
        have h' := congrArg (fun x => (e x).2) hEq
        simpa [g, e.apply_symm_apply] using h'
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(e x).2, Finset.mem_univ _, ?_⟩
        dsimp [g]
        rw [← hx, Prod.mk.eta, e.symm_apply_apply]
      · intro b _
        rfl
    exact hbij
  have hbound := frobenius_even_odd_fiber_renyi_upper (W₀ := Fin M → ZMod p)
    (W₁ := Fin M → ZMod p) hp_gt1 hq hμ'_prob
  have hcardW1 : Fintype.card (Fin M → ZMod p) = p ^ M := by
    simp [ZMod.card]
  have hlog_card :
      Real.log (Fintype.card (Fin M → ZMod p) : ℝ) / Real.log (p : ℝ) = (M : ℝ) := by
    rw [hcardW1, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt hlogp_pos)]
  rw [hrenyi_eq]
  rw [hmarg_eq, hlog_card] at hbound
  exact hbound

/-! ## Part 2: Rank-1 Char-$p$ AM-GM Window and Artin-Schreier Norm Form over $\mathbb{F}_2[X]$ -/

/-- **Rank-1 Characteristic-$p$ AM-GM Window Nonemptiness**:
For any `1 < p` and `1 < q`, letting `x := p ^ (-(q - 1) / (2 * q))`, we have
`0 < x < 1`, `2 * x - 1 < x ^ 2`, and there exists `p₀ ∈ (0, 1)` satisfying both
`p₀ < p ^ (-(q - 1) / q)` and `x < (1 + p₀) / 2`. -/
theorem rank1_charp_am_gm_window_nonempty {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    let x : ℝ := p ^ (-(q - 1) / (2 * q))
    0 < x ∧ x < 1 ∧ 2 * x - 1 < x ^ 2 ∧
      ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ p₀ < p ^ (-(q - 1) / q) ∧ x < (1 + p₀) / 2 := by
  intro x
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hexp_neg : -(q - 1) / (2 * q) < 0 := by
    apply div_neg_of_neg_of_pos <;> linarith
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hp_pos _
  have hx_lt_one : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp hexp_neg
  have hx_sq : x ^ 2 = p ^ (-(q - 1) / q) := by
    change (p ^ (-(q - 1) / (2 * q))) ^ 2 = p ^ (-(q - 1) / q)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    congr 1
    push_cast
    field_simp [ne_of_gt hq_pos]
  have hamgm : 2 * x - 1 < x ^ 2 := by
    have hsq_pos : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx_sq_lt_one : x ^ 2 < 1 := by nlinarith
  let p₀ : ℝ := (max 0 (2 * x - 1) + x ^ 2) / 2
  have hmax_nonneg : 0 ≤ max 0 (2 * x - 1) := le_max_left _ _
  have hmax_lt : max 0 (2 * x - 1) < x ^ 2 := max_lt hx_sq_pos hamgm
  refine ⟨hx_pos, hx_lt_one, hamgm, p₀, ?_, ?_, ?_, ?_⟩
  · dsimp only [p₀]; linarith
  · dsimp only [p₀]; linarith
  · rw [← hx_sq]; dsimp only [p₀]; linarith
  · have hle : 2 * x - 1 ≤ max 0 (2 * x - 1) := le_max_right _ _
    dsimp only [p₀]; linarith

private lemma poly_add_ne_zero_of_natDegree_lt {R : Type*} [Ring R] {f g : Polynomial R}
    (h : g.natDegree < f.natDegree) : f + g ≠ 0 := by
  intro hzero
  have hfg : f = -g := eq_neg_of_add_eq_zero_left hzero
  rw [hfg, Polynomial.natDegree_neg] at h
  exact lt_irrefl _ h

/-- **Artin-Schreier Norm Form Nonvanishing over `ZMod 2`**:
For any `P₀, Q₀ : Polynomial (ZMod 2)` not both zero,
`P₀ ^ 2 + P₀ * Q₀ + Polynomial.X * Q₀ ^ 2 ≠ 0`. -/
theorem artin_schreier_norm_poly_nonzero (P₀ Q₀ : Polynomial (ZMod 2))
    (h : P₀ ≠ 0 ∨ Q₀ ≠ 0) :
    P₀ ^ 2 + P₀ * Q₀ + Polynomial.X * Q₀ ^ 2 ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hP : P₀ = 0
  · subst hP
    have hQ : Q₀ ≠ 0 := h.resolve_left (by simp)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      zero_add]
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hQ)
  · by_cases hQ : Q₀ = 0
    · subst hQ
      simp only [ne_eq, mul_zero, add_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact pow_ne_zero 2 hP
    · have hdP2 : (P₀ ^ 2).natDegree = 2 * P₀.natDegree := by
        rw [sq, Polynomial.natDegree_mul hP hP, two_mul]
      have hdPQ : (P₀ * Q₀).natDegree = P₀.natDegree + Q₀.natDegree :=
        Polynomial.natDegree_mul hP hQ
      have hdXQ2 : (Polynomial.X * Q₀ ^ 2).natDegree = 2 * Q₀.natDegree + 1 := by
        rw [Polynomial.natDegree_X_mul (pow_ne_zero 2 hQ), sq, Polynomial.natDegree_mul hQ hQ,
          two_mul]
      by_cases hcmp : P₀.natDegree ≤ Q₀.natDegree
      · have hlt : (P₀ ^ 2 + P₀ * Q₀).natDegree < (Polynomial.X * Q₀ ^ 2).natDegree := by
          have h1 := Polynomial.natDegree_add_le (P₀ ^ 2) (P₀ * Q₀)
          omega
        rw [add_comm]
        exact poly_add_ne_zero_of_natDegree_lt hlt
      · have hlt : (P₀ * Q₀ + Polynomial.X * Q₀ ^ 2).natDegree < (P₀ ^ 2).natDegree := by
          have h1 := Polynomial.natDegree_add_le (P₀ * Q₀) (Polynomial.X * Q₀ ^ 2)
          omega
        rw [add_assoc]
        exact poly_add_ne_zero_of_natDegree_lt hlt

/-- **Artin-Schreier Norm Form Degree Bound over `ZMod 2`**:
If `P₀.natDegree ≤ d₁` and `Q₀.natDegree ≤ d₂`, then
`(P₀ ^ 2 + P₀ * Q₀ + Polynomial.X * Q₀ ^ 2).natDegree ≤ max (2 * d₁) (2 * d₂ + 1)`. -/
theorem artin_schreier_norm_natDegree_le (P₀ Q₀ : Polynomial (ZMod 2)) {d₁ d₂ : ℕ}
    (h₁ : P₀.natDegree ≤ d₁) (h₂ : Q₀.natDegree ≤ d₂) :
    (P₀ ^ 2 + P₀ * Q₀ + Polynomial.X * Q₀ ^ 2).natDegree ≤ max (2 * d₁) (2 * d₂ + 1) := by
  have hdP2 : (P₀ ^ 2).natDegree ≤ 2 * d₁ := by
    rw [sq]
    have h := Polynomial.natDegree_mul_le (p := P₀) (q := P₀)
    omega
  have hdPQ : (P₀ * Q₀).natDegree ≤ d₁ + d₂ := by
    have h := Polynomial.natDegree_mul_le (p := P₀) (q := Q₀)
    omega
  have hdXQ2 : (Polynomial.X * Q₀ ^ 2).natDegree ≤ 2 * d₂ + 1 := by
    have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial (ZMod 2))) (q := Q₀ ^ 2)
    have h2 : (Polynomial.X : Polynomial (ZMod 2)).natDegree ≤ 1 := Polynomial.natDegree_X_le
    have h3 : (Q₀ ^ 2).natDegree ≤ 2 * d₂ := by
      rw [sq]
      have h := Polynomial.natDegree_mul_le (p := Q₀) (q := Q₀)
      omega
    omega
  have hadd1 := Polynomial.natDegree_add_le (P₀ ^ 2 + P₀ * Q₀) (Polynomial.X * Q₀ ^ 2)
  have hadd2 := Polynomial.natDegree_add_le (P₀ ^ 2) (P₀ * Q₀)
  omega

/-! ## Part 3: Verified Artin-Schreier 3-Map Gap and Uniform-Weight $k$-Fold Frobenius Ceiling -/

/-- Auxiliary real-inequality certificate for the 3-map Artin-Schreier IFS
(`p₀ = 33/50, w = 17/100`). -/
private theorem artin_schreier_three_map_gap_cert :
    ((33 / 50 : ℝ) ^ 2 + 2 * (17 / 100 : ℝ) ^ 2 < 1 / 2) ∧
      (1 / 2 < (((33 / 50 + 17 / 100 : ℝ) ^ 2 + (17 / 100 : ℝ) ^ 2) ^ 2)) := by
  constructor <;> norm_num

/-- **Logarithmic Gap Certificate for the 3-Map Artin-Schreier IFS**
(`p₀ = 33/50, w = 17/100`):
`1/2 - log₂((33/50 + 17/100)^2 + (17/100)^2) < 1 < -log₂((33/50)^2 + 2*(17/100)^2)`. -/
theorem artin_schreier_three_map_log_gap :
    1 / 2 - Real.log ((33 / 50 + 17 / 100 : ℝ) ^ 2 + (17 / 100 : ℝ) ^ 2) / Real.log 2 < 1 ∧
      1 < -Real.log ((33 / 50 : ℝ) ^ 2 + 2 * (17 / 100 : ℝ) ^ 2) / Real.log 2 := by
  have hcert := artin_schreier_three_map_gap_cert
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  constructor
  · have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt : Real.log (1 / 2 : ℝ) <
        Real.log (((33 / 50 + 17 / 100 : ℝ) ^ 2 + (17 / 100 : ℝ) ^ 2) ^ 2) :=
      Real.log_lt_log hpos_half hcert.2
    rw [hlog_half, Real.log_pow] at hlt
    push_cast at hlt
    have hdiv :
        -Real.log ((33 / 50 + 17 / 100 : ℝ) ^ 2 + (17 / 100 : ℝ) ^ 2) / Real.log 2 < 1 / 2 := by
      rw [div_lt_iff₀ hlog2_pos]
      linarith
    rw [neg_div] at hdiv
    linarith
  · have hpos_b : (0 : ℝ) < (33 / 50 : ℝ) ^ 2 + 2 * (17 / 100 : ℝ) ^ 2 := by norm_num
    have hlt : Real.log ((33 / 50 : ℝ) ^ 2 + 2 * (17 / 100 : ℝ) ^ 2) < Real.log (1 / 2 : ℝ) :=
      Real.log_lt_log hpos_b hcert.1
    rw [hlog_half] at hlt
    rw [lt_div_iff₀ hlog2_pos]
    linarith

/-- **Uniform-Weight $k$-Fold Frobenius Ceiling**:
For `1 < p`, `1 < q`, and `2 ≤ k`, whenever `((1 - 1/k)^k)^q > p^(-(q - 1))`, we have
`(k - 1)/k + (q / (q - 1)) * (log (k / (k - 1)) / log p) < 1`. -/
theorem uniform_weight_k_fold_frobenius_ceiling {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {k : ℕ} (hk : 2 ≤ k)
    (h : ((1 - 1 / (k : ℝ)) ^ (k : ℝ)) ^ q > p ^ (-(q - 1))) :
    ((k : ℝ) - 1) / (k : ℝ) +
      (q / (q - 1)) * (Real.log ((k : ℝ) / ((k : ℝ) - 1)) / Real.log p) < 1 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp
  have hqm1_pos : 0 < q - 1 := by linarith
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hbase_eq : 1 - 1 / (k : ℝ) = ((k : ℝ) / ((k : ℝ) - 1))⁻¹ := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hkm1_pos]
  have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [hbase_eq]
    exact inv_pos.mpr (div_pos hk_pos hkm1_pos)
  have hpow_pos : 0 < (1 - 1 / (k : ℝ)) ^ (k : ℝ) := Real.rpow_pos_of_pos hbase_pos _
  have hrhs_pos : 0 < p ^ (-(q - 1)) := Real.rpow_pos_of_pos hp_pos _
  have hlog_lt : Real.log (p ^ (-(q - 1))) < Real.log (((1 - 1 / (k : ℝ)) ^ (k : ℝ)) ^ q) :=
    Real.log_lt_log hrhs_pos h
  rw [Real.log_rpow hp_pos, Real.log_rpow hpow_pos, Real.log_rpow hbase_pos, hbase_eq,
    Real.log_inv] at hlog_lt
  have hmul_lt : q * Real.log ((k : ℝ) / ((k : ℝ) - 1)) * (k : ℝ) < (q - 1) * Real.log p := by
    linarith
  have hdenom_pos : 0 < (k : ℝ) * ((q - 1) * Real.log p) :=
    mul_pos hk_pos (mul_pos hqm1_pos hlogp_pos)
  have hterm_lt :
      (q / (q - 1)) * (Real.log ((k : ℝ) / ((k : ℝ) - 1)) / Real.log p) < 1 / (k : ℝ) := by
    have h1 :
        (q / (q - 1)) * (Real.log ((k : ℝ) / ((k : ℝ) - 1)) / Real.log p) *
            ((k : ℝ) * ((q - 1) * Real.log p)) <
          (1 / (k : ℝ)) * ((k : ℝ) * ((q - 1) * Real.log p)) := by
      have hL :
          (q / (q - 1)) * (Real.log ((k : ℝ) / ((k : ℝ) - 1)) / Real.log p) *
              ((k : ℝ) * ((q - 1) * Real.log p)) =
            q * Real.log ((k : ℝ) / ((k : ℝ) - 1)) * (k : ℝ) := by
        field_simp [ne_of_gt hqm1_pos, ne_of_gt hlogp_pos]
      have hR :
          (1 / (k : ℝ)) * ((k : ℝ) * ((q - 1) * Real.log p)) = (q - 1) * Real.log p := by
        field_simp [ne_of_gt hk_pos]
      rw [hL, hR]
      exact hmul_lt
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hdenom_pos)
  have hsum_one : ((k : ℝ) - 1) / (k : ℝ) + 1 / (k : ℝ) = 1 := by
    field_simp [ne_of_gt hk_pos]
    ring
  linarith

/-- Auxiliary concrete instantiation at `p = 11, q = 2, k = 4`. -/
private theorem uniform_weight_p11_q2_k4_lt_one :
    (3 / 4 : ℝ) + 2 * (Real.log (4 / 3 : ℝ) / Real.log (11 : ℝ)) < 1 := by
  have h := uniform_weight_k_fold_frobenius_ceiling (p := (11 : ℝ)) (q := (2 : ℝ)) (k := 4)
    (by norm_num) (by norm_num) (by decide) (by
      change (11 : ℝ) ^ (-((2 : ℝ) - 1)) < ((1 - 1 / ((4 : ℕ) : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ (2 : ℝ)
      have hL : (11 : ℝ) ^ (-((2 : ℝ) - 1)) = 1 / 11 := by
        have h1 : -((2 : ℝ) - 1) = (-1 : ℝ) := by norm_num
        rw [h1, Real.rpow_neg_one, one_div]
      have hR : ((1 - 1 / ((4 : ℕ) : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ (2 : ℝ) = (3 / 4 : ℝ) ^ 8 := by
        have hbase : (1 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 3 / 4 := by norm_num
        rw [hbase, Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hL, hR]
      norm_num)
  norm_num at h
  exact h

/-- Auxiliary concrete instantiation at `p = 16, q = 2, k = 4`. -/
private theorem uniform_weight_Q16_q2_k4_lt_one :
    (3 / 4 : ℝ) + 2 * (Real.log (4 / 3 : ℝ) / Real.log (16 : ℝ)) < 1 := by
  have h := uniform_weight_k_fold_frobenius_ceiling (p := (16 : ℝ)) (q := (2 : ℝ)) (k := 4)
    (by norm_num) (by norm_num) (by decide) (by
      change (16 : ℝ) ^ (-((2 : ℝ) - 1)) < ((1 - 1 / ((4 : ℕ) : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ (2 : ℝ)
      have hL : (16 : ℝ) ^ (-((2 : ℝ) - 1)) = 1 / 16 := by
        have h1 : -((2 : ℝ) - 1) = (-1 : ℝ) := by norm_num
        rw [h1, Real.rpow_neg_one, one_div]
      have hR : ((1 - 1 / ((4 : ℕ) : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ (2 : ℝ) = (3 / 4 : ℝ) ^ 8 := by
        have hbase : (1 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 3 / 4 := by norm_num
        rw [hbase, Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hL, hR]
      norm_num)
  norm_num at h
  exact h

end LocalFieldLqSlicing
