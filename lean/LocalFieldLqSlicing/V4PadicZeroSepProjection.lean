module

public import LocalFieldLqSlicing.V2QuotientJensenAndCharpNonClosure

/-!
# V4 Zero-Separation Diophantine Non-Homogeneous $\mathbb{Z}_p$ $L^q$-Projections

This module formalizes three core unconditional engines supporting Theorem F
(0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings):

1. `discrete_separated_ultrametric_lq_projection_bound`:
   Discrete separated-set ultrametric $L^q$-projection bound directly on
   `ZMod (p ^ M) × ZMod (p ^ M)` for all `1 < q` (covering both `1 < q < 2` with
   exponent `r_q = q - 1` and `2 ≤ q` with exponent `r_q = 1`).
2. `ultrametric_convex_submult_step`:
   Exact constant-1 ultrametric convex-combination $L^q$-submultiplicativity step
   (`M_{n+m} ≤ M_n * M_m`) for all `1 ≤ q`.
3. `two_sided_type_domination_cancel`:
   Exact finite-scale weighted-fiber extraction with algebraic cancellation of
   `(q / (q - 1)) * c_pen * m₀`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace LocalFieldLqSlicing

/-! ## Part 1: Discrete Separated-Set Ultrametric $L^q$-Projection Bound on `ZMod (p ^ M)²` -/

/-- Canonical reduction ring homomorphism `ZMod (p ^ M) →+* ZMod (p ^ k)` for `k ≤ M`. -/
def zmodCast (p k M : ℕ) (hkM : k ≤ M) : ZMod (p ^ M) →+* ZMod (p ^ k) :=
  ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k))

/-- Discrete projected probability law of `η` under `(x, y) ↦ x + u * y` on `ZMod (p ^ M)`. -/
def zmodProjLaw (p M : ℕ) [NeZero (p ^ M)] (u : ZMod (p ^ M))
    (η : ZMod (p ^ M) × ZMod (p ^ M) → ℝ) : ZMod (p ^ M) → ℝ :=
  fun z => ∑ xy : ZMod (p ^ M) × ZMod (p ^ M), if xy.1 + u * xy.2 = z then η xy else 0

/-- Coarse `p ^ m`-box pair marginal of `η` on `ZMod (p ^ m) × ZMod (p ^ m)`. -/
def zmodCoarsePairLaw (p m M : ℕ) [NeZero (p ^ M)] (hmM : m < M)
    (η : ZMod (p ^ M) × ZMod (p ^ M) → ℝ) : ZMod (p ^ m) × ZMod (p ^ m) → ℝ :=
  fun ab =>
    ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
      if (ZMod.castHom (pow_dvd_pow p (le_of_lt hmM)) (ZMod (p ^ m)) xy.1 = ab.1 ∧
          ZMod.castHom (pow_dvd_pow p (le_of_lt hmM)) (ZMod (p ^ m)) xy.2 = ab.2)
      then η xy else 0

private lemma zmodCast_eq_natCast_val {p k M : ℕ} [Fact p.Prime] (hkM : k ≤ M)
    (x : ZMod (p ^ M)) :
    zmodCast p k M hkM x = (x.val : ZMod (p ^ k)) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast (zmodCast p k M hkM) x.val

private lemma zmodCast_eq_zero_iff_dvd {p k M : ℕ} [Fact p.Prime] (hkM : k ≤ M)
    (x : ZMod (p ^ M)) :
    zmodCast p k M hkM x = 0 ↔ p ^ k ∣ x.val := by
  rw [zmodCast_eq_natCast_val hkM x, ZMod.natCast_eq_zero_iff]

/-- **Ultrametric Separated-Slope Collision Uniqueness**:
If `(x, y)` and `(x', y')` lie in distinct `p ^ m`-boxes and both `u₁, u₂` map them to the
same projection value `x + u * y = x' + u * y'` in `ZMod (p ^ M)`, then
`u₁ ≡ u₂ (mod p ^ (M - m + 1))`. -/
private lemma zmod_collision_eq_cast {p m M : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hmM : m < M)
    {xy xy' : ZMod (p ^ M) × ZMod (p ^ M)}
    (hdiff : zmodCast p m M (le_of_lt hmM) xy.1 ≠ zmodCast p m M (le_of_lt hmM) xy'.1 ∨
             zmodCast p m M (le_of_lt hmM) xy.2 ≠ zmodCast p m M (le_of_lt hmM) xy'.2)
    {u₁ u₂ : ZMod (p ^ M)}
    (h1 : xy'.1 + u₁ * xy'.2 = xy.1 + u₁ * xy.2)
    (h2 : xy'.1 + u₂ * xy'.2 = xy.1 + u₂ * xy.2) :
    zmodCast p (M - m + 1) M (by omega) u₁ = zmodCast p (M - m + 1) M (by omega) u₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  set dx : ZMod (p ^ M) := xy.1 - xy'.1
  set dy : ZMod (p ^ M) := xy.2 - xy'.2
  have h1' : dx + u₁ * dy = 0 := by
    dsimp [dx, dy]
    linear_combination -h1
  have h2' : dx + u₂ * dy = 0 := by
    dsimp [dx, dy]
    linear_combination -h2
  have hdy_ne : zmodCast p m M (le_of_lt hmM) dy ≠ 0 := by
    intro hdy0
    have hdx0 : zmodCast p m M (le_of_lt hmM) dx = 0 := by
      have hmap := congrArg (zmodCast p m M (le_of_lt hmM)) h1'
      simp only [map_add, map_mul, map_zero, hdy0, mul_zero, add_zero] at hmap
      exact hmap
    rcases hdiff with hx | hy
    · apply hx
      have hsub : zmodCast p m M (le_of_lt hmM) xy.1 - zmodCast p m M (le_of_lt hmM) xy'.1 = 0 := by
        simpa [dx, map_sub] using hdx0
      exact sub_eq_zero.mp hsub
    · apply hy
      have hsub : zmodCast p m M (le_of_lt hmM) xy.2 - zmodCast p m M (le_of_lt hmM) xy'.2 = 0 := by
        simpa [dy, map_sub] using hdy0
      exact sub_eq_zero.mp hsub
  have hndvd : ¬ p ^ m ∣ dy.val := by
    rwa [← zmodCast_eq_zero_iff_dvd (le_of_lt hmM)]
  have hprod0 : (u₁ - u₂) * dy = 0 := by
    linear_combination h1' - h2'
  have hdvd_prod : p ^ M ∣ (u₁ - u₂).val * dy.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hprod0
  have hd_dvd_pow : Nat.gcd dy.val (p ^ M) ∣ p ^ M := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime_pow hp).mp hd_dvd_pow with ⟨k, hkM, hgcd⟩
  have hk_lt_m : k < m := by
    by_contra hge
    have hmk : m ≤ k := Nat.le_of_not_lt hge
    have hpm : p ^ m ∣ dy.val :=
      dvd_trans (pow_dvd_pow p hmk) (hgcd ▸ Nat.gcd_dvd_left dy.val (p ^ M))
    exact hndvd hpm
  rcases (hgcd ▸ Nat.gcd_dvd_left dy.val (p ^ M)) with ⟨w, hw⟩
  have hpow_split : p ^ M = p ^ k * p ^ (M - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkM]
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hcop : Nat.Coprime (p ^ (M - k)) w := by
    have h1g : p ^ k * Nat.gcd w (p ^ (M - k)) = p ^ k * 1 := by
      calc
        p ^ k * Nat.gcd w (p ^ (M - k))
            = Nat.gcd (p ^ k * w) (p ^ k * p ^ (M - k)) := (Nat.gcd_mul_left (p ^ k) w (p ^ (M - k))).symm
        _ = Nat.gcd dy.val (p ^ M) := by rw [← hw, ← hpow_split]
        _ = p ^ k := hgcd
        _ = p ^ k * 1 := (mul_one _).symm
    have hg1 : Nat.gcd w (p ^ (M - k)) = 1 := Nat.eq_of_mul_eq_mul_left hpk_pos h1g
    exact (Nat.coprime_iff_gcd_eq_one.mpr hg1).symm
  have hdvd_Mk : p ^ (M - k) ∣ (u₁ - u₂).val := by
    have hmul_dvd : p ^ k * p ^ (M - k) ∣ p ^ k * ((u₁ - u₂).val * w) := by
      have : (u₁ - u₂).val * dy.val = p ^ k * ((u₁ - u₂).val * w) := by
        rw [hw]; ring
      rwa [← hpow_split, ← this]
    have hbw : p ^ (M - k) ∣ (u₁ - u₂).val * w := (Nat.mul_dvd_mul_iff_left hpk_pos).mp hmul_dvd
    exact hcop.dvd_of_dvd_mul_right hbw
  have hdvd_sep : p ^ (M - m + 1) ∣ (u₁ - u₂).val :=
    dvd_trans (pow_dvd_pow p (by omega : M - m + 1 ≤ M - k)) hdvd_Mk
  have hsub0 : zmodCast p (M - m + 1) M (by omega) (u₁ - u₂) = 0 :=
    (zmodCast_eq_zero_iff_dvd (by omega : M - m + 1 ≤ M) (u₁ - u₂)).mpr hdvd_sep
  rw [map_sub] at hsub0
  exact sub_eq_zero.mp hsub0

private lemma rpow_add_le_two_mul_add_rpow {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a + b) ^ s ≤ (2 : ℝ) ^ max 0 (s - 1) * (a ^ s + b ^ s) := by
  by_cases hs1 : s ≤ 1
  · have hmax : max (0 : ℝ) (s - 1) = 0 := max_eq_left (by linarith)
    rw [hmax, Real.rpow_zero, one_mul]
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0, Real.zero_rpow (ne_of_gt hs)]
    · have hle_self : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ s := by
        intro x hx0 hx1
        rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · simp [Real.zero_rpow (ne_of_gt hs)]
        · conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hs1
      have hax : a / (a + b) ≤ (a / (a + b)) ^ s :=
        hle_self _ (div_nonneg ha (le_of_lt hab_pos)) ((div_le_one hab_pos).mpr (by linarith))
      have hbx : b / (a + b) ≤ (b / (a + b)) ^ s :=
        hle_self _ (div_nonneg hb (le_of_lt hab_pos)) ((div_le_one hab_pos).mpr (by linarith))
      have hsum1 : (1 : ℝ) ≤ (a ^ s + b ^ s) / (a + b) ^ s := by
        calc
          (1 : ℝ) = a / (a + b) + b / (a + b) := by
            rw [← add_div, div_self (ne_of_gt hab_pos)]
          _ ≤ (a / (a + b)) ^ s + (b / (a + b)) ^ s := add_le_add hax hbx
          _ = a ^ s / (a + b) ^ s + b ^ s / (a + b) ^ s := by
            rw [Real.div_rpow ha (le_of_lt hab_pos), Real.div_rpow hb (le_of_lt hab_pos)]
          _ = (a ^ s + b ^ s) / (a + b) ^ s := (add_div _ _ _).symm
      have hpow_pos : 0 < (a + b) ^ s := Real.rpow_pos_of_pos hab_pos s
      have hmul := (le_div_iff₀ hpow_pos).mp hsum1
      linarith
  · push Not at hs1
    have hmax : max (0 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith)
    rw [hmax]
    have hconv := (convexOn_rpow (le_of_lt hs1)).2 (show a ∈ Set.Ici (0 : ℝ) from ha)
      (show b ∈ Set.Ici (0 : ℝ) from hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
    rw [hhalf, Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at hconv
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hmul : (a + b) ^ s ≤ (2 : ℝ) ^ s * ((1 / 2 : ℝ) * a ^ s + (1 / 2 : ℝ) * b ^ s) := by
      have := mul_le_mul_of_nonneg_left hconv (le_of_lt h2s_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt h2s_pos)] at this
    have h2sub : (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s * (1 / 2 : ℝ) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv, one_div]
    calc
      (a + b) ^ s ≤ (2 : ℝ) ^ s * ((1 / 2 : ℝ) * a ^ s + (1 / 2 : ℝ) * b ^ s) := hmul
      _ = ((2 : ℝ) ^ s * (1 / 2 : ℝ)) * (a ^ s + b ^ s) := by ring
      _ = (2 : ℝ) ^ (s - 1) * (a ^ s + b ^ s) := by rw [← h2sub]

private lemma avg_rpow_le_neg_min {ι : Type*} (U : Finset ι) {N : ℕ} (hN : 1 ≤ N)
    (hU_card : U.card ≤ N) {s : ℝ} (hs : 0 < s) {f : ι → ℝ}
    (hf_nonneg : ∀ u ∈ U, 0 ≤ f u) (hf_sum : ∑ u ∈ U, f u ≤ 1) :
    (1 / (N : ℝ)) * ∑ u ∈ U, (f u) ^ s ≤ (N : ℝ) ^ (-min (1 : ℝ) s) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hs1 : 1 ≤ s
  · have hmin : min (1 : ℝ) s = 1 := min_eq_left hs1
    rw [hmin, Real.rpow_neg_one, ← one_div]
    have hterm : ∀ u ∈ U, (f u) ^ s ≤ f u := by
      intro u hu
      have hfu0 : 0 ≤ f u := hf_nonneg u hu
      have hfu1 : f u ≤ 1 := le_trans (Finset.single_le_sum hf_nonneg hu) hf_sum
      rcases eq_or_lt_of_le hfu0 with h0 | hpos
      · simp [← h0, Real.zero_rpow (ne_of_gt hs)]
      · conv_rhs => rw [← Real.rpow_one (f u)]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hfu1 hs1
    calc
      (1 / (N : ℝ)) * ∑ u ∈ U, (f u) ^ s
          ≤ (1 / (N : ℝ)) * ∑ u ∈ U, f u :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ (1 / (N : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hf_sum (by positivity)
      _ = 1 / (N : ℝ) := mul_one _
  · push Not at hs1
    have hmin : min (1 : ℝ) s = s := min_eq_right (le_of_lt hs1)
    rw [hmin]
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp only [Finset.sum_empty, mul_zero]
      exact Real.rpow_nonneg (le_of_lt hN_pos) (-s)
    · set Mcard : ℝ := (U.card : ℝ)
      have hM_pos : 0 < Mcard := Nat.cast_pos.mpr hUne.card_pos
      have hM_le_N : Mcard ≤ (N : ℝ) := Nat.cast_le.mpr hU_card
      have hp_ge : 1 ≤ 1 / s := (one_le_div hs).mpr (le_of_lt hs1)
      have hconv := convexOn_rpow hp_ge
      have hw_nonneg : ∀ u ∈ U, (0 : ℝ) ≤ (1 / Mcard) := fun _ _ => by positivity
      have hw_sum : ∑ _u ∈ U, (1 / Mcard) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hM_pos)]
      have hj := hconv.map_sum_le (t := U) (w := fun _ => 1 / Mcard) (p := fun u => (f u) ^ s)
        hw_nonneg hw_sum (fun u hu => Real.rpow_nonneg (hf_nonneg u hu) s)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hpow_inv : ∀ u ∈ U, ((f u) ^ s) ^ (1 / s) = f u := fun u hu => by
        rw [← Real.rpow_mul (hf_nonneg u hu), mul_one_div_cancel (ne_of_gt hs), Real.rpow_one]
      have hsum_eq : ∑ u ∈ U, ((f u) ^ s) ^ (1 / s) = ∑ u ∈ U, f u :=
        Finset.sum_congr rfl hpow_inv
      have havg_pow : ((1 / Mcard) * ∑ u ∈ U, (f u) ^ s) ^ (1 / s) ≤ 1 / Mcard := by
        calc
          ((1 / Mcard) * ∑ u ∈ U, (f u) ^ s) ^ (1 / s)
              ≤ (1 / Mcard) * ∑ u ∈ U, ((f u) ^ s) ^ (1 / s) := hj
          _ = (1 / Mcard) * ∑ u ∈ U, f u := by rw [hsum_eq]
          _ ≤ (1 / Mcard) * 1 := mul_le_mul_of_nonneg_left hf_sum (by positivity)
          _ = 1 / Mcard := mul_one _
      have havg_nonneg : 0 ≤ (1 / Mcard) * ∑ u ∈ U, (f u) ^ s :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => Real.rpow_nonneg (hf_nonneg u hu) s)
      have havg_le : (1 / Mcard) * ∑ u ∈ U, (f u) ^ s ≤ Mcard ^ (-s) := by
        have hstep := Real.rpow_le_rpow (Real.rpow_nonneg havg_nonneg (1 / s)) havg_pow (le_of_lt hs)
        rw [← Real.rpow_mul havg_nonneg, one_div_mul_cancel (ne_of_gt hs), Real.rpow_one] at hstep
        have hrhs : (1 / Mcard) ^ s = Mcard ^ (-s) := by
          rw [one_div, Real.inv_rpow (le_of_lt hM_pos), Real.rpow_neg (le_of_lt hM_pos)]
        rwa [hrhs] at hstep
      have hscale : (1 / (N : ℝ)) * ∑ u ∈ U, (f u) ^ s =
          (Mcard / (N : ℝ)) * ((1 / Mcard) * ∑ u ∈ U, (f u) ^ s) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hN_pos]
      rw [hscale]
      calc
        (Mcard / (N : ℝ)) * ((1 / Mcard) * ∑ u ∈ U, (f u) ^ s)
            ≤ (Mcard / (N : ℝ)) * Mcard ^ (-s) :=
              mul_le_mul_of_nonneg_left havg_le (by positivity)
        _ = Mcard ^ (1 - s) / (N : ℝ) := by
              rw [Real.rpow_sub hM_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hM_pos)]
              ring
        _ ≤ (N : ℝ) ^ (1 - s) / (N : ℝ) := by
              exact div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (le_of_lt hM_pos) hM_le_N (by linarith)) (le_of_lt hN_pos)
        _ = (N : ℝ) ^ (-s) := by
              rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hN_pos)]
              field_simp [ne_of_gt hN_pos]

/-- **Part 1 — Discrete Separated-Set Ultrametric $L^q$-Projection Bound**:
For any prime `p`, scales `1 ≤ m < M`, order `1 < q`, `1 ≤ N`, probability law `η` on
`ZMod (p ^ M) × ZMod (p ^ M)`, and `p ^ (M - m + 1)`-separated slope set `U` of size `≤ N`,
with `r_q := min 1 (q - 1)`:
`(1 / N) * ∑ u ∈ U, ∑ z, (zmodProjLaw p M u η z) ^ q ≤ 2 ^ max 0 (q - 2) * ((|U| / N) * ∑ ab, (zmodCoarsePairLaw p m M hmM η ab) ^ q + N ^ (-r_q))`.

Note: `IsUnit u` is not even required, since `cast_m(x - x') = -cast_m(u) * cast_m(y - y')`
already guarantees `cast_m(y - y') ≠ 0` whenever `(x, y)` and `(x', y')` lie in distinct
`p ^ m`-boxes. -/
theorem discrete_separated_ultrametric_lq_projection_bound
    {p m M N : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hmM : m < M) (hN : 1 ≤ N)
    {q : ℝ} (hq : 1 < q)
    {U : Finset (ZMod (p ^ M))} (hU_card : U.card ≤ N)
    (hU_sep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      ZMod.castHom (pow_dvd_pow p (by omega : M - m + 1 ≤ M)) (ZMod (p ^ (M - m + 1))) u₁ ≠
      ZMod.castHom (pow_dvd_pow p (by omega : M - m + 1 ≤ M)) (ZMod (p ^ (M - m + 1))) u₂)
    {η : ZMod (p ^ M) × ZMod (p ^ M) → ℝ} (hη : IsProbDist η) :
    (1 / (N : ℝ)) * ∑ u ∈ U, ∑ z : ZMod (p ^ M), (zmodProjLaw p M u η z) ^ q ≤
      (2 : ℝ) ^ max 0 (q - 2) *
        (((U.card : ℝ) / (N : ℝ)) *
          (∑ ab : ZMod (p ^ m) × ZMod (p ^ m), (zmodCoarsePairLaw p m M hmM η ab) ^ q) +
          (N : ℝ) ^ (-min (1 : ℝ) (q - 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := by linarith
  have hs_pos : 0 < q - 1 := by linarith
  let coarse : ZMod (p ^ M) × ZMod (p ^ M) → ZMod (p ^ m) × ZMod (p ^ m) :=
    fun xy => (zmodCast p m M (le_of_lt hmM) xy.1, zmodCast p m M (le_of_lt hmM) xy.2)
  let B : ZMod (p ^ M) → ZMod (p ^ M) × ZMod (p ^ M) → ℝ :=
    fun u xy =>
      ∑ xy' : ZMod (p ^ M) × ZMod (p ^ M),
        if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2 then η xy' else 0
  have hB_nonneg : ∀ u xy, 0 ≤ B u xy := fun u xy =>
    Finset.sum_nonneg fun xy' _ => by split_ifs; exacts [hη.1 xy', le_rfl]
  have hcoarse_nonneg : ∀ ab, 0 ≤ zmodCoarsePairLaw p m M hmM η ab := fun ab =>
    Finset.sum_nonneg fun xy' _ => by split_ifs; exacts [hη.1 xy', le_rfl]
  -- Step 1: Rewrite `∑ z, (zmodProjLaw u η z) ^ q` as `∑ xy, η xy * (zmodProjLaw u η (xy.1 + u * xy.2)) ^ (q - 1)`
  have hproj_rewrite : ∀ u : ZMod (p ^ M),
      ∑ z : ZMod (p ^ M), (zmodProjLaw p M u η z) ^ q =
        ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
          η xy * (zmodProjLaw p M u η (xy.1 + u * xy.2)) ^ (q - 1) := by
    intro u
    have hsplit : ∀ z : ZMod (p ^ M),
        (zmodProjLaw p M u η z) ^ q =
          zmodProjLaw p M u η z * (zmodProjLaw p M u η z) ^ (q - 1) := by
      intro z
      have hnn : 0 ≤ zmodProjLaw p M u η z :=
        Finset.sum_nonneg fun xy _ => by split_ifs; exacts [hη.1 xy, le_rfl]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · simp [← h0, Real.zero_rpow (ne_of_gt hq_pos)]
      · rw [← Real.rpow_one_add' (le_of_lt hpos) (by linarith)]
        ring_nf
    simp_rw [hsplit, zmodProjLaw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Helper rewriting `zmodCoarsePairLaw` in terms of `coarse`
  have hcoarse_def : ∀ ab : ZMod (p ^ m) × ZMod (p ^ m),
      zmodCoarsePairLaw p m M hmM η ab =
        ∑ xy' : ZMod (p ^ M) × ZMod (p ^ M), if coarse xy' = ab then η xy' else 0 := by
    intro ab
    dsimp only [zmodCoarsePairLaw, coarse, zmodCast]
    refine Finset.sum_congr rfl fun xy' _ => ?_
    exact if_congr ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
      rfl rfl
  -- Step 2: Pointwise split `zmodProjLaw u η (xy.1 + u * xy.2) ≤ zmodCoarsePairLaw η (coarse xy) + B u xy`
  have hpoint_le : ∀ u xy,
      zmodProjLaw p M u η (xy.1 + u * xy.2) ≤
        zmodCoarsePairLaw p m M hmM η (coarse xy) + B u xy := by
    intro u xy
    rw [hcoarse_def (coarse xy)]
    dsimp only [zmodProjLaw, B]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun xy' _ => ?_
    by_cases hc : coarse xy' = coarse xy <;> by_cases hcol : xy'.1 + u * xy'.2 = xy.1 + u * xy.2
    · simp [hc, hcol]
    · simp [hc, hcol, hη.1 xy']
    · simp [hc, hcol]
    · simp [hc, hcol]
  -- Step 3: Raise to power `q - 1` and apply `(a + b)^(q - 1) ≤ 2^max(0, q - 2) * (a^(q - 1) + b^(q - 1))`
  have hpoint_rpow : ∀ u xy,
      (zmodProjLaw p M u η (xy.1 + u * xy.2)) ^ (q - 1) ≤
        (2 : ℝ) ^ max 0 (q - 2) *
          ((zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) + (B u xy) ^ (q - 1)) := by
    intro u xy
    have hnn : 0 ≤ zmodProjLaw p M u η (xy.1 + u * xy.2) :=
      Finset.sum_nonneg fun xy' _ => by split_ifs; exacts [hη.1 xy', le_rfl]
    calc
      (zmodProjLaw p M u η (xy.1 + u * xy.2)) ^ (q - 1)
          ≤ (zmodCoarsePairLaw p m M hmM η (coarse xy) + B u xy) ^ (q - 1) :=
            Real.rpow_le_rpow hnn (hpoint_le u xy) (le_of_lt hs_pos)
      _ ≤ (2 : ℝ) ^ max 0 ((q - 1) - 1) *
            ((zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) + (B u xy) ^ (q - 1)) :=
            rpow_add_le_two_mul_add_rpow (hcoarse_nonneg (coarse xy)) (hB_nonneg u xy) hs_pos
      _ = (2 : ℝ) ^ max 0 (q - 2) *
            ((zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) + (B u xy) ^ (q - 1)) := by
            ring_nf
  -- Step 4: Identity for the coarse diagonal term
  have hcoarse_id :
      ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
        η xy * (zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) =
      ∑ ab : ZMod (p ^ m) × ZMod (p ^ m), (zmodCoarsePairLaw p m M hmM η ab) ^ q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := coarse) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hfib :
        ∑ xy ∈ Finset.univ.filter (fun xy => coarse xy = ab),
          η xy * (zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) =
        (∑ xy ∈ Finset.univ.filter (fun xy => coarse xy = ab), η xy) *
          (zmodCoarsePairLaw p m M hmM η ab) ^ (q - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [(Finset.mem_filter.mp hxy).2]
    have hsum_ab :
        ∑ xy ∈ Finset.univ.filter (fun xy => coarse xy = ab), η xy =
          zmodCoarsePairLaw p m M hmM η ab := by
      rw [hcoarse_def ab, Finset.sum_filter]
    rw [hfib, hsum_ab]
    rcases eq_or_lt_of_le (hcoarse_nonneg ab) with h0 | hpos
    · simp [← h0, Real.zero_rpow (ne_of_gt hq_pos)]
    · rw [← Real.rpow_one_add' (le_of_lt hpos) (by linarith)]
      ring_nf
  -- Step 5: Off-diagonal collision sum bound `∑ u ∈ U, B u xy ≤ 1` for each `xy`
  have hB_sum_le : ∀ xy : ZMod (p ^ M) × ZMod (p ^ M), ∑ u ∈ U, B u xy ≤ 1 := by
    intro xy
    dsimp only [B]
    rw [Finset.sum_comm]
    have hinner : ∀ xy' : ZMod (p ^ M) × ZMod (p ^ M),
        (∑ u ∈ U, if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2
          then η xy' else 0) ≤ η xy' := by
      intro xy'
      by_cases hne : coarse xy' ≠ coarse xy
      · have hcard : (U.filter (fun u => xy'.1 + u * xy'.2 = xy.1 + u * xy.2)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
          rcases Finset.mem_filter.mp hu₁ with ⟨hu₁U, hcol1⟩
          rcases Finset.mem_filter.mp hu₂ with ⟨hu₂U, hcol2⟩
          by_contra hne_u
          have hdiff : zmodCast p m M (le_of_lt hmM) xy.1 ≠ zmodCast p m M (le_of_lt hmM) xy'.1 ∨
              zmodCast p m M (le_of_lt hmM) xy.2 ≠ zmodCast p m M (le_of_lt hmM) xy'.2 := by
            by_contra hall
            push Not at hall
            exact hne (Prod.ext hall.1.symm hall.2.symm)
          exact hU_sep u₁ hu₁U u₂ hu₂U hne_u (zmod_collision_eq_cast hm hmM hdiff hcol1 hcol2)
        have heq : (∑ u ∈ U, if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2
            then η xy' else 0) =
            ((U.filter (fun u => xy'.1 + u * xy'.2 = xy.1 + u * xy.2)).card : ℝ) * η xy' := by
          have hcongr : ∀ u ∈ U,
              (if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2 then η xy' else 0) =
              (if xy'.1 + u * xy'.2 = xy.1 + u * xy.2 then η xy' else 0) := by
            intro u _; simp [hne]
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [heq]
        calc
          ((U.filter (fun u => xy'.1 + u * xy'.2 = xy.1 + u * xy.2)).card : ℝ) * η xy'
              ≤ (1 : ℝ) * η xy' :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hη.1 xy')
          _ = η xy' := one_mul _
      · have hzero : ∀ u ∈ U,
            (if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2 then η xy' else 0) = 0 := by
          intro u _; simp [hne]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        exact hη.1 xy'
    calc
      ∑ xy' : ZMod (p ^ M) × ZMod (p ^ M),
          ∑ u ∈ U, (if coarse xy' ≠ coarse xy ∧ xy'.1 + u * xy'.2 = xy.1 + u * xy.2
            then η xy' else 0)
          ≤ ∑ xy' : ZMod (p ^ M) × ZMod (p ^ M), η xy' :=
            Finset.sum_le_sum fun xy' _ => hinner xy'
      _ = 1 := hη.2
  -- Step 6: Bound the off-diagonal average using `avg_rpow_le_neg_min`
  have hoff_le :
      (1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M), η xy * (B u xy) ^ (q - 1) ≤
        (N : ℝ) ^ (-min (1 : ℝ) (q - 1)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
          (1 / (N : ℝ)) * ∑ u ∈ U, η xy * (B u xy) ^ (q - 1)
          = ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
              η xy * ((1 / (N : ℝ)) * ∑ u ∈ U, (B u xy) ^ (q - 1)) := by
            refine Finset.sum_congr rfl fun xy _ => ?_
            rw [← Finset.mul_sum]; ring
      _ ≤ ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
            η xy * (N : ℝ) ^ (-min (1 : ℝ) (q - 1)) := by
            refine Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
              (avg_rpow_le_neg_min U hN hU_card hs_pos (fun u _ => hB_nonneg u xy) (hB_sum_le xy))
              (hη.1 xy)
      _ = (∑ xy : ZMod (p ^ M) × ZMod (p ^ M), η xy) * (N : ℝ) ^ (-min (1 : ℝ) (q - 1)) := by
            rw [← Finset.sum_mul]
      _ = (N : ℝ) ^ (-min (1 : ℝ) (q - 1)) := by rw [hη.2, one_mul]
  -- Step 7: Combine diagonal and off-diagonal bounds
  have hdiag_eq :
      (1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
        η xy * (zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) =
      ((U.card : ℝ) / (N : ℝ)) *
        ∑ ab : ZMod (p ^ m) × ZMod (p ^ m), (zmodCoarsePairLaw p m M hmM η ab) ^ q := by
    rw [Finset.sum_const, nsmul_eq_mul, hcoarse_id]
    ring
  calc
    (1 / (N : ℝ)) * ∑ u ∈ U, ∑ z : ZMod (p ^ M), (zmodProjLaw p M u η z) ^ q
        = (1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
            η xy * (zmodProjLaw p M u η (xy.1 + u * xy.2)) ^ (q - 1) := by
          simp_rw [hproj_rewrite]
    _ ≤ (1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
          η xy * ((2 : ℝ) ^ max 0 (q - 2) *
            ((zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) + (B u xy) ^ (q - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum fun xy _ =>
              mul_le_mul_of_nonneg_left (hpoint_rpow u xy) (hη.1 xy)) (by positivity)
    _ = (2 : ℝ) ^ max 0 (q - 2) *
          ((1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
            η xy * (zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) +
           (1 / (N : ℝ)) * ∑ u ∈ U, ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
            η xy * (B u xy) ^ (q - 1)) := by
          have hexp : ∀ u : ZMod (p ^ M),
              ∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
                η xy * ((2 : ℝ) ^ max 0 (q - 2) *
                  ((zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1) + (B u xy) ^ (q - 1))) =
              (2 : ℝ) ^ max 0 (q - 2) *
                ((∑ xy : ZMod (p ^ M) × ZMod (p ^ M),
                    η xy * (zmodCoarsePairLaw p m M hmM η (coarse xy)) ^ (q - 1)) +
                 (∑ xy : ZMod (p ^ M) × ZMod (p ^ M), η xy * (B u xy) ^ (q - 1))) := by
            intro u
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ => by ring
          simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
    _ ≤ (2 : ℝ) ^ max 0 (q - 2) *
          (((U.card : ℝ) / (N : ℝ)) *
            (∑ ab : ZMod (p ^ m) × ZMod (p ^ m), (zmodCoarsePairLaw p m M hmM η ab) ^ q) +
            (N : ℝ) ^ (-min (1 : ℝ) (q - 1))) := by
          rw [hdiag_eq]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl hoff_le)
            (Real.rpow_nonneg (by norm_num) _)

/-! ## Part 2: Exact Constant-1 Ultrametric Convex-Combination $L^q$-Submultiplicativity -/

/-- Full joint distribution on `α × β` obtained by aggregating fiber laws `ν i` at coarse
atoms `c i : α` with nonnegative weights `w i`. -/
noncomputable def ultrametricConvexFull {α β ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c : ι → α) (ν : ι → β → ℝ) (ab : α × β) : ℝ :=
  ∑ i : ι, if c i = ab.1 then w i * ν i ab.2 else 0

/-- Coarse marginal distribution on `α` obtained by aggregating weights `w i` by `c i : α`. -/
noncomputable def ultrametricConvexCoarse {α ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c : ι → α) (a : α) : ℝ :=
  ∑ i : ι, if c i = a then w i else 0

/-- **Part 2 — Exact Constant-1 Ultrametric Convex-Combination $L^q$-Submultiplicativity Step**:
For any `1 ≤ q`, nonnegative weights `w : ι → ℝ`, coarse assignment `c : ι → α`, fine
probability distributions `ν : ι → β → ℝ`, and uniform fine $L^q$-energy bound
`∀ i, ∑ b, (ν i b) ^ q ≤ M_fine`:
`∑ ab : α × β, (ultrametricConvexFull w c ν ab) ^ q ≤ (∑ a : α, (ultrametricConvexCoarse w c a) ^ q) * M_fine`.

This directly formalizes the exact constant-1 submultiplicativity step `M_{n+m} ≤ M_n * M_m`
in Theorem F. -/
theorem ultrametric_convex_submult_step
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {q : ℝ} (hq : 1 ≤ q)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (c : ι → α)
    {ν : ι → β → ℝ} (hν : ∀ i, IsProbDist (ν i))
    {M_fine : ℝ} (hM : ∀ i, ∑ b : β, (ν i b) ^ q ≤ M_fine) :
    ∑ ab : α × β, (ultrametricConvexFull w c ν ab) ^ q ≤
      (∑ a : α, (ultrametricConvexCoarse w c a) ^ q) * M_fine := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  set S : Finset ι := Finset.univ.filter (fun i : ι => c i = a)
  have hcoarse_eq : ultrametricConvexCoarse w c a = ∑ i ∈ S, w i := by
    simp only [ultrametricConvexCoarse, S, Finset.sum_filter]
  have hcoarse_nn : 0 ≤ ultrametricConvexCoarse w c a := by
    rw [hcoarse_eq]
    exact Finset.sum_nonneg fun i _ => hw i
  have hfull_eq : ∀ b : β, ultrametricConvexFull w c ν (a, b) = ∑ i ∈ S, w i * ν i b := fun b => by
    simp only [ultrametricConvexFull, S, Finset.sum_filter]
  rcases eq_or_lt_of_le hcoarse_nn with h0 | hpos
  · have hw0 : ∀ i ∈ S, w i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp (hcoarse_eq.symm.trans h0.symm) i hi
    have hfull0 : ∀ b : β, ultrametricConvexFull w c ν (a, b) = 0 := fun b => by
      rw [hfull_eq b]
      exact Finset.sum_eq_zero fun i hi => by simp [hw0 i hi]
    simp [hfull0, ← h0, Real.zero_rpow (ne_of_gt hq_pos)]
  · set W : ℝ := ultrametricConvexCoarse w c a
    have hW_pos : 0 < W := hpos
    let lam : ι → ℝ := fun i => w i / W
    have hlam_nn : ∀ i ∈ S, 0 ≤ lam i := fun i _ => div_nonneg (hw i) (le_of_lt hW_pos)
    have hlam_sum : ∑ i ∈ S, lam i = 1 := by
      simp only [lam, ← Finset.sum_div, ← hcoarse_eq]
      exact div_self (ne_of_gt hW_pos)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow hq
    have hpoint : ∀ b : β,
        (ultrametricConvexFull w c ν (a, b)) ^ q ≤ W ^ q * ∑ i ∈ S, lam i * (ν i b) ^ q := by
      intro b
      have hscale : ultrametricConvexFull w c ν (a, b) = W * ∑ i ∈ S, lam i * ν i b := by
        rw [hfull_eq b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [lam]
        field_simp [ne_of_gt hW_pos]
      have hinner_nn : 0 ≤ ∑ i ∈ S, lam i * ν i b :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hlam_nn i hi) ((hν i).1 b)
      have hj : (∑ i ∈ S, lam i * ν i b) ^ q ≤ ∑ i ∈ S, lam i * (ν i b) ^ q :=
        hconv.map_sum_le hlam_nn hlam_sum (fun i _ => (hν i).1 b)
      rw [hscale, Real.mul_rpow (le_of_lt hW_pos) hinner_nn]
      exact mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (le_of_lt hW_pos) q)
    calc
      ∑ b : β, (ultrametricConvexFull w c ν (a, b)) ^ q
          ≤ ∑ b : β, W ^ q * ∑ i ∈ S, lam i * (ν i b) ^ q :=
            Finset.sum_le_sum fun b _ => hpoint b
      _ = W ^ q * ∑ i ∈ S, lam i * ∑ b : β, (ν i b) ^ q := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      _ ≤ W ^ q * ∑ i ∈ S, lam i * M_fine := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hM i) (hlam_nn i hi))
              (Real.rpow_nonneg (le_of_lt hW_pos) q)
      _ = W ^ q * ((∑ i ∈ S, lam i) * M_fine) := by rw [← Finset.sum_mul]
      _ = W ^ q * M_fine := by rw [hlam_sum, one_mul]

/-! ## Part 3: Two-Sided Pointwise Type-Domination Exact Cancellation -/

/-- **Part 3 — Exact Two-Sided Pointwise Type-Domination Cancellation (Matching Step 4 of Theorem F)**:
Working directly at the pre-division log-energy level for `1 < q` (so `q - 1 > 0` is genuinely used
to divide out the Rényi exponent `q - 1`) and retaining both the type-count overhead `E_T` and the
approximation slack `ε * m₀` from Step 4 of Theorem F:
1. `(q - 1) * C + q * c_pen * m₀ ≤ (q - 1) * ((α_star + 2 * η) * K * m₀ + E_T)`
2. `(q - 1) * A + q * c_pen * m₀ ≥ (q - 1) * (α_star - δ) * m₀`
3. `(q - 1) * B + q * c_pen * m₀ ≥ (q - 1) * (α_star + γ - ε) * m₀`
4. `A + H_mu ≤ C` and `H_mu ≥ (α_star - δ) * (K - 1) * m₀`

Subtracting cancels the exponentially small type-weight penalty `q * c_pen * m₀` identically and
yields both Step 4 conclusions simultaneously:
- `0 ≤ C - A - H_mu ∧ C - A - H_mu ≤ (2 * η + δ) * K * m₀ + E_T`, and
- `B - A ≥ (γ - ε - (2 * η + δ) * K) * m₀ - E_T`. -/
theorem two_sided_type_domination_cancel
    {A B C H_mu c_pen α_star γ η δ ε E_T m₀ K q : ℝ}
    (hq : 1 < q) (hm₀ : 0 < m₀) (hδ : 0 ≤ δ)
    (h_upper : (q - 1) * C + q * c_pen * m₀ ≤ (q - 1) * ((α_star + 2 * η) * K * m₀ + E_T))
    (h_dom_m0 : (q - 1) * A + q * c_pen * m₀ ≥ (q - 1) * (α_star - δ) * m₀)
    (h_dom_Km0 : (q - 1) * B + q * c_pen * m₀ ≥ (q - 1) * (α_star + γ - ε) * m₀)
    (h_superadd : A + H_mu ≤ C)
    (h_Hmu_lb : H_mu ≥ (α_star - δ) * (K - 1) * m₀) :
    (0 ≤ C - A - H_mu ∧ C - A - H_mu ≤ (2 * η + δ) * K * m₀ + E_T) ∧
    (B - A ≥ (γ - ε - (2 * η + δ) * K) * m₀ - E_T) := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hCA_mul : (q - 1) * (C - A) ≤ (q - 1) * (((α_star + 2 * η) * K - (α_star - δ)) * m₀ + E_T) := by
    nlinarith [h_upper, h_dom_m0]
  have hCA : C - A ≤ ((α_star + 2 * η) * K - (α_star - δ)) * m₀ + E_T :=
    le_of_mul_le_mul_left hCA_mul hqm1
  have hBC_mul : (q - 1) * (B - C) ≥ (q - 1) * (((α_star + γ - ε) - (α_star + 2 * η) * K) * m₀ - E_T) := by
    nlinarith [h_dom_Km0, h_upper]
  have hBC : B - C ≥ ((α_star + γ - ε) - (α_star + 2 * η) * K) * m₀ - E_T :=
    le_of_mul_le_mul_left hBC_mul hqm1
  have hδm : 0 ≤ δ * m₀ := mul_nonneg hδ (le_of_lt hm₀)
  refine ⟨⟨by linarith [h_superadd], by linarith [hCA, h_Hmu_lb]⟩, ?_⟩
  linarith [hBC, h_superadd, h_Hmu_lb, hδm]

end LocalFieldLqSlicing
