module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace LocalFieldLqSlicing

/-!
# p-Adic Odometer Open Subgroup, Dynamical Equivariance, Marstrand L^2 & Slicing Core

This module formalizes the finite-scale algebraic, harmonic, and geometric theorems
underlying Proposition B1, Theorem B2, and Theorem B3:

1. **p-Adic Odometer Open-Subgroup Theorem**: lifting congruences and exact multiplicative
   orders of principal units in `ZMod (p ^ m)` for odd primes `p` and `p = 2`, yielding
   `m`-uniform index bounds for cyclic odometer subgroups (and contrast with `-1`).
2. **Exact Dynamical Projection Equivariance**: algebraic equivariance of linear projections
   `x + θ * y` under diagonal contractions `(lam₁ ^ b, lam₂ ^ a)` over any commutative ring `R`.
3. **Finite-Scale Ultrametric Marstrand L^2-Energy Integral Bound**: exact fiber counts and
   the `L^2` average energy bound over `(ZMod (p ^ N))ˣ`.
4. **Finite-Scale L^q-Norm to Furstenberg Slicing Cardinality Bound**: pointwise and `L^q`
   energy lower bounds from finite-scale Furstenberg slices.
-/

/-! ## Section 1: Algebraic `ℤ_pˣ` Odometer Open-Subgroup Theorem -/

private lemma odd_prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ p.choose 2 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, rfl⟩ := hodd
  have hchoose : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
    rw [Nat.choose_two_right]
    have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h1]
    have h2 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [h2, Nat.mul_div_right _ (by decide)]
  rw [hchoose]
  exact dvd_mul_right _ _

private lemma odd_prime_step_lifting {p s d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    (1 + d * p ^ s) ^ p ≡ 1 + d * p ^ (s + 1) [MOD p ^ (s + 2)] := by
  rw [add_comm 1 (d * p ^ s), add_pow]
  have hmem0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : (1 : ℕ) ∈ (Finset.range (p + 1)).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨by decide, by have := hp.two_le; omega⟩
  rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
  simp only [pow_zero, Nat.choose_zero_right, pow_one, Nat.choose_one_right, one_pow,
    Nat.cast_id, mul_one]
  have hlin : d * p ^ s * p = d * p ^ (s + 1) := by rw [pow_succ]; ring
  rw [hlin, ← add_assoc]
  have hdvd : p ^ (s + 2) ∣
      ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase 1,
        (d * p ^ s) ^ x * p.choose x := by
    refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    obtain ⟨hj1, hj0, _⟩ := hj
    have hj2 : 2 ≤ j := by omega
    rw [mul_pow, ← pow_mul]
    by_cases hjeq2 : j = 2
    · subst hjeq2
      have hch : p ∣ p.choose 2 := odd_prime_dvd_choose_two hp hp2
      have hpow : p ^ (s + 1) ∣ p ^ (s * 2) := Nat.pow_dvd_pow p (by omega)
      have hmul : p ^ (s + 1) * p ∣ p ^ (s * 2) * p.choose 2 := mul_dvd_mul hpow hch
      have hpow2 : p ^ (s + 2) = p ^ (s + 1) * p := by rw [pow_succ]
      rw [hpow2]
      calc p ^ (s + 1) * p
          ∣ p ^ (s * 2) * p.choose 2 := hmul
        _ ∣ d ^ 2 * (p ^ (s * 2) * p.choose 2) := dvd_mul_left _ _
        _ = d ^ 2 * p ^ (s * 2) * p.choose 2 := by ring
    · have hj3 : 3 ≤ j := by omega
      have hle : s + 2 ≤ s * j := by nlinarith
      have hpow : p ^ (s + 2) ∣ p ^ (s * j) := Nat.pow_dvd_pow p hle
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr ⟨q, rfl⟩)

/-- Lifting congruence for principal units `(1 + c * p ^ r)` at an odd prime `p`:
for every `k : ℕ`, `(1 + c * p ^ r) ^ (p ^ k) ≡ 1 + c * p ^ (r + k) [MOD p ^ (r + k + 1)]`. -/
theorem odd_prime_principal_unit_pow_lifting {p r c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) (k : ℕ) :
    (1 + c * p ^ r) ^ (p ^ k) ≡ 1 + c * p ^ (r + k) [MOD p ^ (r + k + 1)] := by
  induction k with
  | zero =>
    simp [Nat.ModEq]
  | succ k ih =>
    have hmod_rk : (1 + c * p ^ r) ^ (p ^ k) ≡ 1 [MOD p ^ (r + k)] := by
      have h1 : (1 + c * p ^ r) ^ (p ^ k) ≡ 1 + c * p ^ (r + k) [MOD p ^ (r + k)] :=
        ih.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _))
      have h2 : 1 + c * p ^ (r + k) ≡ 1 [MOD p ^ (r + k)] := by
        simp [Nat.ModEq]
      exact h1.trans h2
    have hge1 : 1 ≤ (1 + c * p ^ r) ^ (p ^ k) :=
      Nat.one_le_pow _ _ (by omega)
    have hdvd_sub : p ^ (r + k) ∣ (1 + c * p ^ r) ^ (p ^ k) - 1 :=
      (Nat.modEq_iff_dvd' hge1).mp hmod_rk.symm
    obtain ⟨d, hd⟩ := hdvd_sub
    have hA : (1 + c * p ^ r) ^ (p ^ k) = 1 + d * p ^ (r + k) := by
      have hsub_add := Nat.add_sub_of_le hge1
      rw [hd] at hsub_add
      linarith
    have hdc : d ≡ c [MOD p] := by
      rw [hA] at ih
      have hsub : (1 + d * p ^ (r + k) : ℤ) ≡ (1 + c * p ^ (r + k) : ℤ)
          [ZMOD (p ^ (r + k + 1) : ℤ)] := by
        exact_mod_cast ih
      have hmul : ((d : ℤ) - (c : ℤ)) * (p ^ (r + k) : ℤ) ≡ 0
          [ZMOD (p ^ (r + k + 1) : ℤ)] := by
        have := Int.ModEq.sub_right (1 + c * p ^ (r + k) : ℤ) hsub
        have hEq : (1 + (d : ℤ) * (p ^ (r + k) : ℤ)) - (1 + (c : ℤ) * (p ^ (r + k) : ℤ)) =
            ((d : ℤ) - (c : ℤ)) * (p ^ (r + k) : ℤ) := by ring
        rw [hEq, sub_self] at this
        exact this
      rw [Int.modEq_zero_iff_dvd] at hmul
      have hpow : (p ^ (r + k + 1) : ℤ) = (p : ℤ) * (p ^ (r + k) : ℤ) := by
        rw [pow_succ]; ring
      rw [hpow] at hmul
      have hpos : (p ^ (r + k) : ℤ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero (r + k) hp.ne_zero)
      have hdvdZ : (p : ℤ) ∣ (d : ℤ) - (c : ℤ) := (mul_dvd_mul_iff_right hpos).mp hmul
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using hdvdZ.neg_right))
    have hstep : (1 + d * p ^ (r + k)) ^ p ≡ 1 + d * p ^ (r + k + 1) [MOD p ^ (r + k + 2)] :=
      odd_prime_step_lifting hp hp2 (by omega)
    have hcong : 1 + d * p ^ (r + k + 1) ≡ 1 + c * p ^ (r + k + 1) [MOD p ^ (r + k + 2)] := by
      have hmul : d * p ^ (r + k + 1) ≡ c * p ^ (r + k + 1) [MOD p * p ^ (r + k + 1)] := by
        change (d * p ^ (r + k + 1)) % (p * p ^ (r + k + 1)) =
          (c * p ^ (r + k + 1)) % (p * p ^ (r + k + 1))
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hdc]
      have hpow : p * p ^ (r + k + 1) = p ^ (r + k + 2) := by rw [pow_succ]; ring
      rw [hpow] at hmul
      exact hmul.add_left 1
    have hcomb : r + (k + 1) = r + k + 1 := by omega
    have hcomb2 : r + k + 1 + 1 = r + k + 2 := by omega
    rw [hcomb, hcomb2, pow_succ p k, pow_mul, hA]
    exact hstep.trans hcong

/-- Exact multiplicative order of `1 + c * p ^ r` in `ZMod (p ^ m)` for an odd prime `p`,
`r ≥ 1`, `¬ p ∣ c`, and `m ≥ r`. -/
theorem odd_prime_principal_unit_exact_order {p r c m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) (hc : ¬ p ∣ c) (hm : r ≤ m) :
    orderOf ((1 + c * p ^ r : ℕ) : ZMod (p ^ m)) = p ^ (m - r) := by
  by_cases hmr : m = r
  · subst hmr
    simp only [Nat.sub_self, pow_zero]
    have hcast : ((1 + c * p ^ m : ℕ) : ZMod (p ^ m)) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [hcast, orderOf_one]
  · have hlt : r < m := lt_of_le_of_ne hm (Ne.symm hmr)
    set k := m - r - 1 with hk_def
    have hmr_eq : m - r = k + 1 := by omega
    have hrk : r + k + 1 = m := by omega
    rw [hmr_eq]
    refine orderOf_eq_prime_pow (hp := ⟨hp⟩) ?_ ?_
    · intro hbad
      have h1 : (((1 + c * p ^ r) ^ (p ^ k) : ℕ) : ZMod (p ^ m)) = (1 : ℕ) := by
        simpa [Nat.cast_pow] using hbad
      rw [ZMod.natCast_eq_natCast_iff] at h1
      have hlift := odd_prime_principal_unit_pow_lifting (c := c) hp hp2 hr k
      rw [hrk] at hlift
      have h2 : 1 + c * p ^ (r + k) ≡ 1 [MOD p ^ m] := hlift.symm.trans h1
      have hdvd : p ^ m ∣ c * p ^ (r + k) := by
        have hsub := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + c * p ^ (r + k))).mp h2.symm
        simpa using hsub
      rw [← hrk, pow_succ] at hdvd
      have hpos : 0 < p ^ (r + k) := pow_pos hp.pos _
      rw [mul_comm c (p ^ (r + k))] at hdvd
      exact hc ((Nat.mul_dvd_mul_iff_left hpos).mp hdvd)
    · have hlift := odd_prime_principal_unit_pow_lifting (c := c) hp hp2 hr (k + 1)
      have hrk1 : r + (k + 1) = m := by omega
      rw [hrk1] at hlift
      have hmod : (1 + c * p ^ r) ^ (p ^ (k + 1)) ≡ 1 [MOD p ^ m] := by
        have h1 := hlift.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ m))
        have h2 : 1 + c * p ^ m ≡ 1 [MOD p ^ m] := by
          simp [Nat.ModEq]
        exact h1.trans h2
      have hcast : (((1 + c * p ^ r) ^ (p ^ (k + 1)) : ℕ) : ZMod (p ^ m)) = (1 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa [Nat.cast_pow] using hcast

/-- Lifting congruence for `2`-adic principal units `(1 + c * 2 ^ r)` with `r ≥ 2`
(in particular `r ≥ 3`): for every `k : ℕ`,
`(1 + c * 2 ^ r) ^ (2 ^ k) ≡ 1 + c * 2 ^ (r + k) [MOD 2 ^ (r + k + 1)]`. -/
theorem two_adic_unit_pow_lifting {r c : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (1 + c * 2 ^ r) ^ (2 ^ k) ≡ 1 + c * 2 ^ (r + k) [MOD 2 ^ (r + k + 1)] := by
  induction k with
  | zero =>
    simp [Nat.ModEq]
  | succ k ih =>
    have hmod_rk : (1 + c * 2 ^ r) ^ (2 ^ k) ≡ 1 [MOD 2 ^ (r + k)] := by
      have h1 : (1 + c * 2 ^ r) ^ (2 ^ k) ≡ 1 + c * 2 ^ (r + k) [MOD 2 ^ (r + k)] :=
        ih.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ _))
      have h2 : 1 + c * 2 ^ (r + k) ≡ 1 [MOD 2 ^ (r + k)] := by
        simp [Nat.ModEq]
      exact h1.trans h2
    have hge1 : 1 ≤ (1 + c * 2 ^ r) ^ (2 ^ k) :=
      Nat.one_le_pow _ _ (by omega)
    have hdvd_sub : 2 ^ (r + k) ∣ (1 + c * 2 ^ r) ^ (2 ^ k) - 1 :=
      (Nat.modEq_iff_dvd' hge1).mp hmod_rk.symm
    obtain ⟨d, hd⟩ := hdvd_sub
    have hA : (1 + c * 2 ^ r) ^ (2 ^ k) = 1 + d * 2 ^ (r + k) := by
      have hsub_add := Nat.add_sub_of_le hge1
      rw [hd] at hsub_add
      linarith
    have hdc : d ≡ c [MOD 2] := by
      rw [hA] at ih
      have hsub : (1 + d * 2 ^ (r + k) : ℤ) ≡ (1 + c * 2 ^ (r + k) : ℤ)
          [ZMOD (2 ^ (r + k + 1) : ℤ)] := by
        exact_mod_cast ih
      have hmul : ((d : ℤ) - (c : ℤ)) * (2 ^ (r + k) : ℤ) ≡ 0
          [ZMOD (2 ^ (r + k + 1) : ℤ)] := by
        have := Int.ModEq.sub_right (1 + c * 2 ^ (r + k) : ℤ) hsub
        have hEq : (1 + (d : ℤ) * (2 ^ (r + k) : ℤ)) - (1 + (c : ℤ) * (2 ^ (r + k) : ℤ)) =
            ((d : ℤ) - (c : ℤ)) * (2 ^ (r + k) : ℤ) := by ring
        rw [hEq, sub_self] at this
        exact this
      rw [Int.modEq_zero_iff_dvd] at hmul
      have hpow : (2 ^ (r + k + 1) : ℤ) = (2 : ℤ) * (2 ^ (r + k) : ℤ) := by
        rw [pow_succ]; ring
      rw [hpow] at hmul
      have hpos : (2 ^ (r + k) : ℤ) ≠ 0 := by positivity
      have hdvdZ : (2 : ℤ) ∣ (d : ℤ) - (c : ℤ) := (mul_dvd_mul_iff_right hpos).mp hmul
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using hdvdZ.neg_right))
    have hsq : (1 + d * 2 ^ (r + k)) ^ 2 =
        1 + d * 2 ^ (r + k + 1) + d ^ 2 * 2 ^ (2 * (r + k)) := by
      have h2 : 2 ^ (r + k + 1) = 2 * 2 ^ (r + k) := by rw [pow_succ]; ring
      have h3 : 2 ^ (2 * (r + k)) = (2 ^ (r + k)) ^ 2 := by rw [mul_comm, pow_mul]
      rw [h2, h3]; ring
    have hstep : (1 + d * 2 ^ (r + k)) ^ 2 ≡ 1 + d * 2 ^ (r + k + 1) [MOD 2 ^ (r + k + 2)] := by
      rw [hsq]
      have hdvd2 : 2 ^ (r + k + 2) ∣ d ^ 2 * 2 ^ (2 * (r + k)) :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
      simpa using (Nat.modEq_zero_iff_dvd.mpr hdvd2).add_left (1 + d * 2 ^ (r + k + 1))
    have hcong : 1 + d * 2 ^ (r + k + 1) ≡ 1 + c * 2 ^ (r + k + 1) [MOD 2 ^ (r + k + 2)] := by
      have hmul : d * 2 ^ (r + k + 1) ≡ c * 2 ^ (r + k + 1) [MOD 2 * 2 ^ (r + k + 1)] := by
        change (d * 2 ^ (r + k + 1)) % (2 * 2 ^ (r + k + 1)) =
          (c * 2 ^ (r + k + 1)) % (2 * 2 ^ (r + k + 1))
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hdc]
      have hpow : 2 * 2 ^ (r + k + 1) = 2 ^ (r + k + 2) := by rw [pow_succ]; ring
      rw [hpow] at hmul
      exact hmul.add_left 1
    have hcomb : r + (k + 1) = r + k + 1 := by omega
    have hcomb2 : r + k + 1 + 1 = r + k + 2 := by omega
    rw [hcomb, hcomb2, pow_succ 2 k, pow_mul, hA]
    exact hstep.trans hcong

/-- Exact multiplicative order of `1 + c * 2 ^ r` in `ZMod (2 ^ m)` for odd `c`,
`r ≥ 2` (in particular `r ≥ 3`), and `m ≥ r`. -/
theorem two_adic_unit_exact_order {r c m : ℕ}
    (hr : 2 ≤ r) (hc : ¬ 2 ∣ c) (hm : r ≤ m) :
    orderOf ((1 + c * 2 ^ r : ℕ) : ZMod (2 ^ m)) = 2 ^ (m - r) := by
  by_cases hmr : m = r
  · subst hmr
    simp only [Nat.sub_self, pow_zero]
    have hcast : ((1 + c * 2 ^ m : ℕ) : ZMod (2 ^ m)) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [hcast, orderOf_one]
  · have hlt : r < m := lt_of_le_of_ne hm (Ne.symm hmr)
    set k := m - r - 1 with hk_def
    have hmr_eq : m - r = k + 1 := by omega
    have hrk : r + k + 1 = m := by omega
    rw [hmr_eq]
    refine orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) ?_ ?_
    · intro hbad
      have h1 : (((1 + c * 2 ^ r) ^ (2 ^ k) : ℕ) : ZMod (2 ^ m)) = (1 : ℕ) := by
        simpa [Nat.cast_pow] using hbad
      rw [ZMod.natCast_eq_natCast_iff] at h1
      have hlift := two_adic_unit_pow_lifting hr k (c := c)
      rw [hrk] at hlift
      have h2 : 1 + c * 2 ^ (r + k) ≡ 1 [MOD 2 ^ m] := hlift.symm.trans h1
      have hdvd : 2 ^ m ∣ c * 2 ^ (r + k) := by
        have hsub := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + c * 2 ^ (r + k))).mp h2.symm
        simpa using hsub
      rw [← hrk, pow_succ] at hdvd
      have hpos : 0 < 2 ^ (r + k) := pow_pos (by decide) _
      rw [mul_comm c (2 ^ (r + k))] at hdvd
      exact hc ((Nat.mul_dvd_mul_iff_left hpos).mp hdvd)
    · have hlift := two_adic_unit_pow_lifting hr (k + 1) (c := c)
      have hrk1 : r + (k + 1) = m := by omega
      rw [hrk1] at hlift
      have hmod : (1 + c * 2 ^ r) ^ (2 ^ (k + 1)) ≡ 1 [MOD 2 ^ m] := by
        have h1 := hlift.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ m))
        have h2 : 1 + c * 2 ^ m ≡ 1 [MOD 2 ^ m] := by
          simp [Nat.ModEq]
        exact h1.trans h2
      have hcast : (((1 + c * 2 ^ r) ^ (2 ^ (k + 1)) : ℕ) : ZMod (2 ^ m)) = (1 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa [Nat.cast_pow] using hcast

/-- Open-subgroup cardinality and `m`-uniform index bound for any odometer unit
`u : (ZMod (p ^ m))ˣ` whose `t`-th power (e.g. `t = p - 1` for odd `p`, or `t = 2` for `p = 2`)
equals `1 + c * p ^ r` with `¬ p ∣ c` and `r ≤ m` (`r ≥ 1` for odd `p`, `r ≥ 2` for `p = 2`). -/
theorem zmod_odometer_open_subgroup_card {p r c m t : ℕ}
    (hp : p.Prime)
    (hr : (p ≠ 2 ∧ 1 ≤ r) ∨ (p = 2 ∧ 2 ≤ r))
    (hc : ¬ p ∣ c) (hm : r ≤ m)
    (u : (ZMod (p ^ m))ˣ)
    (hu : ((u ^ t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = ((1 + c * p ^ r : ℕ) : ZMod (p ^ m))) :
    p ^ (m - r) ≤ Nat.card (Subgroup.zpowers u) ∧
      (Subgroup.zpowers u).index ≤ (p - 1) * p ^ (r - 1) := by
  have hr1 : 1 ≤ r := by rcases hr with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hm1 : 1 ≤ m := le_trans hr1 hm
  have hord_pow : orderOf (u ^ t) = p ^ (m - r) := by
    rw [← orderOf_units, hu]
    rcases hr with ⟨hp2, h1⟩ | ⟨rfl, h2⟩
    · exact odd_prime_principal_unit_exact_order hp hp2 h1 hc hm
    · exact two_adic_unit_exact_order h2 hc hm
  have hpow_dvd : orderOf (u ^ t) ∣ orderOf u := by
    rw [orderOf_dvd_iff_pow_eq_one]
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcard_eq : Nat.card (Subgroup.zpowers u) = orderOf u := Nat.card_zpowers u
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hcard_ge : p ^ (m - r) ≤ Nat.card (Subgroup.zpowers u) := by
    rw [hcard_eq, ← hord_pow]
    exact Nat.le_of_dvd hord_pos hpow_dvd
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have htot : Nat.card (ZMod (p ^ m))ˣ = (p - 1) * p ^ (m - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hm1]
    ring
  have hlag : (Subgroup.zpowers u).index * Nat.card (Subgroup.zpowers u) =
      (p - 1) * p ^ (m - 1) := by
    rw [← htot, Subgroup.index_mul_card]
  have hexp : (p - 1) * p ^ (m - 1) = (p - 1) * p ^ (r - 1) * p ^ (m - r) := by
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hidx : (Subgroup.zpowers u).index ≤ (p - 1) * p ^ (r - 1) := by
    have hmul : (Subgroup.zpowers u).index * p ^ (m - r) ≤
        (p - 1) * p ^ (r - 1) * p ^ (m - r) := by
      calc (Subgroup.zpowers u).index * p ^ (m - r)
          ≤ (Subgroup.zpowers u).index * Nat.card (Subgroup.zpowers u) :=
            Nat.mul_le_mul_left _ hcard_ge
        _ = (p - 1) * p ^ (m - 1) := hlag
        _ = (p - 1) * p ^ (r - 1) * p ^ (m - r) := hexp
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos _)
  exact ⟨hcard_ge, hidx⟩

/-- Contrast with unit-root resonance: for `p ^ m > 2`, `-1` in `(ZMod (p ^ m))ˣ` has exact
order `2` (so its cyclic subgroup does not grow with `m`). -/
theorem unit_root_neg_one_order_two {p m : ℕ} (hgt : 2 < p ^ m) :
    orderOf (-1 : (ZMod (p ^ m))ˣ) = 2 := by
  have : NeZero (p ^ m) := ⟨by omega⟩
  refine orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) ?_ ?_
  · simp
  · intro h
    have hval : ((-1 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = (1 : ZMod (p ^ m)) :=
      congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hval
    have h2 : ((2 : ℕ) : ZMod (p ^ m)) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
      calc (1 : ZMod (p ^ m)) + 1 = (-1) + 1 := by rw [hval]
        _ = 0 := neg_add_cancel 1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hle : p ^ m ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega

/-! ## Section 2: Exact Dynamical Projection Equivariance -/

/-- Linear projection `π_θ(x, y) := x + θ * y` over any commutative ring `R`. -/
def linProj {R : Type*} [CommRing R] (θ x y : R) : R :=
  x + θ * y

/-- Exact one-step dynamical projection equivariance:
for `lam₁ = π ^ a * u₁`, `lam₂ = π ^ b * u₂`, and `u = u₁ ^ b * (u₂ ^ a)⁻¹`,
`π_θ(lam₁ ^ b * x, lam₂ ^ a * y) = lam₁ ^ b * π_(θ * u⁻¹)(x, y)`. -/
theorem dynamical_projection_equivariance {R : Type*} [CommRing R]
    (π θ x y : R) (a b : ℕ) (u₁ u₂ : Rˣ) :
    let lam₁ : R := π ^ a * (u₁ : R)
    let lam₂ : R := π ^ b * (u₂ : R)
    let u : Rˣ := u₁ ^ b * (u₂ ^ a)⁻¹
    linProj θ (lam₁ ^ b * x) (lam₂ ^ a * y) = lam₁ ^ b * linProj (θ * ((u⁻¹ : Rˣ) : R)) x y := by
  intro lam₁ lam₂ u
  simp only [linProj, lam₁, lam₂, u]
  rw [mul_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hab : a * b = b * a := mul_comm a b
  have hinv : (((u₁ ^ b * (u₂ ^ a)⁻¹)⁻¹ : Rˣ) : R) =
      ((u₂ ^ a : Rˣ) : R) * (((u₁ ^ b)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  rw [hinv, hab]
  have hcancel : (u₁ : R) ^ b * (((u₁ ^ b)⁻¹ : Rˣ) : R) = 1 := by
    have : ((u₁ ^ b : Rˣ) : R) * (((u₁ ^ b)⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simpa [Units.val_pow_eq_pow_val] using this
  have hRHS :
      π ^ (b * a) * (u₁ : R) ^ b * (θ * (((u₂ ^ a : Rˣ) : R) * (((u₁ ^ b)⁻¹ : Rˣ) : R)) * y) =
      θ * (π ^ (b * a) * (u₂ : R) ^ a * y) := by
    calc π ^ (b * a) * (u₁ : R) ^ b * (θ * (((u₂ ^ a : Rˣ) : R) * (((u₁ ^ b)⁻¹ : Rˣ) : R)) * y)
        = θ * (π ^ (b * a) * ((u₂ ^ a : Rˣ) : R) * y) *
            ((u₁ : R) ^ b * (((u₁ ^ b)⁻¹ : Rˣ) : R)) := by ring
      _ = θ * (π ^ (b * a) * ((u₂ ^ a : Rˣ) : R) * y) * 1 := by rw [hcancel]
      _ = θ * (π ^ (b * a) * (u₂ : R) ^ a * y) := by simp [Units.val_pow_eq_pow_val]
  rw [hRHS]

/-- Iterated `k`-step dynamical projection equivariance:
`π_θ((lam₁ ^ b) ^ k * x, (lam₂ ^ a) ^ k * y) = (lam₁ ^ b) ^ k * π_(θ * (u⁻¹) ^ k)(x, y)`. -/
theorem dynamical_projection_equivariance_iter {R : Type*} [CommRing R]
    (π θ x y : R) (a b k : ℕ) (u₁ u₂ : Rˣ) :
    let lam₁ : R := π ^ a * (u₁ : R)
    let lam₂ : R := π ^ b * (u₂ : R)
    let u : Rˣ := u₁ ^ b * (u₂ ^ a)⁻¹
    linProj θ ((lam₁ ^ b) ^ k * x) ((lam₂ ^ a) ^ k * y) =
      (lam₁ ^ b) ^ k * linProj (θ * (((u⁻¹) ^ k : Rˣ) : R)) x y := by
  intro lam₁ lam₂ u
  induction k generalizing θ with
  | zero =>
    simp [linProj]
  | succ k ih =>
    have hstep := dynamical_projection_equivariance π θ
      ((lam₁ ^ b) ^ k * x) ((lam₂ ^ a) ^ k * y) a b u₁ u₂
    have h1 : (lam₁ ^ b) ^ (k + 1) * x = lam₁ ^ b * ((lam₁ ^ b) ^ k * x) := by rw [pow_succ']; ring
    have h2 : (lam₂ ^ a) ^ (k + 1) * y = lam₂ ^ a * ((lam₂ ^ a) ^ k * y) := by rw [pow_succ']; ring
    rw [h1, h2]
    change linProj θ (lam₁ ^ b * ((lam₁ ^ b) ^ k * x)) (lam₂ ^ a * ((lam₂ ^ a) ^ k * y)) = _
    rw [hstep, ih (θ * ((u⁻¹ : Rˣ) : R))]
    have hpow : (lam₁ ^ b) ^ (k + 1) = lam₁ ^ b * (lam₁ ^ b) ^ k := pow_succ' _ k
    have hupow : (((u⁻¹) ^ (k + 1) : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * (((u⁻¹) ^ k : Rˣ) : R) := by
      rw [pow_succ', Units.val_mul]
    rw [hpow, hupow, mul_assoc, mul_assoc]

/-! ## Shared Finite-Scale Convolution, Pushforward, and Projection Operators -/

/-- Additive convolution of two real-valued measures on a finite additive abelian group. -/
def odomAddConv {G : Type*} [AddCommGroup G] [Fintype G] (μ ν : G → ℝ) (z : G) : ℝ :=
  ∑ x : G, μ x * ν (z - x)

/-- Pushforward of a real-valued measure on a finite commutative ring by multiplication by `θ`. -/
def mulPush {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (θ : R) (ν : R → ℝ) (y : R) : ℝ :=
  ∑ w : R, if θ * w = y then ν w else 0

/-- Coarse-scale marginal projection of `μ : ZMod (p ^ N) → ℝ` onto `ZMod (p ^ k)`. -/
def proj {p N : ℕ} [NeZero (p ^ N)] (k : ℕ) (μ : ZMod (p ^ N) → ℝ) (u : ZMod (p ^ k)) : ℝ :=
  ∑ x : ZMod (p ^ N), if (ZMod.cast x : ZMod (p ^ k)) = u then μ x else 0

/-- Exact bilinear expansion of `odomAddConv μ (mulPush θ ν) z`. -/
lemma addConv_mulPush_eq_sum {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (θ : R) (μ ν : R → ℝ) (z : R) :
    odomAddConv μ (mulPush θ ν) z =
      ∑ x : R, ∑ y : R, if x + θ * y = z then μ x * ν y else 0 := by
  unfold odomAddConv mulPush
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : θ * y = z - x ↔ x + θ * y = z := by
    constructor <;> intro h
    · rw [h, add_sub_cancel]
    · rw [← h, add_sub_cancel_left]
  by_cases h : x + θ * y = z
  · simp [hiff.mpr h]
  · simp [h, show θ * y ≠ z - x from fun h' => h (hiff.mp h')]

lemma addConv_mulPush_nonneg {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (θ : R) {μ ν : R → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (z : R) :
    0 ≤ odomAddConv μ (mulPush θ ν) z := by
  rw [addConv_mulPush_eq_sum]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hμ x) (hν y)
  · exact le_rfl

/-! ## Section 3: Finite-Scale Ultrametric Marstrand `L^2`-Energy Integral Bound -/

/-- Number of unit directions `θ : (ZMod (p ^ N))ˣ` satisfying `dx + θ.val * dy = 0`. -/
def fiberCard (p N : ℕ) [NeZero (p ^ N)] (dx dy : ZMod (p ^ N)) : ℕ :=
  (Finset.univ.filter (fun θ : (ZMod (p ^ N))ˣ => dx + θ.val * dy = 0)).card

private lemma zmod_cast_eq_castHom {p j N : ℕ} [NeZero p] (hj : j ≤ N) (z : ZMod (p ^ N)) :
    (ZMod.cast z : ZMod (p ^ j)) =
      ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ j)) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.cast_natCast (Nat.pow_dvd_pow p hj), map_natCast]

private lemma zmod_cast_eq_zero_iff_dvd {p j N : ℕ} [NeZero p] (hj : j ≤ N) (z : ZMod (p ^ N)) :
    (ZMod.cast z : ZMod (p ^ j)) = 0 ↔ p ^ j ∣ z.val := by
  have h1 : (ZMod.cast z : ZMod (p ^ j)) = ((z.val : ℕ) : ZMod (p ^ j)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact ZMod.cast_natCast (Nat.pow_dvd_pow p hj) z.val
  rw [h1, ZMod.natCast_eq_zero_iff]

/-- Exact fiber count at the origin `(dx, dy) = (0, 0)`: every unit in `(ZMod (p ^ N))ˣ`
annihilates `(0, 0)`, giving `(p - 1) * p ^ (N - 1)`. -/
theorem fiberCard_zero_zero {p N : ℕ} (hp : p.Prime) [NeZero p] (hN : 1 ≤ N) :
    fiberCard p N 0 0 = (p - 1) * p ^ (N - 1) := by
  unfold fiberCard
  have hfilt : (Finset.univ.filter (fun θ : (ZMod (p ^ N))ˣ => (0 : ZMod (p ^ N)) + θ.val * 0 = 0)) =
      Finset.univ := by
    ext θ; simp
  rw [hfilt, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hN]
  ring

/-- Exact ultrametric fiber bound: if `k < N` is the minimum `p`-adic valuation of `(dx, dy)`
in `ZMod (p ^ N)` (meaning `p ^ k` divides both `dx, dy` and `p ^ (k + 1)` does not divide both),
then `|{θ ∈ (ZMod (p ^ N))ˣ | dx + θ.val * dy = 0}| ≤ p ^ k`. -/
theorem fiberCard_le_pow_of_min_val {p N k : ℕ} (hp : p.Prime) [NeZero p]
    (hk : k < N) (dx dy : ZMod (p ^ N))
    (hdiv : (ZMod.cast dx : ZMod (p ^ k)) = 0 ∧ (ZMod.cast dy : ZMod (p ^ k)) = 0)
    (hndiv : ¬ ((ZMod.cast dx : ZMod (p ^ (k + 1))) = 0 ∧
      (ZMod.cast dy : ZMod (p ^ (k + 1))) = 0)) :
    fiberCard p N dx dy ≤ p ^ k := by
  set S := Finset.univ.filter (fun θ : (ZMod (p ^ N))ˣ => dx + θ.val * dy = 0) with hS_def
  change S.card ≤ p ^ k
  by_cases hne : S.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have h0 : dx + θ₀.val * dy = 0 := (Finset.mem_filter.mp hθ₀).2
    have hk1_le : k + 1 ≤ N := hk
    have hdy_ne : (ZMod.cast dy : ZMod (p ^ (k + 1))) ≠ 0 := by
      intro hdy0
      apply hndiv
      refine ⟨?_, hdy0⟩
      rw [zmod_cast_eq_castHom hk1_le] at hdy0 ⊢
      have hf0 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hk1_le) (ZMod (p ^ (k + 1)))) h0
      rw [map_add, map_mul, map_zero, hdy0, mul_zero, add_zero] at hf0
      exact hf0
    have hdvd_dy : p ^ k ∣ dy.val := (zmod_cast_eq_zero_iff_dvd (le_of_lt hk) dy).mp hdiv.2
    have hndvd_dy : ¬ p ^ (k + 1) ∣ dy.val := by
      rwa [← zmod_cast_eq_zero_iff_dvd hk1_le dy]
    obtain ⟨b, hb⟩ := hdvd_dy
    have hnb : ¬ p ∣ b := by
      intro hpb
      apply hndvd_dy
      obtain ⟨q, rfl⟩ := hpb
      exact ⟨q, by rw [hb, pow_succ]; ring⟩
    have hcop : Nat.Coprime (p ^ (N - k)) b :=
      (hp.coprime_iff_not_dvd.mpr hnb).pow_left (N - k)
    have hsame_cast : ∀ θ ∈ S,
        (ZMod.cast θ.val : ZMod (p ^ (N - k))) = (ZMod.cast θ₀.val : ZMod (p ^ (N - k))) := by
      intro θ hθ
      have h1 : dx + θ.val * dy = 0 := (Finset.mem_filter.mp hθ).2
      have hsub_mul : (θ.val - θ₀.val) * dy = 0 := by
        calc (θ.val - θ₀.val) * dy = (dx + θ.val * dy) - (dx + θ₀.val * dy) := by ring
          _ = 0 - 0 := by rw [h1, h0]
          _ = 0 := sub_self 0
      set w : ZMod (p ^ N) := θ.val - θ₀.val
      have hcast0 : ((w.val * dy.val : ℕ) : ZMod (p ^ N)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsub_mul]
      rw [ZMod.natCast_eq_zero_iff, hb] at hcast0
      have hpowN : p ^ N = p ^ k * p ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
      have hcast1 : p ^ k * p ^ (N - k) ∣ p ^ k * (w.val * b) := by
        rw [← hpowN]
        simpa [mul_left_comm, mul_comm, mul_assoc] using hcast0
      have hdvd_wb : p ^ (N - k) ∣ w.val * b :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp hcast1
      have hdvd_w : p ^ (N - k) ∣ w.val := hcop.dvd_of_dvd_mul_right hdvd_wb
      have hw0 : (ZMod.cast w : ZMod (p ^ (N - k))) = 0 :=
        (zmod_cast_eq_zero_iff_dvd (Nat.sub_le N k) w).mpr hdvd_w
      rw [zmod_cast_eq_castHom (Nat.sub_le N k), map_sub,
        ← zmod_cast_eq_castHom (Nat.sub_le N k), ← zmod_cast_eq_castHom (Nat.sub_le N k),
        sub_eq_zero] at hw0
      exact hw0
    have hdiv_lt : ∀ θ : (ZMod (p ^ N))ˣ, θ.val.val / p ^ (N - k) < p ^ k := by
      intro θ
      have hltN : θ.val.val < p ^ N := ZMod.val_lt θ.val
      have hpowN : p ^ N = p ^ (N - k) * p ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
      have hltN' : θ.val.val < p ^ (N - k) * p ^ k := lt_of_lt_of_eq hltN hpowN
      exact Nat.div_lt_of_lt_mul hltN'
    let f : (ZMod (p ^ N))ˣ → Fin (p ^ k) := fun θ => ⟨θ.val.val / p ^ (N - k), hdiv_lt θ⟩
    have hinj : Set.InjOn f (S : Set (ZMod (p ^ N))ˣ) := by
      intro θ₁ hθ₁ θ₂ hθ₂ hfeq
      have hq : θ₁.val.val / p ^ (N - k) = θ₂.val.val / p ^ (N - k) :=
        congrArg Fin.val hfeq
      have hcast_eq : (ZMod.cast θ₁.val : ZMod (p ^ (N - k))) =
          (ZMod.cast θ₂.val : ZMod (p ^ (N - k))) :=
        (hsame_cast θ₁ hθ₁).trans (hsame_cast θ₂ hθ₂).symm
      have hmod : θ₁.val.val % p ^ (N - k) = θ₂.val.val % p ^ (N - k) := by
        have h1 : ((θ₁.val.val : ℕ) : ZMod (p ^ (N - k))) =
            ((θ₂.val.val : ℕ) : ZMod (p ^ (N - k))) := by
          have hc1 : (ZMod.cast θ₁.val : ZMod (p ^ (N - k))) =
              ((θ₁.val.val : ℕ) : ZMod (p ^ (N - k))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val θ₁.val]
            exact ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le N k)) θ₁.val.val
          have hc2 : (ZMod.cast θ₂.val : ZMod (p ^ (N - k))) =
              ((θ₂.val.val : ℕ) : ZMod (p ^ (N - k))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val θ₂.val]
            exact ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le N k)) θ₂.val.val
          rw [← hc1, ← hc2, hcast_eq]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      have hval_eq : θ₁.val.val = θ₂.val.val := by
        rw [← Nat.div_add_mod θ₁.val.val (p ^ (N - k)),
          ← Nat.div_add_mod θ₂.val.val (p ^ (N - k)), hq, hmod]
      exact Units.ext (ZMod.val_injective (p ^ N) hval_eq)
    have hcard_le : S.card ≤ (Finset.univ : Finset (Fin (p ^ k))).card :=
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma fiberCard_le_diag_add_sum_range {p N : ℕ} (hp : p.Prime) [NeZero p]
    (hN : 1 ≤ N) (x₁ x₂ y₁ y₂ : ZMod (p ^ N)) :
    (fiberCard p N (x₁ - x₂) (y₁ - y₂) : ℝ) ≤
      (if x₁ = x₂ ∧ y₁ = y₂ then ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) else 0) +
      ∑ k ∈ Finset.range N,
        if (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ ∧
           (ZMod.cast y₁ : ZMod (p ^ k)) = ZMod.cast y₂
        then (p : ℝ) ^ k else 0 := by
  by_cases hdiag : x₁ = x₂ ∧ y₁ = y₂
  · rcases hdiag with ⟨rfl, rfl⟩
    rw [sub_self, sub_self, fiberCard_zero_zero hp hN]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, (p : ℝ) ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    have hcast : (((p - 1) * p ^ (N - 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow]
    rw [hcast]
    simp only [and_self, ↓reduceIte]
    linarith
  · simp only [hdiag, ↓reduceIte, zero_add]
    have hnotzero : ¬ (x₁ - x₂ = 0 ∧ y₁ - y₂ = 0) := by
      intro ⟨hx, hy⟩
      exact hdiag ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩
    set J := (Finset.range N).filter (fun k =>
      (ZMod.cast (x₁ - x₂) : ZMod (p ^ k)) = 0 ∧ (ZMod.cast (y₁ - y₂) : ZMod (p ^ k)) = 0)
    have h0J : 0 ∈ J := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · rw [zmod_cast_eq_zero_iff_dvd (Nat.zero_le N), pow_zero]; exact one_dvd _
      · rw [zmod_cast_eq_zero_iff_dvd (Nat.zero_le N), pow_zero]; exact one_dvd _
    set k₀ := J.max' ⟨0, h0J⟩ with hk₀_def
    have hk₀_mem : k₀ ∈ J := Finset.max'_mem J ⟨0, h0J⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk₀_mem
    obtain ⟨hk₀_lt, hk₀_div⟩ := hk₀_mem
    have hk₀_ndiv : ¬ ((ZMod.cast (x₁ - x₂) : ZMod (p ^ (k₀ + 1))) = 0 ∧
        (ZMod.cast (y₁ - y₂) : ZMod (p ^ (k₀ + 1))) = 0) := by
      intro hsucc
      by_cases heq : k₀ + 1 = N
      · apply hnotzero
        have hdvd1 : p ^ (k₀ + 1) ∣ (x₁ - x₂).val :=
          (zmod_cast_eq_zero_iff_dvd (by omega) (x₁ - x₂)).mp hsucc.1
        have hdvd2 : p ^ (k₀ + 1) ∣ (y₁ - y₂).val :=
          (zmod_cast_eq_zero_iff_dvd (by omega) (y₁ - y₂)).mp hsucc.2
        rw [heq] at hdvd1 hdvd2
        have h1 : x₁ - x₂ = 0 := by
          rw [← ZMod.natCast_zmod_val (x₁ - x₂), ZMod.natCast_eq_zero_iff]
          exact hdvd1
        have h2 : y₁ - y₂ = 0 := by
          rw [← ZMod.natCast_zmod_val (y₁ - y₂), ZMod.natCast_eq_zero_iff]
          exact hdvd2
        exact ⟨h1, h2⟩
      · have hlt' : k₀ + 1 < N := by omega
        have hmem' : k₀ + 1 ∈ J := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt', hsucc⟩
        have hle' : k₀ + 1 ≤ k₀ := Finset.le_max' J (k₀ + 1) hmem'
        omega
    have hfib : (fiberCard p N (x₁ - x₂) (y₁ - y₂) : ℝ) ≤ (p : ℝ) ^ k₀ := by
      exact_mod_cast fiberCard_le_pow_of_min_val hp hk₀_lt (x₁ - x₂) (y₁ - y₂) hk₀_div hk₀_ndiv
    have hcast_eq : (ZMod.cast x₁ : ZMod (p ^ k₀)) = ZMod.cast x₂ ∧
        (ZMod.cast y₁ : ZMod (p ^ k₀)) = ZMod.cast y₂ := by
      constructor
      · have h := hk₀_div.1
        rw [zmod_cast_eq_castHom (le_of_lt hk₀_lt), map_sub,
          ← zmod_cast_eq_castHom (le_of_lt hk₀_lt), ← zmod_cast_eq_castHom (le_of_lt hk₀_lt),
          sub_eq_zero] at h
        exact h
      · have h := hk₀_div.2
        rw [zmod_cast_eq_castHom (le_of_lt hk₀_lt), map_sub,
          ← zmod_cast_eq_castHom (le_of_lt hk₀_lt), ← zmod_cast_eq_castHom (le_of_lt hk₀_lt),
          sub_eq_zero] at h
        exact h
    refine le_trans hfib ?_
    have hterm : (p : ℝ) ^ k₀ =
        (if (ZMod.cast x₁ : ZMod (p ^ k₀)) = ZMod.cast x₂ ∧
            (ZMod.cast y₁ : ZMod (p ^ k₀)) = ZMod.cast y₂
         then (p : ℝ) ^ k₀ else 0) := by
      simp [hcast_eq]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun k => if (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ ∧
          (ZMod.cast y₁ : ZMod (p ^ k)) = ZMod.cast y₂ then (p : ℝ) ^ k else 0)
      (fun k _ => by split_ifs <;> positivity)
      (Finset.mem_range.mpr hk₀_lt)

private lemma sum_addConv_mulPush_sq {p N : ℕ} [NeZero p]
    (μ_A μ_B : ZMod (p ^ N) → ℝ) :
    ∑ θ : (ZMod (p ^ N))ˣ, ∑ z : ZMod (p ^ N), (odomAddConv μ_A (mulPush θ.val μ_B) z) ^ 2 =
      ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
        (fiberCard p N (x₁ - x₂) (y₁ - y₂) : ℝ) * (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) := by
  have hinner : ∀ θ : (ZMod (p ^ N))ˣ,
      ∑ z : ZMod (p ^ N), (odomAddConv μ_A (mulPush θ.val μ_B) z) ^ 2 =
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
          if (x₁ - x₂) + θ.val * (y₁ - y₂) = 0 then μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂ else 0 := by
    intro θ
    have hsq : ∀ z : ZMod (p ^ N),
        (odomAddConv μ_A (mulPush θ.val μ_B) z) ^ 2 =
          ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
            if x₁ + θ.val * y₁ = z ∧ x₂ + θ.val * y₂ = z
            then μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂ else 0 := by
      intro z
      rw [sq, addConv_mulPush_eq_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases h1 : x₁ + θ.val * y₁ = z <;> by_cases h2 : x₂ + θ.val * y₂ = z <;>
        simp [h1, h2]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hiff : (x₁ - x₂) + θ.val * (y₁ - y₂) = 0 ↔ x₁ + θ.val * y₁ = x₂ + θ.val * y₂ := by
      constructor <;> intro h
      · have : (x₁ + θ.val * y₁) - (x₂ + θ.val * y₂) = 0 := by
          calc (x₁ + θ.val * y₁) - (x₂ + θ.val * y₂) = (x₁ - x₂) + θ.val * (y₁ - y₂) := by ring
            _ = 0 := h
        exact sub_eq_zero.mp this
      · calc (x₁ - x₂) + θ.val * (y₁ - y₂) = (x₁ + θ.val * y₁) - (x₂ + θ.val * y₂) := by ring
          _ = 0 := sub_eq_zero.mpr h
    have hcollapse :
        ∑ z : ZMod (p ^ N),
          (if x₁ + θ.val * y₁ = z ∧ x₂ + θ.val * y₂ = z
           then μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂ else 0) =
        if x₁ + θ.val * y₁ = x₂ + θ.val * y₂ then μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂ else 0 := by
      rw [Finset.sum_eq_single (x₁ + θ.val * y₁)]
      · by_cases h : x₁ + θ.val * y₁ = x₂ + θ.val * y₂
        · simp [h]
        · simp [h, Ne.symm h]
      · intro z _ hz
        simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    by_cases h : (x₁ - x₂) + θ.val * (y₁ - y₂) = 0
    · simp [h, hiff.mp h]
    · simp [h, show x₁ + θ.val * y₁ ≠ x₂ + θ.val * y₂ from fun h' => h (hiff.mpr h')]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  unfold fiberCard
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private lemma sum_proj_sq_eq {p N : ℕ} [NeZero p] (k : ℕ) (μ : ZMod (p ^ N) → ℝ) :
    ∑ u : ZMod (p ^ k), (proj k μ u) ^ 2 =
      ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N),
        if (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ then μ x₁ * μ x₂ else 0 := by
  have hsq : ∀ u : ZMod (p ^ k),
      (proj k μ u) ^ 2 =
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N),
          if (ZMod.cast x₁ : ZMod (p ^ k)) = u ∧ (ZMod.cast x₂ : ZMod (p ^ k)) = u
          then μ x₁ * μ x₂ else 0 := by
    intro u
    rw [sq, proj]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases h1 : (ZMod.cast x₁ : ZMod (p ^ k)) = u <;>
      by_cases h2 : (ZMod.cast x₂ : ZMod (p ^ k)) = u <;> simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_eq_single (ZMod.cast x₁ : ZMod (p ^ k))]
  · by_cases h : (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂
    · simp [h]
    · simp [h, Ne.symm h]
  · intro u _ hu
    simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact finite-scale ultrametric Marstrand `L^2`-energy integral inequality (Theorem B2(b)(i)):
for any prime `p`, `N ≥ 1`, and nonnegative distributions `μ_A, μ_B : ZMod (p ^ N) → ℝ`,
the average `L^2` collision energy of `μ_A * (θ_* μ_B)` over `θ ∈ (ZMod (p ^ N))ˣ` is bounded
by the diagonal `L^2` product plus `(p / (p - 1)) * p ^ (-N)` times the multiscale projected
`L^2` energy sum over `k ∈ Finset.range N`. -/
theorem finite_zmod_marstrand_l2_integral {p N : ℕ} (hp : p.Prime) [NeZero p] (hN : 1 ≤ N)
    (μ_A μ_B : ZMod (p ^ N) → ℝ)
    (hμA : ∀ x, 0 ≤ μ_A x) (hμB : ∀ y, 0 ≤ μ_B y) :
    (1 / (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1))) *
      ∑ θ : (ZMod (p ^ N))ˣ, ∑ z : ZMod (p ^ N),
        (odomAddConv μ_A (mulPush θ.val μ_B) z) ^ 2 ≤
    (∑ x : ZMod (p ^ N), (μ_A x) ^ 2) * (∑ y : ZMod (p ^ N), (μ_B y) ^ 2) +
    ((p : ℝ) / ((p : ℝ) - 1)) * (1 / (p : ℝ) ^ N) *
      ∑ k ∈ Finset.range N, (p : ℝ) ^ k *
        (∑ x : ZMod (p ^ k), (proj k μ_A x) ^ 2) *
        (∑ y : ZMod (p ^ k), (proj k μ_B y) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) := by positivity
  have hsum_le :
      ∑ θ : (ZMod (p ^ N))ˣ, ∑ z : ZMod (p ^ N), (odomAddConv μ_A (mulPush θ.val μ_B) z) ^ 2 ≤
      (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1)) *
        ((∑ x : ZMod (p ^ N), (μ_A x) ^ 2) * (∑ y : ZMod (p ^ N), (μ_B y) ^ 2)) +
      ∑ k ∈ Finset.range N, (p : ℝ) ^ k *
        (∑ x : ZMod (p ^ k), (proj k μ_A x) ^ 2) *
        (∑ y : ZMod (p ^ k), (proj k μ_B y) ^ 2) := by
    rw [sum_addConv_mulPush_sq]
    have hpt :
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
          (fiberCard p N (x₁ - x₂) (y₁ - y₂) : ℝ) * (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) ≤
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
          ((if x₁ = x₂ ∧ y₁ = y₂ then ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) else 0) +
           ∑ k ∈ Finset.range N,
             if (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ ∧
                (ZMod.cast y₁ : ZMod (p ^ k)) = ZMod.cast y₂
             then (p : ℝ) ^ k else 0) * (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) := by
      refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
        Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => ?_
      have hw : 0 ≤ μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hμA x₁) (hμA x₂)) (hμB y₁)) (hμB y₂)
      exact mul_le_mul_of_nonneg_right (fiberCard_le_diag_add_sum_range hp hN x₁ x₂ y₁ y₂) hw
    refine le_trans hpt ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hdiag_eq :
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
          (if x₁ = x₂ ∧ y₁ = y₂ then ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) else 0) *
            (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) =
        (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1)) *
          ((∑ x : ZMod (p ^ N), (μ_A x) ^ 2) * (∑ y : ZMod (p ^ N), (μ_B y) ^ 2)) := by
      have hterm : ∀ x₁ : ZMod (p ^ N),
          ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
            (if x₁ = x₂ ∧ y₁ = y₂ then ((p : ℝ) - 1) * (p : ℝ) ^ (N - 1) else 0) *
              (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) =
          (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1)) * (μ_A x₁) ^ 2 *
            (∑ y₁ : ZMod (p ^ N), (μ_B y₁) ^ 2) := by
        intro x₁
        rw [Finset.sum_eq_single x₁]
        · simp only [true_and]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single y₁]
          · simp only [↓reduceIte]; ring
          · intro y₂ _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂ _ hx
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have htail_eq :
        ∑ x₁ : ZMod (p ^ N), ∑ x₂ : ZMod (p ^ N), ∑ y₁ : ZMod (p ^ N), ∑ y₂ : ZMod (p ^ N),
          (∑ k ∈ Finset.range N,
            if (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ ∧
               (ZMod.cast y₁ : ZMod (p ^ k)) = ZMod.cast y₂
            then (p : ℝ) ^ k else 0) * (μ_A x₁ * μ_A x₂ * μ_B y₁ * μ_B y₂) =
        ∑ k ∈ Finset.range N, (p : ℝ) ^ k *
          (∑ x : ZMod (p ^ k), (proj k μ_A x) ^ 2) *
          (∑ y : ZMod (p ^ k), (proj k μ_B y) ^ 2) := by
      simp_rw [Finset.sum_mul]
      have hswap : ∀ (f : ZMod (p ^ N) → ZMod (p ^ N) → ZMod (p ^ N) → ZMod (p ^ N) → ℕ → ℝ),
          ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, ∑ k ∈ Finset.range N, f x₁ x₂ y₁ y₂ k =
          ∑ k ∈ Finset.range N, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, f x₁ x₂ y₁ y₂ k := by
        intro f
        trans (∑ x₁, ∑ x₂, ∑ y₁, ∑ k ∈ Finset.range N, ∑ y₂, f x₁ x₂ y₁ y₂ k)
        · exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
            Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
        trans (∑ x₁, ∑ x₂, ∑ k ∈ Finset.range N, ∑ y₁, ∑ y₂, f x₁ x₂ y₁ y₂ k)
        · exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
        trans (∑ x₁, ∑ k ∈ Finset.range N, ∑ x₂, ∑ y₁, ∑ y₂, f x₁ x₂ y₁ y₂ k)
        · exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_proj_sq_eq k μ_A, sum_proj_sq_eq k μ_B]
      symm
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases hx : (ZMod.cast x₁ : ZMod (p ^ k)) = ZMod.cast x₂ <;>
        by_cases hy : (ZMod.cast y₁ : ZMod (p ^ k)) = ZMod.cast y₂ <;>
        simp [hx, hy, mul_assoc]
    rw [hdiag_eq, htail_eq]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (le_of_lt hden_pos))
  refine le_trans hmul_le ?_
  rw [mul_add]
  have h1 : (1 / (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1))) *
      ((((p : ℝ) - 1) * (p : ℝ) ^ (N - 1)) *
        ((∑ x : ZMod (p ^ N), (μ_A x) ^ 2) * (∑ y : ZMod (p ^ N), (μ_B y) ^ 2))) =
      (∑ x : ZMod (p ^ N), (μ_A x) ^ 2) * (∑ y : ZMod (p ^ N), (μ_B y) ^ 2) := by
    field_simp [ne_of_gt hden_pos]
  have h2 : (1 / (((p : ℝ) - 1) * (p : ℝ) ^ (N - 1))) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 / (p : ℝ) ^ N) := by
    have hpow : (p : ℝ) ^ N = (p : ℝ) * (p : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
  rw [h1, h2]

/-! ## Section 4: Finite-Scale `L^q`-Norm to Furstenberg Slicing Cardinality Bound -/

/-- The finite-scale Furstenberg slice `{a ∈ A_N | ∃ b ∈ B_N, a = θ * b + x}` in `ZMod (p ^ N)`. -/
def furstenbergSlice {p N : ℕ} [NeZero (p ^ N)]
    (A_N B_N : Finset (ZMod (p ^ N))) (θ : (ZMod (p ^ N))ˣ) (x : ZMod (p ^ N)) :
    Finset (ZMod (p ^ N)) :=
  A_N.filter (fun a => ∃ b ∈ B_N, a = θ.val * b + x)

/-- Pointwise mass lower bound on the additive convolution at `x` from the Furstenberg slice
cardinality, and the resulting `L^q` energy lower bound (Theorem B3, `q → ∞` slicing step). -/
theorem lq_norm_to_slice_card_bound {p N : ℕ} [NeZero (p ^ N)]
    (A_N B_N : Finset (ZMod (p ^ N)))
    (μ_A μ_B : ZMod (p ^ N) → ℝ)
    (hμA : ∀ a, 0 ≤ μ_A a) (hμB : ∀ b, 0 ≤ μ_B b)
    {c_A c_B : ℝ} (hcA_pos : 0 < c_A) (hcB_pos : 0 < c_B)
    (hcA : ∀ a ∈ A_N, c_A ≤ μ_A a) (hcB : ∀ b ∈ B_N, c_B ≤ μ_B b)
    (θ : (ZMod (p ^ N))ˣ) (x : ZMod (p ^ N)) {q : ℝ} (hq : 1 < q) :
    ((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B ≤
        odomAddConv μ_A (mulPush (-θ.val) μ_B) x ∧
      (((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B) ^ q ≤
        ∑ z : ZMod (p ^ N), (odomAddConv μ_A (mulPush (-θ.val) μ_B) z) ^ q := by
  have hpoint :
      ((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B ≤
        odomAddConv μ_A (mulPush (-θ.val) μ_B) x := by
    rw [addConv_mulPush_eq_sum]
    have hcard :
        ((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B =
          ∑ _a ∈ furstenbergSlice A_N B_N θ x, (c_A * c_B) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hcard]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun a => Finset.sum_nonneg fun b _ => ?_)
    · rw [furstenbergSlice, Finset.mem_filter] at ha
      obtain ⟨haA, b, hbB, hab⟩ := ha
      have heq : a + (-θ.val) * b = x := by
        rw [hab]; ring
      have hterm : c_A * c_B ≤ (if a + (-θ.val) * b = x then μ_A a * μ_B b else 0) := by
        simp only [heq, ↓reduceIte]
        exact mul_le_mul (hcA a haA) (hcB b hbB) (le_of_lt hcB_pos) (hμA a)
      refine le_trans hterm ?_
      exact Finset.single_le_sum (f := fun w => if a + (-θ.val) * w = x then μ_A a * μ_B w else 0)
        (fun w _ => by split_ifs; exact mul_nonneg (hμA a) (hμB w); exact le_rfl)
        (Finset.mem_univ b)
    · split_ifs
      · exact mul_nonneg (hμA a) (hμB b)
      · exact le_rfl
  have hnonneg : 0 ≤ ((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B := by
    positivity
  have hq0 : 0 ≤ q := by linarith
  have hpow :
      (((furstenbergSlice A_N B_N θ x).card : ℝ) * c_A * c_B) ^ q ≤
        (odomAddConv μ_A (mulPush (-θ.val) μ_B) x) ^ q :=
    Real.rpow_le_rpow hnonneg hpoint hq0
  have hsum :
      (odomAddConv μ_A (mulPush (-θ.val) μ_B) x) ^ q ≤
        ∑ z : ZMod (p ^ N), (odomAddConv μ_A (mulPush (-θ.val) μ_B) z) ^ q := by
    refine Finset.single_le_sum
      (f := fun z => (odomAddConv μ_A (mulPush (-θ.val) μ_B) z) ^ q)
      (fun z _ => Real.rpow_nonneg (addConv_mulPush_nonneg (-θ.val) hμA hμB z) q)
      (Finset.mem_univ x)
  exact ⟨hpoint, le_trans hpow hsum⟩

end LocalFieldLqSlicing
