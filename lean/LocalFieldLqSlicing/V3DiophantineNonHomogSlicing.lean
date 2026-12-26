module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

namespace LocalFieldLqSlicing

/-!
# V3 Diophantine Non-Homogeneous Slicing & Interleaved-Liouville Obstruction

This module formalizes three standalone ultrametric and `p`-adic Diophantine engines:
1. `finite_horizon_ultrametric_ball_pigeonhole`: finite-horizon pigeonhole bound for separated
   points landing in at most `M` ultrametric balls of radius `R` per vertex class `v ∈ V`.
2. `universal_rank2_subseq_padic_diophantine_noncollinear` and
   `universal_rank2_subseq_padic_diophantine_collinear`: exact rank-2 subsequence `p`-adic
   Diophantine repulsion directly in Mathlib's `ℤ_[p]` (`PadicInt p`).
3. `rank3_interleaved_liouville_breaks_poly_bound`: exact rank-3 interleaved-Liouville
   combinatorial recurrence bound breaking polynomial Diophantine bounds at every scale `S ≥ p ^ 3`.
-/

/-! ## Part 1: Equal-Type Moran Suffix Invariance & Ultrametric Ball Pigeonhole -/

/-- Auxiliary ring cancellation helper for equal-type Moran affine branch differences. -/
private theorem equal_type_moran_suffix_diff_invariant
    {R : Type*} [CommRing R] (lam b₁ b₂ s : R) :
    (lam * s + b₁) - (lam * s + b₂) = b₁ - b₂ := by
  ring

/-- Auxiliary two-level specialization of `equal_type_moran_suffix_diff_invariant`. -/
private theorem equal_type_moran_suffix_diff_invariant_affine
    {R : Type*} [CommRing R] (lam b₁ b₂ mu c : R) :
    (lam * (mu * 0 + c) + b₁) - (lam * (mu * 0 + c) + b₂) =
      (lam * 0 + b₁) - (lam * 0 + b₂) := by
  ring

section UltrametricPigeonhole
open Classical

/-- Finite-horizon ultrametric ball pigeonhole: if indices `j : Fin N` sharing the same class
`d j : V` have strictly `R`-separated values `u j`, then at most `Fintype.card V * M` indices
can fall within distance `≤ R` of some center `centers (d j) i` (`i : Fin M`). -/
theorem finite_horizon_ultrametric_ball_pigeonhole
    {N M : ℕ} {V X : Type*} [Fintype V] [DecidableEq V]
    (dist : X → X → ℝ)
    (h_symm : ∀ x y, dist x y = dist y x)
    (h_ultra : ∀ x y z, dist x z ≤ max (dist x y) (dist y z))
    (R : ℝ) (d : Fin N → V) (u : Fin N → X)
    (h_sep : ∀ s s' : Fin N, s ≠ s' → d s = d s' → R < dist (u s) (u s'))
    (centers : V → Fin M → X) :
    ((Finset.univ : Finset (Fin N)).filter
      (fun j => ∃ i : Fin M, dist (u j) (centers (d j) i) ≤ R)).card ≤
      Fintype.card V * M := by
  let S : Finset (Fin N) :=
    (Finset.univ : Finset (Fin N)).filter
      (fun j => ∃ i : Fin M, dist (u j) (centers (d j) i) ≤ R)
  change S.card ≤ Fintype.card V * M
  let f : {j : Fin N // j ∈ S} → V × Fin M := fun j =>
    (d j.1, Classical.choose (Finset.mem_filter.mp j.2).2)
  have hf : Function.Injective f := by
    intro j₁ j₂ hEq
    have hd : d j₁.1 = d j₂.1 := congrArg Prod.fst hEq
    set i₁ : Fin M := Classical.choose (Finset.mem_filter.mp j₁.2).2
    set i₂ : Fin M := Classical.choose (Finset.mem_filter.mp j₂.2).2
    have hi : i₁ = i₂ := congrArg Prod.snd hEq
    have h₁ : dist (u j₁.1) (centers (d j₁.1) i₁) ≤ R :=
      Classical.choose_spec (Finset.mem_filter.mp j₁.2).2
    have h₂ : dist (u j₂.1) (centers (d j₂.1) i₂) ≤ R :=
      Classical.choose_spec (Finset.mem_filter.mp j₂.2).2
    have h₂' : dist (centers (d j₁.1) i₁) (u j₂.1) ≤ R := by
      rw [h_symm, hd, hi]
      exact h₂
    have hle : dist (u j₁.1) (u j₂.1) ≤ R :=
      le_trans (h_ultra _ _ _) (max_le h₁ h₂')
    by_contra hne
    have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
    exact not_lt_of_ge hle (h_sep j₁.1 j₂.1 hne' hd)
  have hcard : Fintype.card {j : Fin N // j ∈ S} ≤ Fintype.card (V × Fin M) :=
    Fintype.card_le_of_injective f hf
  simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

end UltrametricPigeonhole

/-! ## Part 2: Universal Rank-2 Subsequence `p`-adic Diophantine Repulsion in `ℤ_[p]` -/

private lemma nat_pow_dvd_natAbs_of_padicInt_dvd
    {p : ℕ} [Fact p.Prime] {k : ℕ} {z : ℤ}
    (h : ((p : ℤ_[p]) ^ k) ∣ (z : ℤ_[p])) :
    p ^ k ∣ z.natAbs := by
  have hmem : (z : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
    Ideal.mem_span_singleton.mpr h
  rw [← PadicInt.ker_toZModPow] at hmem
  rw [RingHom.mem_ker, map_intCast] at hmem
  have hzdvd : ((p ^ k : ℕ) : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ k)).mp hmem
  exact Int.natCast_dvd.mp hzdvd

private lemma int_factor_prime_pow
    {p : ℕ} (hp : p.Prime) :
    ∀ (N : ℕ) (t : ℤ), t ≠ 0 → t.natAbs ≤ N →
      ∃ (v : ℕ) (u : ℤ), t = ((p : ℤ) ^ v) * u ∧ ¬ ((p : ℤ) ∣ u) ∧ p ^ v ≤ t.natAbs := by
  intro N
  induction N with
  | zero =>
    intro t ht hle
    have h0 : t.natAbs = 0 := Nat.eq_zero_of_le_zero hle
    exact absurd (Int.natAbs_eq_zero.mp h0) ht
  | succ N ih =>
    intro t ht hle
    by_cases hdiv : (p : ℤ) ∣ t
    · obtain ⟨t', rfl⟩ := hdiv
      have ht' : t' ≠ 0 := right_ne_zero_of_mul ht
      have hnat : ((p : ℤ) * t').natAbs = p * t'.natAbs := by
        simp [Int.natAbs_mul]
      have ht'_lt : t'.natAbs < ((p : ℤ) * t').natAbs := by
        rw [hnat]
        have hpos : 0 < t'.natAbs := Int.natAbs_pos.mpr ht'
        nlinarith [hp.two_le]
      have ht'_le : t'.natAbs ≤ N := by omega
      obtain ⟨v, u, hu_eq, hu_ndvd, hv_le⟩ := ih t' ht' ht'_le
      refine ⟨v + 1, u, ?_, hu_ndvd, ?_⟩
      · rw [hu_eq, pow_succ]
        ring
      · rw [hnat, pow_succ']
        exact Nat.mul_le_mul_left p hv_le
    · refine ⟨0, t, by simp, hdiv, ?_⟩
      rw [pow_zero]
      exact Int.natAbs_pos.mpr ht

/-- Rank-2 subsequence `p`-adic Diophantine repulsion (non-collinear case) directly in `ℤ_[p]`:
if `(n_k, m_k)` approximates `α : ℤ_[p]` to precision `p ^ L_k` with `Q_k ^ 6 ≤ p ^ L_k`, then
every non-collinear pair `(n, m)` of height `≤ T_k` (`T_k ^ 3 ≤ p ^ L_k`) cannot approximate `α`
to precision `p ^ (L_k / 2 + 1)`. -/
theorem universal_rank2_subseq_padic_diophantine_noncollinear
    {p : ℕ} [Fact p.Prime]
    (α : ℤ_[p]) (n_k m_k n m : ℤ) (L_k Q_k T_k : ℕ)
    (hL : 0 < L_k)
    (hQ : n_k.natAbs + m_k.natAbs ≤ Q_k)
    (hT : n.natAbs + m.natAbs ≤ T_k)
    (hQ_pow : Q_k ^ 6 ≤ p ^ L_k)
    (hT_pow : T_k ^ 3 ≤ p ^ L_k)
    (happrox : ((p : ℤ_[p]) ^ L_k) ∣ ((n_k : ℤ_[p]) - (m_k : ℤ_[p]) * α))
    (hdet : n * m_k - m * n_k ≠ 0) :
    ¬ (((p : ℤ_[p]) ^ (L_k / 2 + 1)) ∣ ((n : ℤ_[p]) - (m : ℤ_[p]) * α)) := by
  intro hbad
  have hp : p.Prime := Fact.out
  set Δ : ℤ := n * m_k - m * n_k
  have hle_exp : L_k / 2 + 1 ≤ L_k := by omega
  have happrox' : ((p : ℤ_[p]) ^ (L_k / 2 + 1)) ∣ ((n_k : ℤ_[p]) - (m_k : ℤ_[p]) * α) :=
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle_exp) happrox
  have hΔ_eq : (Δ : ℤ_[p]) =
      (m_k : ℤ_[p]) * ((n : ℤ_[p]) - (m : ℤ_[p]) * α) -
      (m : ℤ_[p]) * ((n_k : ℤ_[p]) - (m_k : ℤ_[p]) * α) := by
    simp only [Δ]
    push_cast
    ring
  have hΔ_dvd_padic : ((p : ℤ_[p]) ^ (L_k / 2 + 1)) ∣ (Δ : ℤ_[p]) := by
    rw [hΔ_eq]
    exact dvd_sub (dvd_mul_of_dvd_right hbad _) (dvd_mul_of_dvd_right happrox' _)
  have hΔ_dvd_nat : p ^ (L_k / 2 + 1) ∣ Δ.natAbs :=
    nat_pow_dvd_natAbs_of_padicInt_dvd hΔ_dvd_padic
  have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hdet
  have hlow : p ^ (L_k / 2 + 1) ≤ Δ.natAbs := Nat.le_of_dvd hΔ_pos hΔ_dvd_nat
  have hΔ_upper : Δ.natAbs ≤ T_k * Q_k := by
    have hsub : Δ.natAbs ≤ n.natAbs * m_k.natAbs + m.natAbs * n_k.natAbs := by
      calc Δ.natAbs
          = (n * m_k + -(m * n_k)).natAbs := by simp only [Δ, sub_eq_add_neg]
        _ ≤ (n * m_k).natAbs + (-(m * n_k)).natAbs := Int.natAbs_add_le _ _
        _ = n.natAbs * m_k.natAbs + m.natAbs * n_k.natAbs := by simp [Int.natAbs_mul]
    have hprod : n.natAbs * m_k.natAbs + m.natAbs * n_k.natAbs ≤
        (n.natAbs + m.natAbs) * (n_k.natAbs + m_k.natAbs) := by
      calc n.natAbs * m_k.natAbs + m.natAbs * n_k.natAbs
          ≤ n.natAbs * m_k.natAbs + m.natAbs * n_k.natAbs +
              (n.natAbs * n_k.natAbs + m.natAbs * m_k.natAbs) := Nat.le_add_right _ _
        _ = (n.natAbs + m.natAbs) * (n_k.natAbs + m_k.natAbs) := by ring
    exact le_trans (le_trans hsub hprod) (Nat.mul_le_mul hT hQ)
  have hpow_le : p ^ ((L_k / 2 + 1) * 6) ≤ p ^ (3 * L_k) := by
    calc p ^ ((L_k / 2 + 1) * 6)
        = (p ^ (L_k / 2 + 1)) ^ 6 := by rw [pow_mul]
      _ ≤ Δ.natAbs ^ 6 := Nat.pow_le_pow_left hlow 6
      _ ≤ (T_k * Q_k) ^ 6 := Nat.pow_le_pow_left hΔ_upper 6
      _ = (T_k ^ 3) ^ 2 * Q_k ^ 6 := by ring
      _ ≤ (p ^ L_k) ^ 2 * p ^ L_k :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hT_pow 2) hQ_pow
      _ = p ^ (3 * L_k) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  have hpow_lt : p ^ (3 * L_k) < p ^ ((L_k / 2 + 1) * 6) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact not_lt_of_ge hpow_le hpow_lt

/-- Rank-2 subsequence `p`-adic Diophantine repulsion (collinear case) directly in `ℤ_[p]`:
if `(n_k, m_k)` is primitive and does not approximate `α : ℤ_[p]` beyond precision `p ^ L_k`,
then every nonzero collinear pair `(n, m)` of height `≤ T_k` cannot approximate `α` to
precision `p ^ (L_k + Nat.log p T_k + 1)`. -/
theorem universal_rank2_subseq_padic_diophantine_collinear
    {p : ℕ} [Fact p.Prime]
    (α : ℤ_[p]) (n_k m_k n m : ℤ) (L_k T_k : ℕ)
    (hprim : Int.gcd n_k m_k = 1)
    (hne : n ≠ 0 ∨ m ≠ 0)
    (hT : n.natAbs + m.natAbs ≤ T_k)
    (hcol : n * m_k - m * n_k = 0)
    (hexact : ¬ (((p : ℤ_[p]) ^ (L_k + 1)) ∣ ((n_k : ℤ_[p]) - (m_k : ℤ_[p]) * α))) :
    ¬ (((p : ℤ_[p]) ^ (L_k + Nat.log p T_k + 1)) ∣ ((n : ℤ_[p]) - (m : ℤ_[p]) * α)) := by
  intro hbad
  have hp : p.Prime := Fact.out
  -- Express `(n, m) = t • (n_k, m_k)` via Bezout's identity.
  have hbez : (1 : ℤ) = n_k * Int.gcdA n_k m_k + m_k * Int.gcdB n_k m_k := by
    have h := Int.gcd_eq_gcd_ab n_k m_k
    rw [hprim] at h
    simpa using h
  set t : ℤ := n * Int.gcdA n_k m_k + m * Int.gcdB n_k m_k
  have hn_eq : n = t * n_k := by
    have hmul : m * n_k = n * m_k := by linarith
    calc n = n * 1 := (mul_one n).symm
      _ = n * (n_k * Int.gcdA n_k m_k + m_k * Int.gcdB n_k m_k) := by rw [← hbez]
      _ = n * Int.gcdA n_k m_k * n_k + (n * m_k) * Int.gcdB n_k m_k := by ring
      _ = n * Int.gcdA n_k m_k * n_k + (m * n_k) * Int.gcdB n_k m_k := by rw [hmul]
      _ = t * n_k := by simp only [t]; ring
  have hm_eq : m = t * m_k := by
    have hmul : n * m_k = m * n_k := by linarith
    calc m = m * 1 := (mul_one m).symm
      _ = m * (n_k * Int.gcdA n_k m_k + m_k * Int.gcdB n_k m_k) := by rw [← hbez]
      _ = (m * n_k) * Int.gcdA n_k m_k + m * Int.gcdB n_k m_k * m_k := by ring
      _ = (n * m_k) * Int.gcdA n_k m_k + m * Int.gcdB n_k m_k * m_k := by rw [← hmul]
      _ = t * m_k := by simp only [t]; ring
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul] at hn_eq hm_eq
    rcases hne with h | h
    · exact h hn_eq
    · exact h hm_eq
  have hnk_mk_pos : 1 ≤ n_k.natAbs + m_k.natAbs := by
    by_contra hlt
    have h0 : n_k.natAbs = 0 ∧ m_k.natAbs = 0 := by omega
    have hnk0 : n_k = 0 := Int.natAbs_eq_zero.mp h0.1
    have hmk0 : m_k = 0 := Int.natAbs_eq_zero.mp h0.2
    rw [hnk0, hmk0] at hprim
    norm_num at hprim
  have ht_le : t.natAbs ≤ T_k := by
    have hsum : n.natAbs + m.natAbs = t.natAbs * (n_k.natAbs + m_k.natAbs) := by
      rw [hn_eq, hm_eq, Int.natAbs_mul, Int.natAbs_mul, mul_add]
    calc t.natAbs = t.natAbs * 1 := (mul_one _).symm
      _ ≤ t.natAbs * (n_k.natAbs + m_k.natAbs) := Nat.mul_le_mul_left _ hnk_mk_pos
      _ = n.natAbs + m.natAbs := hsum.symm
      _ ≤ T_k := hT
  -- Factor `t = p ^ v * u` with `¬ p ∣ u` and `v ≤ Nat.log p T_k`.
  obtain ⟨v, u, ht_fac, hu_ndvd, hv_le_nat⟩ := int_factor_prime_pow hp t.natAbs t ht_ne le_rfl
  have hv_le_log : v ≤ Nat.log p T_k := by
    have hlt : p ^ v < p ^ (Nat.log p T_k + 1) :=
      lt_of_le_of_lt (le_trans hv_le_nat ht_le) (Nat.lt_pow_succ_log_self hp.one_lt T_k)
    have hv_lt : v < Nat.log p T_k + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    omega
  -- Cancel `(p : ℤ_[p]) ^ v` and then invert `(u : ℤ_[p])` modulo `(p : ℤ_[p]) ^ (L_k + 1)`.
  set z : ℤ_[p] := (n_k : ℤ_[p]) - (m_k : ℤ_[p]) * α
  have hbad_fac : ((p : ℤ_[p]) ^ v) * ((p : ℤ_[p]) ^ (L_k + 1)) ∣
      ((p : ℤ_[p]) ^ v) * ((u : ℤ_[p]) * z) := by
    have hpow_dvd : ((p : ℤ_[p]) ^ v) * ((p : ℤ_[p]) ^ (L_k + 1)) ∣
        ((p : ℤ_[p]) ^ (L_k + Nat.log p T_k + 1)) := by
      rw [← pow_add]
      exact pow_dvd_pow (p : ℤ_[p]) (by omega)
    have hval_eq : (n : ℤ_[p]) - (m : ℤ_[p]) * α = ((p : ℤ_[p]) ^ v) * ((u : ℤ_[p]) * z) := by
      rw [hn_eq, hm_eq, ht_fac]
      simp only [z]
      push_cast
      ring
    rw [← hval_eq]
    exact dvd_trans hpow_dvd hbad
  have hpv_ne : ((p : ℤ_[p]) ^ v) ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hu_z_dvd : ((p : ℤ_[p]) ^ (L_k + 1)) ∣ (u : ℤ_[p]) * z :=
    (mul_dvd_mul_iff_left hpv_ne).mp hbad_fac
  have hcop : Nat.Coprime (p ^ (L_k + 1)) u.natAbs := by
    have hndvd_nat : ¬ p ∣ u.natAbs := fun h => hu_ndvd (Int.natCast_dvd.mpr h)
    exact (hp.coprime_iff_not_dvd.mpr hndvd_nat).pow_left (L_k + 1)
  have hgcd_u : Int.gcd ((p ^ (L_k + 1) : ℕ) : ℤ) u = 1 := by
    simpa [Int.gcd] using hcop.gcd_eq_one
  have hbez_u : (1 : ℤ) =
      ((p ^ (L_k + 1) : ℕ) : ℤ) * Int.gcdA ((p ^ (L_k + 1) : ℕ) : ℤ) u +
      u * Int.gcdB ((p ^ (L_k + 1) : ℕ) : ℤ) u := by
    have h := Int.gcd_eq_gcd_ab ((p ^ (L_k + 1) : ℕ) : ℤ) u
    rw [hgcd_u] at h
    simpa using h
  have hbez_padic : (1 : ℤ_[p]) =
      ((p : ℤ_[p]) ^ (L_k + 1)) * (Int.gcdA ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p]) +
      (u : ℤ_[p]) * (Int.gcdB ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p]) := by
    have h := congrArg (Int.cast (R := ℤ_[p])) hbez_u
    simpa using h
  have hz_eq : z =
      ((p : ℤ_[p]) ^ (L_k + 1)) * ((Int.gcdA ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p]) * z) +
      (Int.gcdB ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p]) * ((u : ℤ_[p]) * z) := by
    calc z = 1 * z := (one_mul z).symm
      _ = (((p : ℤ_[p]) ^ (L_k + 1)) * (Int.gcdA ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p]) +
          (u : ℤ_[p]) * (Int.gcdB ((p ^ (L_k + 1) : ℕ) : ℤ) u : ℤ_[p])) * z := by
            rw [← hbez_padic]
      _ = _ := by ring
  apply hexact
  rw [hz_eq]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hu_z_dvd _)

/-! ## Part 3: Rank-3 Interleaved-Liouville Polynomial Obstruction -/

/-- First interleaved-Liouville exponent sequence: `a_0 = 3`, `a_{k+1} = (a_k ^ 2) ^ 2`. -/
def rank3A : ℕ → ℕ
  | 0 => 3
  | k + 1 => (rank3A k ^ 2) ^ 2

/-- Second interleaved-Liouville exponent sequence: `b_k = a_k ^ 2`. -/
def rank3B (k : ℕ) : ℕ := rank3A k ^ 2

private lemma three_le_rank3A (k : ℕ) : 3 ≤ rank3A k := by
  induction k with
  | zero => simp [rank3A]
  | succ k ih =>
    simp only [rank3A]
    have hsq : 3 ≤ rank3A k ^ 2 := by nlinarith
    nlinarith

private lemma rank3A_step_lt (k : ℕ) : rank3A k + 1 ≤ rank3A (k + 1) := by
  have h3 := three_le_rank3A k
  simp only [rank3A]
  have hsq : rank3A k + 1 ≤ rank3A k ^ 2 := by nlinarith
  nlinarith

private lemma rank3B_step_lt (k : ℕ) : rank3B k + 1 ≤ rank3B (k + 1) := by
  have h3 := three_le_rank3A k
  have hlt : rank3A k < rank3A (k + 1) := by
    have := rank3A_step_lt k
    omega
  simp only [rank3B]
  nlinarith

private lemma rank3A_ge_add_three (k : ℕ) : k + 3 ≤ rank3A k := by
  induction k with
  | zero => simp [rank3A]
  | succ k ih =>
    have hstep := rank3A_step_lt k
    omega

private lemma geom_sum_pow_add_one_le
    {p : ℕ} (hp : 2 ≤ p) {e : ℕ → ℕ} (hstep : ∀ j, e j + 1 ≤ e (j + 1)) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, p ^ e j) + 1 ≤ p ^ e k := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact Nat.one_le_pow _ _ (by omega)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : (∑ j ∈ Finset.range k, p ^ e j) + p ^ e k + 1 ≤ 2 * p ^ e k := by omega
    have h2 : 2 * p ^ e k ≤ p * p ^ e k := Nat.mul_le_mul_right _ hp
    have h3 : p * p ^ e k = p ^ (e k + 1) := by rw [pow_succ']
    have h4 : p ^ (e k + 1) ≤ p ^ e (k + 1) := Nat.pow_le_pow_right (by omega) (hstep k)
    omega

/-- Rank-3 interleaved-Liouville universal obstruction: for every integer base `p ≥ 2` and
every scale `S ≥ p ^ 3`, there exists `k : ℕ` placing `S` in either `[p ^ a_k, p ^ b_k]` or
`[p ^ b_k, p ^ a_{k+1}]` such that the corresponding partial geometric sum plus `1` is at most
`2 * S` while `(Nat.log p S) ^ 2` is strictly below the next exponent (`a_{k+1}` or `b_{k+1}`). -/
theorem rank3_interleaved_liouville_breaks_poly_bound
    (p S : ℕ) (hp : 2 ≤ p) (hS : p ^ 3 ≤ S) :
    ∃ k : ℕ,
      ((p ^ rank3A k ≤ S ∧ S ≤ p ^ rank3B k) ∧
        (∑ j ∈ Finset.range (k + 1), p ^ rank3A j) + 1 ≤ 2 * S ∧
        (Nat.log p S) ^ 2 < rank3A (k + 1)) ∨
      ((p ^ rank3B k ≤ S ∧ S ≤ p ^ rank3A (k + 1)) ∧
        (∑ j ∈ Finset.range (k + 1), p ^ rank3B j) + 1 ≤ 2 * S ∧
        (Nat.log p S) ^ 2 < rank3B (k + 1)) := by
  have hp_pos : 0 < p := by omega
  have hS_ne : S ≠ 0 := by
    have hpow_pos : 0 < p ^ 3 := pow_pos hp_pos 3
    omega
  have hex : ∃ m : ℕ, S < p ^ rank3A m := by
    refine ⟨S, ?_⟩
    have h1 : S < 2 ^ S := Nat.lt_two_pow_self
    have h2 : 2 ^ S ≤ p ^ S := Nat.pow_le_pow_left hp S
    have h3 : p ^ S ≤ p ^ rank3A S :=
      Nat.pow_le_pow_right hp_pos (by have := rank3A_ge_add_three S; omega)
    omega
  set m₀ : ℕ := Nat.find hex
  have hm₀_spec : S < p ^ rank3A m₀ := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    rw [h0] at hm₀_spec
    simp only [rank3A] at hm₀_spec
    omega
  set k : ℕ := m₀ - 1
  have hm₀_eq : m₀ = k + 1 := by omega
  have hk_lt : k < m₀ := by omega
  have hAk_le : p ^ rank3A k ≤ S := by
    have hnot : ¬ S < p ^ rank3A k := Nat.find_min hex hk_lt
    omega
  have hS_lt_Asucc : S < p ^ rank3A (k + 1) := by
    rwa [← hm₀_eq]
  have hlog_lt : ∀ e : ℕ, S < p ^ e → Nat.log p S < e := by
    intro e hlt
    by_contra hge
    have hge' : e ≤ Nat.log p S := by omega
    have h1 : p ^ e ≤ p ^ Nat.log p S := Nat.pow_le_pow_right hp_pos hge'
    have h2 : p ^ Nat.log p S ≤ S := Nat.pow_log_le_self p hS_ne
    omega
  refine ⟨k, ?_⟩
  by_cases hltB : S < p ^ rank3B k
  · left
    have hsum : (∑ j ∈ Finset.range (k + 1), p ^ rank3A j) + 1 ≤ 2 * S := by
      rw [Finset.sum_range_succ]
      have hprev := geom_sum_pow_add_one_le hp rank3A_step_lt k
      omega
    have hlog : Nat.log p S < rank3B k := hlog_lt (rank3B k) hltB
    have hsq : (Nat.log p S) ^ 2 < rank3A (k + 1) := by
      have hA : rank3A (k + 1) = rank3B k ^ 2 := rfl
      rw [hA]
      nlinarith
    exact ⟨⟨hAk_le, le_of_lt hltB⟩, hsum, hsq⟩
  · right
    have hBk_le : p ^ rank3B k ≤ S := by omega
    have hsum : (∑ j ∈ Finset.range (k + 1), p ^ rank3B j) + 1 ≤ 2 * S := by
      rw [Finset.sum_range_succ]
      have hprev := geom_sum_pow_add_one_le hp rank3B_step_lt k
      omega
    have hlog : Nat.log p S < rank3A (k + 1) := hlog_lt (rank3A (k + 1)) hS_lt_Asucc
    have hsq : (Nat.log p S) ^ 2 < rank3B (k + 1) := by
      have hB : rank3B (k + 1) = rank3A (k + 1) ^ 2 := rfl
      rw [hB]
      nlinarith
    exact ⟨⟨hBk_le, le_of_lt hS_lt_Asucc⟩, hsum, hsq⟩

end LocalFieldLqSlicing
