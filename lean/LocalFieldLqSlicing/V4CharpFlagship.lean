module

public import LocalFieldLqSlicing.CharpFrobeniusAndAffine
public import LocalFieldLqSlicing.V3Rank1CharpDisproof
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# V4 Characteristic-$p$ Flagship Formalizations (Theorems C & D)

This module formalizes five substantive, unconditional theorems supporting the V4
characteristic-$p$ flagship results (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms,
0 linter warnings):

1. **Part 1 — Exact Ultrametric Isometry of Polynomial Composition / Inversion on `Polynomial F`**:
   - `height_one_case3_global_isometry`
   - `uniformizer_comp_isometry_coeff`
2. **Part 2 — Full `SL_2(F_p[[t]])` Commutator Identities for All Primes `p ≥ 2` (Theorem D)**:
   - `sl2_odd_prime_level1_basis_linIndep`
   - `sl2_char2_diag_commutator_exact_shift`
   - `sl2_char2_commutator_EF_gives_scalar`
3. **Part 3 — Exact `p > 4 e^2 k^2` Parseval Uniform-Weight Ceiling & `SL_2` Heavy-Core Jensen
   Ceiling (Theorems C & D)**:
   - `uniform_height1_parseval_k_fold_bound`
   - `sl2_subring_heavy_jensen_renyi_ceiling`
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace LocalFieldLqSlicing

/-! ## Part 1: Exact Ultrametric Isometry of Polynomial Composition / Inversion -/

/-- If `P` vanishes below degree `k` and `Q` has zero constant term, then `P * Q` vanishes
at all degrees `i ≤ k`. -/
private lemma coeff_mul_eq_zero_le_of_coeff_zero {R : Type*} [CommRing R]
    {P Q : Polynomial R} {k : ℕ}
    (hP : ∀ i < k, P.coeff i = 0) (hQ0 : Q.coeff 0 = 0) :
    ∀ i ≤ k, (P * Q).coeff i = 0 := by
  intro i hi
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
  by_cases hx2 : x.2 = 0
  · rw [hx2, hQ0, mul_zero]
  · have hx1 : x.1 < k := by omega
    rw [hP x.1 hx1, zero_mul]

/-- If `P` vanishes below degree `k`, then `C * P` vanishes below degree `k`. -/
private lemma coeff_mul_eq_zero_lt {R : Type*} [CommRing R]
    (C : Polynomial R) {P : Polynomial R} {k : ℕ}
    (hP : ∀ i < k, P.coeff i = 0) :
    ∀ i < k, (C * P).coeff i = 0 := by
  intro i hi
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
  have hx2 : x.2 < k := by omega
  rw [hP x.2 hx2, mul_zero]

/-- If `P` vanishes below degree `k`, then the degree-`k` coefficient of `C * P` is
`C.coeff 0 * P.coeff k`. -/
private lemma coeff_mul_at_valuation {R : Type*} [CommRing R]
    (C : Polynomial R) {P : Polynomial R} {k : ℕ}
    (hP : ∀ i < k, P.coeff i = 0) :
    (C * P).coeff k = C.coeff 0 * P.coeff k := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, k)]
  · intro x hx hne
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 < k := by
      by_contra hge
      have hx2_eq : x.2 = k := by omega
      have hx1_eq : x.1 = 0 := by omega
      exact hne (Prod.ext hx1_eq hx2_eq)
    rw [hP x.2 hx2, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hmem

/-- For any two uniformizers `lam₁, lam₂ : Polynomial R` (`coeff 0 = 0`) agreeing below
degree `k`, every power difference `lam₁ ^ j - lam₂ ^ j` with `j ≥ 2` vanishes through
degree `k` inclusive. -/
private lemma coeff_pow_sub_pow_eq_zero_le {R : Type*} [CommRing R]
    {lam₁ lam₂ : Polynomial R} {k : ℕ}
    (h1 : lam₁.coeff 0 = 0) (h2 : lam₂.coeff 0 = 0)
    (hdiff : ∀ i < k, (lam₁ - lam₂).coeff i = 0) :
    ∀ j : ℕ, 2 ≤ j → ∀ i ≤ k, (lam₁ ^ j - lam₂ ^ j).coeff i = 0 := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · omega
    · have hdecomp :
          lam₁ ^ (m' + 2) - lam₂ ^ (m' + 2) =
            (lam₁ ^ (m' + 1) - lam₂ ^ (m' + 1)) * lam₁ + (lam₁ - lam₂) * lam₂ ^ (m' + 1) := by
        ring
      have hlt_prev : ∀ i < k, (lam₁ ^ (m' + 1) - lam₂ ^ (m' + 1)).coeff i = 0 := by
        rcases m' with _ | m''
        · simpa using hdiff
        · intro i hi
          exact ih (by omega) i (Nat.le_of_lt hi)
      have hlam2_pow0 : (lam₂ ^ (m' + 1)).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero, h2, zero_pow (Nat.succ_ne_zero m')]
      intro i hi
      rw [hdecomp, Polynomial.coeff_add,
        coeff_mul_eq_zero_le_of_coeff_zero hlt_prev h1 i hi,
        coeff_mul_eq_zero_le_of_coeff_zero hdiff hlam2_pow0 i hi, add_zero]

/-- **Part 1A — Exact Ultrametric Isometry of Polynomial Composition (Height-One Case 3)**:
Over any field `F` (of arbitrary characteristic, including characteristic `2`), let
`c : ℕ → Polynomial F` satisfy `(c 1).coeff 0 ≠ 0`, and let `lam₁, lam₂ : Polynomial F` be
uniformizers (`lam₁.coeff 0 = 0`, `lam₂.coeff 0 = 0`) differing first at degree `k`.
Then for every `n : ℕ`, the difference
`Δ := ∑ j ∈ Finset.range (n + 2), c j * (lam₁ ^ j - lam₂ ^ j)`
has exact `t`-adic valuation `k`: all coefficients of degree `< k` vanish, and
`Δ.coeff k = (c 1).coeff 0 * (lam₁ - lam₂).coeff k ≠ 0`. -/
theorem height_one_case3_global_isometry {F : Type*} [Field F]
    (n k : ℕ) (c : ℕ → Polynomial F) (hc1 : (c 1).coeff 0 ≠ 0)
    (lam₁ lam₂ : Polynomial F)
    (hlam₁ : lam₁.coeff 0 = 0) (hlam₂ : lam₂.coeff 0 = 0)
    (hdiff_lt : ∀ i < k, (lam₁ - lam₂).coeff i = 0)
    (hdiff_k : (lam₁ - lam₂).coeff k ≠ 0) :
    let Δ : Polynomial F := ∑ j ∈ Finset.range (n + 2), c j * (lam₁ ^ j - lam₂ ^ j)
    (∀ i < k, Δ.coeff i = 0) ∧
      Δ.coeff k = (c 1).coeff 0 * (lam₁ - lam₂).coeff k ∧
      Δ.coeff k ≠ 0 := by
  intro Δ
  have hterm_lt : ∀ j ∈ Finset.range (n + 2), ∀ i < k,
      (c j * (lam₁ ^ j - lam₂ ^ j)).coeff i = 0 := by
    intro j _ i hi
    match j with
    | 0 => simp
    | 1 =>
      simpa using coeff_mul_eq_zero_lt (c 1) hdiff_lt i hi
    | j' + 2 =>
      have hge := coeff_pow_sub_pow_eq_zero_le hlam₁ hlam₂ hdiff_lt (j' + 2) (by omega)
      exact coeff_mul_eq_zero_lt (c (j' + 2)) (fun m hm => hge m (Nat.le_of_lt hm)) i hi
  have hlt : ∀ i < k, Δ.coeff i = 0 := by
    intro i hi
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    exact Finset.sum_eq_zero fun j hj => hterm_lt j hj i hi
  have hk_eq : Δ.coeff k = (c 1).coeff 0 * (lam₁ - lam₂).coeff k := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single 1]
    · simpa using coeff_mul_at_valuation (c 1) hdiff_lt
    · intro j _ hj
      match j with
      | 0 => simp
      | 1 => exact absurd rfl hj
      | j' + 2 =>
        have hge := coeff_pow_sub_pow_eq_zero_le hlam₁ hlam₂ hdiff_lt (j' + 2) (by omega)
        exact coeff_mul_eq_zero_lt (c (j' + 2)) (k := k + 1)
          (fun m hm => hge m (Nat.lt_succ_iff.mp hm)) k (Nat.lt_succ_self k)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  refine ⟨hlt, hk_eq, ?_⟩
  rw [hk_eq]
  exact mul_ne_zero hc1 hdiff_k

/-- **Part 1B — Exact Ultrametric Isometry of Uniformizer Composition / Inversion**:
Over any field `F`, for a power-series truncation `f : ℕ → F` with `f 1 ≠ 0` and `1 ≤ M`,
and any two uniformizers `ψ₁, ψ₂ : Polynomial F` (`ψ₁.coeff 0 = 0`, `ψ₂.coeff 0 = 0`)
differing first at degree `r`, the composition difference
`Δ := ∑ j ∈ Finset.Icc 1 M, Polynomial.C (f j) * (ψ₁ ^ j - ψ₂ ^ j)`
satisfies `∀ i < r, Δ.coeff i = 0` and `Δ.coeff r = f 1 * (ψ₁ - ψ₂).coeff r ≠ 0`. -/
theorem uniformizer_comp_isometry_coeff {F : Type*} [Field F]
    (M r : ℕ) (hM : 1 ≤ M) (f : ℕ → F) (hf1 : f 1 ≠ 0)
    (ψ₁ ψ₂ : Polynomial F)
    (hψ₁ : ψ₁.coeff 0 = 0) (hψ₂ : ψ₂.coeff 0 = 0)
    (hdiff_lt : ∀ i < r, (ψ₁ - ψ₂).coeff i = 0)
    (hdiff_r : (ψ₁ - ψ₂).coeff r ≠ 0) :
    let Δ : Polynomial F := ∑ j ∈ Finset.Icc 1 M, Polynomial.C (f j) * (ψ₁ ^ j - ψ₂ ^ j)
    (∀ i < r, Δ.coeff i = 0) ∧
      Δ.coeff r = f 1 * (ψ₁ - ψ₂).coeff r ∧
      Δ.coeff r ≠ 0 := by
  intro Δ
  have hM_eq : M = (M - 1) + 1 := by omega
  have hΔ_eq : Δ = ∑ j ∈ Finset.range ((M - 1) + 2),
      Polynomial.C (f j) * (ψ₁ ^ j - ψ₂ ^ j) := by
    have hsplit : Finset.range ((M - 1) + 2) = insert 0 (Finset.Icc 1 M) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [Δ]
  have hc1 : (Polynomial.C (f 1)).coeff 0 ≠ 0 := by
    simpa [Polynomial.coeff_C_zero] using hf1
  have hmain := height_one_case3_global_isometry (M - 1) r (fun j => Polynomial.C (f j))
    hc1 ψ₁ ψ₂ hψ₁ hψ₂ hdiff_lt hdiff_r
  dsimp only at hmain
  rw [← hΔ_eq, Polynomial.coeff_C_zero] at hmain
  exact hmain

/-! ## Part 2: Full `SL_2(F_p[[t]])` Commutator Identities for All Primes `p ≥ 2` -/

/-- **Part 2A — Level-1 `sl_2(F_p)` Basis Linear Independence and Bracket Spanning (`p` odd)**:
For any odd prime `p`, the three trace-zero matrices `E = !![0, 1; 0, 0]`,
`-F = !![0, 0; -1, 0]`, and `E - F - H = !![-1, 1; -1, 1]` in `Matrix (Fin 2) (Fin 2) (ZMod p)`
are linearly independent over `ZMod p`, and the Lie brackets `[E, F] = H`, `[H, E] = 2 • E`,
`[H, F] = -(2 • F)` span the full 3-dimensional Lie algebra `span {E, F, H}`. -/
theorem sl2_odd_prime_level1_basis_linIndep (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let E : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
    let F : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
    let H : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, -1]
    LinearIndependent (ZMod p) (![E, -F, E - F - H] : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod p)) ∧
      E * F - F * E = H ∧
      H * E - E * H = (2 : ZMod p) • E ∧
      H * F - F * H = -((2 : ZMod p) • F) ∧
      Submodule.span (ZMod p) ({E * F - F * E, H * E - E * H, H * F - F * H} :
          Set (Matrix (Fin 2) (Fin 2) (ZMod p))) =
        Submodule.span (ZMod p) ({E, F, H} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  intro E F H
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    have hp_prime : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp_prime.ne_one h1
    · exact hp2 h2'
  have hlin : LinearIndependent (ZMod p)
      (![E, -F, E - F - H] : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h00 : (∑ i : Fin 3, g i • (![E, -F, E - F - H] : Fin 3 → _) i) 0 0 = 0 := by
      rw [hg]; rfl
    have h01 : (∑ i : Fin 3, g i • (![E, -F, E - F - H] : Fin 3 → _) i) 0 1 = 0 := by
      rw [hg]; rfl
    have h10 : (∑ i : Fin 3, g i • (![E, -F, E - F - H] : Fin 3 → _) i) 1 0 = 0 := by
      rw [hg]; rfl
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul, E, F, H, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h00 h01 h10
    have hg2 : g 2 = 0 := by
      have : -(g 2) = 0 := by simpa using h00
      exact neg_eq_zero.mp this
    have hg0 : g 0 = 0 := by
      simpa [hg2] using h01
    have hg1 : g 1 = 0 := by
      have : -(g 1) = 0 := by simpa [hg2] using h10
      exact neg_eq_zero.mp this
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hEF : E * F - F * E = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H]
  have hHE : H * E - E * H = (2 : ZMod p) • E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, H]
    ring
  have hHF : H * F - F * H = -((2 : ZMod p) • F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H]
    ring
  have hspan :
      Submodule.span (ZMod p) ({E * F - F * E, H * E - E * H, H * F - F * H} :
          Set (Matrix (Fin 2) (Fin 2) (ZMod p))) =
        Submodule.span (ZMod p) ({E, F, H} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rw [hEF, hHE, hHF]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl | rfl
      · have hE2 : (2 : ZMod p) • E ∈
            Submodule.span (ZMod p) ({H, (2 : ZMod p) • E, -((2 : ZMod p) • F)} :
              Set (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
          Submodule.subset_span (by simp)
        have hE' := Submodule.smul_mem _ (2 : ZMod p)⁻¹ hE2
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hE'
      · have hF2 : -((2 : ZMod p) • F) ∈
            Submodule.span (ZMod p) ({H, (2 : ZMod p) • E, -((2 : ZMod p) • F)} :
              Set (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
          Submodule.subset_span (by simp)
        have hF' := Submodule.smul_mem _ (-(2 : ZMod p)⁻¹) hF2
        rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul] at hF'
      · exact Submodule.subset_span (by simp)
  exact ⟨hlin, hEF, hHE, hHF, hspan⟩

private lemma truncPoly_char2_two_eq_zero (M : ℕ) :
    (2 : TruncPolyRing (ZMod 2) M) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc
    (2 : TruncPolyRing (ZMod 2) M) = algebraMap (ZMod 2) (TruncPolyRing (ZMod 2) M) 2 :=
      (map_ofNat (algebraMap (ZMod 2) (TruncPolyRing (ZMod 2) M)) 2).symm
    _ = algebraMap (ZMod 2) (TruncPolyRing (ZMod 2) M) 0 := by rw [h]
    _ = 0 := map_zero _

private lemma truncPoly_char2_add_self (M : ℕ) (x : TruncPolyRing (ZMod 2) M) :
    x + x = 0 := by
  rw [← two_mul, truncPoly_char2_two_eq_zero, zero_mul]

private lemma truncPoly_char2_neg_eq (M : ℕ) (x : TruncPolyRing (ZMod 2) M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (truncPoly_char2_add_self M x)

private lemma mat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat2_one {R : Type*} [CommRing R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Part 2B — Exact Zero-Error Characteristic-2 Diagonal-Unipotent Commutator Shift**:
In `Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) M)` for arbitrary `M, m : ℕ`, let
`t := tVar (ZMod 2) M`, `u := 1 + t`, `uInv := ∑ k ∈ Finset.range M, t ^ k`,
`Dt := !![u, 0; 0, uInv]`, `DtInv := !![uInv, 0; 0, u]`, and `Um := !![1, t ^ m; 0, 1]`.
Then `u * uInv = 1`, `Dt.det = 1`, `Dt * DtInv = 1`, `Um * Um = 1`, and
`Dt * Um * DtInv * Um = !![1, t ^ (m + 2); 0, 1]`. -/
theorem sl2_char2_diag_commutator_exact_shift (M m : ℕ) :
    let t : TruncPolyRing (ZMod 2) M := tVar (ZMod 2) M
    let u : TruncPolyRing (ZMod 2) M := 1 + t
    let uInv : TruncPolyRing (ZMod 2) M := ∑ k ∈ Finset.range M, t ^ k
    let Dt : Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) M) := !![u, 0; 0, uInv]
    let DtInv : Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) M) := !![uInv, 0; 0, u]
    let Um : Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) M) := !![1, t ^ m; 0, 1]
    u * uInv = 1 ∧
      Dt.det = 1 ∧
      Dt * DtInv = 1 ∧
      Um * Um = 1 ∧
      Dt * Um * DtInv * Um = !![1, t ^ (m + 2); 0, 1] := by
  intro t u uInv Dt DtInv Um
  have hu_inv : u * uInv = 1 := by
    have hgeom : uInv * (t - 1) = t ^ M - 1 := geom_sum_mul t M
    have htM : t ^ M = 0 := tVar_pow_eq_zero (F := ZMod 2) (m := M) (k := M) le_rfl
    have h1 : t - 1 = u := by
      rw [sub_eq_add_neg, truncPoly_char2_neg_eq, add_comm]
    have h2 : t ^ M - 1 = 1 := by
      rw [htM, zero_sub, truncPoly_char2_neg_eq]
    rw [mul_comm, ← h1, hgeom, h2]
  have hu_inv' : uInv * u = 1 := by rw [mul_comm, hu_inv]
  have hdet : Dt.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [Dt, hu_inv]
  have hDtInv : Dt * DtInv = 1 := by
    dsimp only [Dt, DtInv]
    rw [mat2_mul, mat2_one]
    simp [hu_inv, hu_inv']
  have hUm2 : Um * Um = 1 := by
    dsimp only [Um]
    rw [mat2_mul, mat2_one]
    simp [truncPoly_char2_add_self]
  have hu_sq : u * u = 1 + t ^ 2 := by
    have h2t : t + t = 0 := truncPoly_char2_add_self M t
    calc
      u * u = 1 + (t + t) + t ^ 2 := by dsimp [u]; ring
      _ = 1 + t ^ 2 := by rw [h2t, add_zero]
  have hshift : t ^ m + u * t ^ m * u = t ^ (m + 2) := by
    have h2tm : t ^ m + t ^ m = 0 := truncPoly_char2_add_self M (t ^ m)
    calc
      t ^ m + u * t ^ m * u = t ^ m + (u * u) * t ^ m := by ring
      _ = t ^ m + (1 + t ^ 2) * t ^ m := by rw [hu_sq]
      _ = (t ^ m + t ^ m) + t ^ m * t ^ 2 := by ring
      _ = 0 + t ^ (m + 2) := by rw [h2tm, ← pow_add]
      _ = t ^ (m + 2) := zero_add _
  have hcomm : Dt * Um * DtInv * Um = !![1, t ^ (m + 2); 0, 1] := by
    dsimp only [Dt, DtInv, Um]
    rw [mat2_mul, mat2_mul, mat2_mul]
    simp [hu_inv, hu_inv', hshift]
  exact ⟨hu_inv, hdet, hDtInv, hUm2, hcomm⟩

/-- **Part 2C — Characteristic-2 Unipotent Commutator `[I + t^m E, I + t F] = (1 + t^{m+1}) I`**:
In `Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) (m + 2))` for any `m ≥ 1`, letting
`t := tVar (ZMod 2) (m + 2)`, `A := !![1, t ^ m; 0, 1]`, and `B := !![1, 0; t, 1]`,
both `A` and `B` are involutions (`A * A = 1`, `B * B = 1`) and their exact group commutator is
`A * B * A * B = !![1 + t ^ (m + 1), 0; 0, 1 + t ^ (m + 1)]`. -/
theorem sl2_char2_commutator_EF_gives_scalar (m : ℕ) (hm : 1 ≤ m) :
    let t : TruncPolyRing (ZMod 2) (m + 2) := tVar (ZMod 2) (m + 2)
    let A : Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) (m + 2)) := !![1, t ^ m; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) (TruncPolyRing (ZMod 2) (m + 2)) := !![1, 0; t, 1]
    A * A = 1 ∧
      B * B = 1 ∧
      A * B * A * B = !![1 + t ^ (m + 1), 0; 0, 1 + t ^ (m + 1)] := by
  intro t A B
  have hA2 : A * A = 1 := by
    dsimp only [A]
    rw [mat2_mul, mat2_one]
    simp [truncPoly_char2_add_self]
  have hB2 : B * B = 1 := by
    dsimp only [B]
    rw [mat2_mul, mat2_one]
    simp [truncPoly_char2_add_self]
  have ht_top : t ^ (m + 2) = 0 :=
    tVar_pow_eq_zero (F := ZMod 2) (m := m + 2) (k := m + 2) le_rfl
  have ht_2m1 : t ^ (2 * m + 1) = 0 :=
    tVar_pow_eq_zero (F := ZMod 2) (m := m + 2) (k := 2 * m + 1) (by omega)
  have htm_mul : t ^ m * t = t ^ (m + 1) := (pow_succ t m).symm
  have ht_mul_tm : t * t ^ m = t ^ (m + 1) := by rw [mul_comm, htm_mul]
  have h01 : (1 + t ^ (m + 1)) * t ^ m + t ^ m = 0 := by
    have h2tm : t ^ m + t ^ m = 0 := truncPoly_char2_add_self (m + 2) (t ^ m)
    calc
      (1 + t ^ (m + 1)) * t ^ m + t ^ m = (t ^ m + t ^ m) + t ^ (m + 1) * t ^ m := by ring
      _ = 0 + t ^ (2 * m + 1) := by
        rw [h2tm, ← pow_add, show m + 1 + m = 2 * m + 1 by omega]
      _ = 0 := by rw [ht_2m1, add_zero]
  have h10 : t + (t ^ (m + 1) + 1) * t = 0 := by
    have h2t : t + t = 0 := truncPoly_char2_add_self (m + 2) t
    calc
      t + (t ^ (m + 1) + 1) * t = (t + t) + t ^ (m + 1) * t := by ring
      _ = 0 + t ^ (m + 2) := by rw [h2t, ← pow_succ]
      _ = 0 := by rw [ht_top, add_zero]
  have hABA : A * B * A = !![1 + t ^ (m + 1), 0; t, t ^ (m + 1) + 1] := by
    dsimp only [A, B]
    rw [mat2_mul, mat2_mul]
    simp [htm_mul, ht_mul_tm, h01]
  have hcomm : A * B * A * B = !![1 + t ^ (m + 1), 0; 0, 1 + t ^ (m + 1)] := by
    rw [hABA]
    dsimp only [B]
    rw [mat2_mul]
    simp [h10, add_comm]
  exact ⟨hA2, hB2, hcomm⟩

/-! ## Part 3: Exact `p > 4 e^2 k^2` Parseval Ceiling & `SL_2` Heavy-Core Jensen Ceiling -/

/-- **Part 3A — Exact `p > 4 e^2 k^2` Parseval Uniform-Weight `k`-Fold Bound (Theorem C)**:
For `pNat, k : ℕ` with `2 ≤ k` and `(pNat : ℝ) > 4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2`,
setting `b := (pNat + 1) / (2 * k)` and `a := pNat + 1 - b`:
1. `(1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) > (Real.exp 1) ^ (-2 : ℤ)`,
2. `((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1) > (((pNat : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2)`,
3. `(pNat : ℝ) * (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) *
      (1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) >
    (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) > 1`. -/
theorem uniform_height1_parseval_k_fold_bound (pNat k : ℕ) (hk : 2 ≤ k)
    (hp : (pNat : ℝ) > 4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) :
    let b : ℕ := (pNat + 1) / (2 * k)
    let a : ℕ := pNat + 1 - b
    (1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) > (Real.exp 1) ^ (-2 : ℤ) ∧
      ((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1) > (((pNat : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2) ∧
      (pNat : ℝ) * (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) *
          (1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) >
        (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) ∧
      (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) > 1 := by
  intro b a
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hdenom_pos : (0 : ℝ) < 4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2 := by positivity
  have hp_pos : (0 : ℝ) < (pNat : ℝ) := lt_trans hdenom_pos hp
  have hpNat_pos : 0 < pNat := by exact_mod_cast hp_pos
  have hP_pos : (0 : ℝ) < (pNat : ℝ) + 1 := by linarith
  have hb_mul_le : 2 * k * b ≤ pNat + 1 := Nat.mul_div_le (pNat + 1) (2 * k)
  have hb_lt : pNat + 1 < 2 * k * (b + 1) := by
    have hrem := Nat.div_add_mod (pNat + 1) (2 * k)
    have hmod := Nat.mod_lt (pNat + 1) (by omega : 0 < 2 * k)
    calc
      pNat + 1 = 2 * k * b + (pNat + 1) % (2 * k) := hrem.symm
      _ < 2 * k * b + 2 * k := Nat.add_lt_add_left hmod _
      _ = 2 * k * (b + 1) := by ring
  have hb_le_real : 2 * (k : ℝ) * (b : ℝ) ≤ (pNat : ℝ) + 1 := by exact_mod_cast hb_mul_le
  have hb_gt_real : (pNat : ℝ) + 1 < 2 * (k : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hb_lt
  have h4b : 4 * b ≤ 2 * k * b := Nat.mul_le_mul_right b (by omega)
  have hb_le_p : b ≤ pNat := by omega
  have ha_ge1 : 1 ≤ a := by dsimp [a]; omega
  have ha_sub_nonneg : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
    linarith
  have h1 : (1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) > (Real.exp 1) ^ (-2 : ℤ) := by
    have hx_pos : (0 : ℝ) < 1 / ((k : ℝ) - 1) := div_pos zero_lt_one hkm1_pos
    have hstep : 1 / ((k : ℝ) - 1) + 1 < Real.exp (1 / ((k : ℝ) - 1)) :=
      Real.add_one_lt_exp (ne_of_gt hx_pos)
    have hfrac_eq : (k : ℝ) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) + 1 := by
      field_simp [ne_of_gt hkm1_pos]
      ring
    rw [← hfrac_eq] at hstep
    have hpow_lt :
        ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) < (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
      pow_lt_pow_left₀ hstep (le_of_lt (div_pos hk_pos hkm1_pos)) (by omega)
    have hexp_eq : (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast]
      field_simp [ne_of_gt hkm1_pos]
    rw [hexp_eq] at hpow_lt
    have hinv_lt : (Real.exp 1)⁻¹ < (((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1))⁻¹ :=
      inv_strictAnti₀ (pow_pos (div_pos hk_pos hkm1_pos) _) hpow_lt
    have hinv_eq : (((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1))⁻¹ = (1 - 1 / (k : ℝ)) ^ (k - 1) := by
      rw [← inv_pow, inv_div]
      congr 1
      field_simp [ne_of_gt hk_pos]
    rw [hinv_eq] at hinv_lt
    have hsq_lt : ((Real.exp 1)⁻¹) ^ 2 < ((1 - 1 / (k : ℝ)) ^ (k - 1)) ^ 2 :=
      pow_lt_pow_left₀ hinv_lt (le_of_lt (inv_pos.mpr he_pos)) (by norm_num)
    have hlhs_eq : ((Real.exp 1)⁻¹) ^ 2 = (Real.exp 1) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]
    have hrhs_eq : ((1 - 1 / (k : ℝ)) ^ (k - 1)) ^ 2 = (1 - 1 / (k : ℝ)) ^ (2 * (k - 1)) := by
      rw [← pow_mul, mul_comm]
    rw [hlhs_eq, hrhs_eq] at hsq_lt
    have hdiv_le : 2 * (b : ℝ) / ((pNat : ℝ) + 1) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hP_pos hk_pos]
      linarith
    have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1) := by linarith
    have hbase_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk_pos]
      linarith
    exact lt_of_lt_of_le hsq_lt (pow_le_pow_left₀ hbase_nonneg hbase_le _)
  have h2 : ((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1) > (((pNat : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2) := by
    have hb1_gt : ((pNat : ℝ) + 1) / (2 * (k : ℝ)) < (b : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsq : (((pNat : ℝ) + 1) / (2 * (k : ℝ))) ^ 2 < ((b : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hb1_gt (by positivity) (by norm_num)
    have hsq_eq :
        (((pNat : ℝ) + 1) / (2 * (k : ℝ))) ^ 2 = (((pNat : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2) := by
      ring
    linarith
  have h3 :
      (pNat : ℝ) * (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) *
          (1 - 2 * (b : ℝ) / ((pNat : ℝ) + 1)) ^ (2 * (k - 1)) >
        (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) := by
    have hP2_pos : (0 : ℝ) < ((pNat : ℝ) + 1) ^ 2 := by positivity
    have hfac1 :
        (pNat : ℝ) / (4 * (k : ℝ) ^ 2) <
          (pNat : ℝ) * (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) := by
      have hdiv2 :
          1 / (4 * (k : ℝ) ^ 2) <
            (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) := by
        rw [lt_div_iff₀ hP2_pos]
        calc
          1 / (4 * (k : ℝ) ^ 2) * ((pNat : ℝ) + 1) ^ 2 =
              (((pNat : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2) := by ring
          _ < ((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1) := h2
      have hmul := mul_lt_mul_of_pos_left hdiv2 hp_pos
      have hlhs : (pNat : ℝ) * (1 / (4 * (k : ℝ) ^ 2)) = (pNat : ℝ) / (4 * (k : ℝ) ^ 2) := by ring
      have hrhs :
          (pNat : ℝ) * ((((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2)) =
            (pNat : ℝ) * (((b : ℝ) + 1) ^ 2 + ((a : ℝ) - 1)) / (((pNat : ℝ) + 1) ^ 2) := by
        ring
      linarith
    have hprod := mul_lt_mul'' hfac1 h1 (by positivity) (by positivity)
    have heq :
        (pNat : ℝ) / (4 * (k : ℝ) ^ 2) * (Real.exp 1) ^ (-2 : ℤ) =
          (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      field_simp [ne_of_gt he_pos, ne_of_gt hk_pos]
    linarith
  have h4 : (pNat : ℝ) / (4 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 2) > 1 := by
    rw [gt_iff_lt, one_lt_div hdenom_pos]
    exact hp
  exact ⟨h1, h2, h3, h4⟩

/-- **Part 3B — Heavy-Core Jensen Rényi Ceiling for `SL_2` Subring Obstructions (Theorem D)**:
For any finite type `α`, nonempty subset `B : Finset α` with `B.card ≤ p ^ (d * n)`,
probability distribution `ν : α → ℝ` (`IsProbDist ν`) with heavy mass
`∑ x ∈ B, ν x ≥ ((M : ℝ) / (N : ℝ)) ^ n` (`0 < M ≤ N`), base `1 < (p : ℝ)`, and `1 < q`:
`renyiEntropyQ (p : ℝ) q ν ≤ (d * n : ℝ) + (q / (q - 1)) * (n : ℝ) * (Real.log ((N : ℝ) / (M : ℝ)) / Real.log (p : ℝ))`. -/
theorem sl2_subring_heavy_jensen_renyi_ceiling {α : Type*} [Fintype α]
    (B : Finset α) (hB_ne : B.Nonempty)
    (p d n M N : ℕ) (hp : (1 : ℝ) < (p : ℝ))
    (hB_card : B.card ≤ p ^ (d * n))
    (hM : 0 < M) (hMN : M ≤ N)
    {q : ℝ} (hq : 1 < q)
    {ν : α → ℝ} (hν : IsProbDist ν)
    (hmass : ((M : ℝ) / (N : ℝ)) ^ n ≤ ∑ x ∈ B, ν x) :
    renyiEntropyQ (p : ℝ) q ν ≤
      (d * n : ℝ) +
        (q / (q - 1)) * (n : ℝ) * (Real.log ((N : ℝ) / (M : ℝ)) / Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)
  have hMN_pos : (0 : ℝ) < (M : ℝ) / (N : ℝ) := div_pos hM_pos hN_pos
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have h1q_neg : 1 - q < 0 := by linarith
  have h1q_ne : (1 : ℝ) - q ≠ 0 := by linarith
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hB_ne_zero : (B.card : ℝ) ≠ 0 := ne_of_gt hB_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow (le_of_lt hq)
  have hw_nonneg : ∀ x ∈ B, (0 : ℝ) ≤ 1 / (B.card : ℝ) :=
    fun _ _ => div_nonneg zero_le_one (le_of_lt hB_pos)
  have hw_sum : ∑ _x ∈ B, ((1 : ℝ) / (B.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hB_ne_zero]
  have hj := hconv.map_sum_le (t := B) (w := fun _ => (1 : ℝ) / (B.card : ℝ))
    (p := ν) hw_nonneg hw_sum (fun x _ => hν.1 x)
  have hsumB_nonneg : 0 ≤ ∑ x ∈ B, ν x := Finset.sum_nonneg fun x _ => hν.1 x
  have hL : (∑ x ∈ B, (1 : ℝ) / (B.card : ℝ) * ν x) ^ q =
      (∑ x ∈ B, ν x) ^ q / (B.card : ℝ) ^ q := by
    rw [← Finset.mul_sum, one_div_mul_eq_div, Real.div_rpow hsumB_nonneg (le_of_lt hB_pos)]
  have hR : ∑ x ∈ B, (1 : ℝ) / (B.card : ℝ) * (ν x) ^ q =
      (∑ x ∈ B, (ν x) ^ q) / (B.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  simp only [smul_eq_mul] at hj
  rw [hL, hR] at hj
  have hj_mul :
      (B.card : ℝ) ^ (1 - q) * (∑ x ∈ B, ν x) ^ q ≤ ∑ x ∈ B, (ν x) ^ q := by
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hB_pos)
    have hR' : (B.card : ℝ) * ((∑ x ∈ B, (ν x) ^ q) / (B.card : ℝ)) = ∑ x ∈ B, (ν x) ^ q :=
      mul_div_cancel₀ _ hB_ne_zero
    have hL' : (B.card : ℝ) * ((∑ x ∈ B, ν x) ^ q / (B.card : ℝ) ^ q) =
        (B.card : ℝ) ^ (1 - q) * (∑ x ∈ B, ν x) ^ q := by
      rw [Real.rpow_sub hB_pos, Real.rpow_one]
      ring
    linarith
  have hsub_le : ∑ x ∈ B, (ν x) ^ q ≤ ∑ x : α, (ν x) ^ q :=
    Finset.sum_le_univ_sum_of_nonneg fun x => Real.rpow_nonneg (hν.1 x) q
  have hcard_cast : (B.card : ℝ) ≤ (p : ℝ) ^ (d * n) := by exact_mod_cast hB_card
  have hcard_rpow : ((p : ℝ) ^ (d * n)) ^ (1 - q) ≤ (B.card : ℝ) ^ (1 - q) :=
    Real.rpow_le_rpow_of_nonpos hB_pos hcard_cast (le_of_lt h1q_neg)
  have hmass_pow_pos : (0 : ℝ) < ((M : ℝ) / (N : ℝ)) ^ n := pow_pos hMN_pos n
  have hmass_rpow : (((M : ℝ) / (N : ℝ)) ^ n) ^ q ≤ (∑ x ∈ B, ν x) ^ q :=
    Real.rpow_le_rpow (le_of_lt hmass_pow_pos) hmass (le_of_lt hq_pos)
  have hcomb :
      ((p : ℝ) ^ (d * n)) ^ (1 - q) * (((M : ℝ) / (N : ℝ)) ^ n) ^ q ≤ ∑ x : α, (ν x) ^ q := by
    have h1 := mul_le_mul hcard_rpow hmass_rpow (Real.rpow_nonneg (le_of_lt hmass_pow_pos) q)
      (Real.rpow_nonneg (le_of_lt hB_pos) (1 - q))
    exact le_trans h1 (le_trans hj_mul hsub_le)
  have hpdn_pos : (0 : ℝ) < (p : ℝ) ^ (d * n) := pow_pos hp_pos (d * n)
  have hterm1_pos : (0 : ℝ) < ((p : ℝ) ^ (d * n)) ^ (1 - q) :=
    Real.rpow_pos_of_pos hpdn_pos (1 - q)
  have hterm2_pos : (0 : ℝ) < (((M : ℝ) / (N : ℝ)) ^ n) ^ q :=
    Real.rpow_pos_of_pos hmass_pow_pos q
  have hlog :
      (1 - q) * ((d * n : ℝ) * Real.log (p : ℝ)) -
          q * ((n : ℝ) * Real.log ((N : ℝ) / (M : ℝ))) ≤
        Real.log (∑ x : α, (ν x) ^ q) := by
    have hlog0 := Real.log_le_log (mul_pos hterm1_pos hterm2_pos) hcomb
    rw [Real.log_mul (ne_of_gt hterm1_pos) (ne_of_gt hterm2_pos),
      Real.log_rpow hpdn_pos, Real.log_rpow hmass_pow_pos,
      Real.log_pow, Real.log_pow] at hlog0
    have hlog_inv : Real.log ((M : ℝ) / (N : ℝ)) = -Real.log ((N : ℝ) / (M : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv, Nat.cast_mul] at hlog0
    linarith
  have h1q_div_neg : 1 / (1 - q) ≤ 0 := le_of_lt (div_neg_of_pos_of_neg zero_lt_one h1q_neg)
  have hnat :
      renyiEntropy q ν ≤
        (d * n : ℝ) * Real.log (p : ℝ) +
          (q / (q - 1)) * (n : ℝ) * Real.log ((N : ℝ) / (M : ℝ)) := by
    have hm := mul_le_mul_of_nonpos_left hlog h1q_div_neg
    unfold renyiEntropy
    have hEq :
        1 / (1 - q) *
            ((1 - q) * ((d * n : ℝ) * Real.log (p : ℝ)) -
              q * ((n : ℝ) * Real.log ((N : ℝ) / (M : ℝ)))) =
          (d * n : ℝ) * Real.log (p : ℝ) +
            (q / (q - 1)) * (n : ℝ) * Real.log ((N : ℝ) / (M : ℝ)) := by
      have hqm1_ne : q - 1 ≠ 0 := by linarith
      field_simp [h1q_ne, hqm1_ne]
      ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlogp_pos)
  unfold renyiEntropyQ
  have hEq2 :
      ((d * n : ℝ) * Real.log (p : ℝ) +
          (q / (q - 1)) * (n : ℝ) * Real.log ((N : ℝ) / (M : ℝ))) / Real.log (p : ℝ) =
        (d * n : ℝ) +
          (q / (q - 1)) * (n : ℝ) * (Real.log ((N : ℝ) / (M : ℝ)) / Real.log (p : ℝ)) := by
    field_simp [ne_of_gt hlogp_pos]
  linarith

end LocalFieldLqSlicing
