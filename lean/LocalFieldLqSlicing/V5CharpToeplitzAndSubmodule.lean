module

public import LocalFieldLqSlicing.CharpFrobeniusAndAffine
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Characteristic-p Toeplitz Fourier-Moment Factorization, Submodule Dimension, and Haar Mixing

This module formalizes four core algebraic and analytic building blocks:

1. **Anti-Triangular Toeplitz Bijection**:
   - `toeplitzMap`, `lower_triangular_toeplitz_equiv`, `lower_triangular_toeplitz_bijective`,
     `lower_triangular_toeplitz_top_nonzero_iff`
2. **Exact Toeplitz Fourier-Moment Factorization**:
   - `toeplitz_fourier_moment_exact_factorization`
3. **Truncated Polynomial Ring Submodules `R_k` and `V_a`**:
   - `truncPolyRingSubmoduleRk`, `truncPolyRingSubmoduleVa`
   - `truncPolyRing_submodule_Va_mul_Rk_mem`, `truncPolyRing_submodule_Vb_mul_Va_mem`,
     `truncPolyRing_submodule_Rk_eq_Va_one`, `truncPolyRing_submodule_Rk_card`,
     `truncPolyRing_submodule_Va_card`
4. **Finite-Ring Haar-Average L2 Projection Identity & Linear Congruence Counting**:
   - `finite_ring_haar_avg_proj_l2_identity`, `truncPolyRing_linear_congruence_card_le`
-/

@[expose] public section

open scoped BigOperators

namespace LocalFieldLqSlicing

/-! ## Section 1: Lower-Triangular Toeplitz Equivalence and Bijection -/

/-- The Toeplitz map `t ↦ β` sending `t : Fin (n - 1) → F` (indexing `t_{m+1}`) to
`β_j = ∑_{m=0}^{n-2-j} γ_{j+m+1} t_m`. -/
def toeplitzMap {F : Type*} [CommRing F] {n : ℕ}
    (γ : Fin n → F) (t : Fin (n - 1) → F) : Fin (n - 1) → F :=
  fun j => ∑ m : Fin (n - 1),
    if h : j.1 + m.1 + 1 < n then γ ⟨j.1 + m.1 + 1, h⟩ * t m else 0

/-- Public defining-equation lemma certifying the exact Toeplitz sum of `toeplitzMap`. -/
theorem toeplitzMap_apply {F : Type*} [CommRing F] {n : ℕ}
    (γ : Fin n → F) (t : Fin (n - 1) → F) (j : Fin (n - 1)) :
    toeplitzMap γ t j =
      ∑ m : Fin (n - 1),
        if h : j.1 + m.1 + 1 < n then γ ⟨j.1 + m.1 + 1, h⟩ * t m else 0 := rfl

/-- Separating the anti-diagonal pivot `γ_{n-1} * t_k` at row `j = n - 2 - k`. -/
private lemma toeplitzMap_rev_eq {F : Type*} [CommRing F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (t : Fin (n - 1) → F) (k : ℕ) (hk : k < n - 1) :
    toeplitzMap γ t ⟨n - 2 - k, by omega⟩ =
      γ ⟨n - 1, by omega⟩ * t ⟨k, hk⟩ +
        ∑ m : Fin k, γ ⟨(n - 2 - k) + m.1 + 1, by omega⟩ * t ⟨m.1, by omega⟩ := by
  classical
  unfold toeplitzMap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin (n - 1)))]
  have hdiag :
      (if h : (n - 2 - k) + k + 1 < n then
          γ ⟨(n - 2 - k) + k + 1, h⟩ * t ⟨k, hk⟩
        else 0) = γ ⟨n - 1, by omega⟩ * t ⟨k, hk⟩ := by
    have hlt : (n - 2 - k) + k + 1 < n := by omega
    simp only [hlt, ↓reduceDIte]
    congr 2
    exact Fin.ext (by dsimp; omega)
  rw [hdiag]
  congr 1
  have hsub :
      ∑ m ∈ Finset.univ.filter (fun m : Fin (n - 1) => m.1 < k),
        (if h : (n - 2 - k) + m.1 + 1 < n then
          γ ⟨(n - 2 - k) + m.1 + 1, h⟩ * t m
        else 0) =
      ∑ m ∈ Finset.univ.erase (⟨k, hk⟩ : Fin (n - 1)),
        (if h : (n - 2 - k) + m.1 + 1 < n then
          γ ⟨(n - 2 - k) + m.1 + 1, h⟩ * t m
        else 0) := by
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have := congrArg Fin.val hEq
      dsimp at this
      omega
    · intro m hm hnot
      rcases Finset.mem_erase.mp hm with ⟨hne, _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hneq : m.1 ≠ k := fun h => hne (Fin.ext h)
      have hnotlt : ¬ (n - 2 - k) + m.1 + 1 < n := by omega
      simp only [hnotlt, ↓reduceDIte]
  rw [← hsub]
  symm
  refine Finset.sum_nbij (fun m : Fin k => (⟨m.1, by omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
  · intro m _
    simp [m.2]
  · intro m₁ _ m₂ _ hEq
    have hv : m₁.1 = m₂.1 := congrArg (Fin.val : Fin (n - 1) → ℕ) hEq
    exact Fin.ext hv
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨⟨m.1, hm⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro m _
    have hlt : (n - 2 - k) + m.1 + 1 < n := by omega
    simp only [hlt, ↓reduceDIte]

/-- Back-substitution inverse of `toeplitzMap γ`, defined recursively from `k = 0` up to `n - 2`. -/
def toeplitzInvAux {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (β : Fin (n - 1) → F) : (k : ℕ) → k < n - 1 → F :=
  fun k hk =>
    (γ ⟨n - 1, by omega⟩)⁻¹ *
      (β ⟨n - 2 - k, by omega⟩ -
        ∑ m : Fin k,
          γ ⟨(n - 2 - k) + m.1 + 1, by omega⟩ *
            toeplitzInvAux hn γ β m.1 (by omega))
termination_by k => k

/-- Explicit inverse equivalence for the anti-triangular Toeplitz map `toeplitzMap γ`. -/
def lower_triangular_toeplitz_equiv {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (hγ : γ ⟨n - 1, by omega⟩ ≠ 0) :
    (Fin (n - 1) → F) ≃ (Fin (n - 1) → F) where
  toFun := toeplitzMap γ
  invFun := fun β m => toeplitzInvAux hn γ β m.1 m.2
  left_inv := by
    intro t
    have hstrong : ∀ k : ℕ, ∀ hk : k < n - 1,
        toeplitzInvAux hn γ (toeplitzMap γ t) k hk = t ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rw [toeplitzInvAux]
        have hsum :
            ∑ m : Fin k,
              γ ⟨(n - 2 - k) + m.1 + 1, by omega⟩ *
                toeplitzInvAux hn γ (toeplitzMap γ t) m.1 (by omega) =
            ∑ m : Fin k,
              γ ⟨(n - 2 - k) + m.1 + 1, by omega⟩ * t ⟨m.1, by omega⟩ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ih m.1 m.2 (by omega)]
        rw [hsum, toeplitzMap_rev_eq hn γ t k hk, add_sub_cancel_right,
          inv_mul_cancel_left₀ hγ]
    funext m
    exact hstrong m.1 m.2
  right_inv := by
    intro β
    funext j
    set k : ℕ := n - 2 - j.1
    have hk : k < n - 1 := by omega
    have hj : j = ⟨n - 2 - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj, toeplitzMap_rev_eq hn γ (fun m => toeplitzInvAux hn γ β m.1 m.2) k hk]
    conv_lhs =>
      arg 1
      arg 2
      rw [toeplitzInvAux]
    rw [mul_inv_cancel_left₀ hγ, sub_add_cancel]

@[simp]
lemma lower_triangular_toeplitz_equiv_apply {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (hγ : γ ⟨n - 1, by omega⟩ ≠ 0) (t : Fin (n - 1) → F) :
    lower_triangular_toeplitz_equiv hn γ hγ t = toeplitzMap γ t := rfl

/-- The anti-triangular Toeplitz map `toeplitzMap γ` is bijective whenever `γ_{n-1} ≠ 0`. -/
theorem lower_triangular_toeplitz_bijective {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (hγ : γ ⟨n - 1, by omega⟩ ≠ 0) :
    Function.Bijective (toeplitzMap γ) :=
  (lower_triangular_toeplitz_equiv hn γ hγ).bijective

/-- At the top coordinate `j = n - 2`, `toeplitzMap γ t (n - 2) = γ_{n-1} * t_0`,
so it is nonzero iff `t_0 ≠ 0`. -/
theorem lower_triangular_toeplitz_top_nonzero_iff {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (γ : Fin n → F) (hγ : γ ⟨n - 1, by omega⟩ ≠ 0) (t : Fin (n - 1) → F) :
    toeplitzMap γ t ⟨n - 2, by omega⟩ ≠ 0 ↔ t ⟨0, by omega⟩ ≠ 0 := by
  have htop : toeplitzMap γ t ⟨n - 2, by omega⟩ = γ ⟨n - 1, by omega⟩ * t ⟨0, by omega⟩ := by
    have h := toeplitzMap_rev_eq hn γ t 0 (by omega)
    simpa using h
  rw [htop, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hγ, h⟩⟩

/-! ## Section 2: Exact Toeplitz Fourier-Moment Factorization -/

/-- Exact Toeplitz Fourier-moment factorization over any finite field `F` and level `n ≥ 2`.
Reindexing `t ↦ toeplitzMap γ t` decouples all coordinates into the top factor
`(γ_{n-1} ≠ 0, β_{n-1} = 0)`, the anti-diagonal factor `(γ_{n-2}, β_{n-2} ≠ 0)`,
and `n - 2` independent unconstrained factors `(γ_j, β_j)`. -/
theorem toeplitz_fourier_moment_exact_factorization
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n)
    (φ : F → F → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) → F => t ⟨0, by omega⟩ ≠ 0),
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → F => γ ⟨n - 1, by omega⟩ ≠ 0),
        (φ (γ ⟨n - 1, by omega⟩) 0 *
          ∏ j : Fin (n - 1), φ (γ ⟨j.1, by omega⟩) (toeplitzMap γ t j))
    = (∑ g ∈ Finset.univ.filter (· ≠ (0 : F)), φ g 0)
      * (∑ g : F, ∑ b ∈ Finset.univ.filter (· ≠ (0 : F)), φ g b)
      * (∑ g : F, ∑ b : F, φ g b) ^ (n - 2) := by
  rw [Finset.sum_comm]
  let S : Fin (n - 1) → Finset F := fun j =>
    if j = ⟨n - 2, by omega⟩ then Finset.univ.filter (· ≠ (0 : F)) else Finset.univ
  have hS_pi :
      Finset.univ.filter (fun β : Fin (n - 1) → F => β ⟨n - 2, by omega⟩ ≠ 0) =
        Fintype.piFinset S := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro hβ j
      by_cases hj : j = ⟨n - 2, by omega⟩
      · subst hj
        simp [hβ]
      · simp [hj]
    · intro h
      have htop := h ⟨n - 2, by omega⟩
      simpa using htop
  have hinner :
      ∀ γ ∈ Finset.univ.filter (fun γ : Fin n → F => γ ⟨n - 1, by omega⟩ ≠ 0),
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) → F => t ⟨0, by omega⟩ ≠ 0),
          (φ (γ ⟨n - 1, by omega⟩) 0 *
            ∏ j : Fin (n - 1), φ (γ ⟨j.1, by omega⟩) (toeplitzMap γ t j)) =
        φ (γ ⟨n - 1, by omega⟩) 0 *
          ∏ j : Fin (n - 1), ∑ b ∈ S j, φ (γ ⟨j.1, by omega⟩) b := by
    intro γ hγmem
    have hγ : γ ⟨n - 1, by omega⟩ ≠ 0 := by
      simpa using hγmem
    let e := lower_triangular_toeplitz_equiv hn γ hγ
    have hbij :
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) → F => t ⟨0, by omega⟩ ≠ 0),
          (φ (γ ⟨n - 1, by omega⟩) 0 *
            ∏ j : Fin (n - 1), φ (γ ⟨j.1, by omega⟩) (toeplitzMap γ t j)) =
        ∑ β ∈ Finset.univ.filter (fun β : Fin (n - 1) → F => β ⟨n - 2, by omega⟩ ≠ 0),
          (φ (γ ⟨n - 1, by omega⟩) 0 *
            ∏ j : Fin (n - 1), φ (γ ⟨j.1, by omega⟩) (β j)) := by
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact (lower_triangular_toeplitz_top_nonzero_iff hn γ hγ t).mpr ht
      · intro t₁ _ t₂ _ hEq
        exact e.injective hEq
      · intro β hβ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        refine ⟨e.symm β, ?_, e.apply_symm_apply β⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have htop : toeplitzMap γ (e.symm β) ⟨n - 2, by omega⟩ ≠ 0 := by
          have heq : toeplitzMap γ (e.symm β) = β := e.apply_symm_apply β
          rw [heq]
          exact hβ
        exact (lower_triangular_toeplitz_top_nonzero_iff hn γ hγ (e.symm β)).mp htop
      · intro t _
        rfl
    rw [hbij, ← Finset.mul_sum, hS_pi, ← Finset.prod_univ_sum]
  rw [Finset.sum_congr rfl hinner]
  let T : Fin n → Finset F := fun i =>
    if i = ⟨n - 1, by omega⟩ then Finset.univ.filter (· ≠ (0 : F)) else Finset.univ
  have hT_pi :
      Finset.univ.filter (fun γ : Fin n → F => γ ⟨n - 1, by omega⟩ ≠ 0) =
        Fintype.piFinset T := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hγ i
      by_cases hi : i = ⟨n - 1, by omega⟩
      · subst hi
        simp [hγ]
      · simp [hi]
    · intro h
      have htop := h ⟨n - 1, by omega⟩
      simpa using htop
  let Ψ : Fin n → F → ℝ := fun i g =>
    if h : i.1 < n - 1 then ∑ b ∈ S ⟨i.1, h⟩, φ g b else φ g 0
  have hterm :
      ∀ γ : Fin n → F,
        φ (γ ⟨n - 1, by omega⟩) 0 *
          ∏ j : Fin (n - 1), ∑ b ∈ S j, φ (γ ⟨j.1, by omega⟩) b =
        ∏ i : Fin n, Ψ i (γ i) := by
    intro γ
    symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    have htop : Ψ ⟨n - 1, by omega⟩ (γ ⟨n - 1, by omega⟩) = φ (γ ⟨n - 1, by omega⟩) 0 := by
      simp [Ψ]
    rw [htop]
    congr 1
    symm
    refine Finset.prod_nbij (fun j : Fin (n - 1) => (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have := congrArg Fin.val hEq
      dsimp at this
      omega
    · intro j₁ _ j₂ _ hEq
      have hv : j₁.1 = j₂.1 := congrArg (Fin.val : Fin n → ℕ) hEq
      exact Fin.ext hv
    · intro i hi
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hi) with ⟨hne, _⟩
      have hneq : i.1 ≠ n - 1 := fun h => hne (Fin.ext h)
      have hlt : i.1 < n - 1 := by omega
      exact ⟨⟨i.1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro j _
      simp only [Ψ, j.2, ↓reduceDIte]
  have houter :
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → F => γ ⟨n - 1, by omega⟩ ≠ 0),
        φ (γ ⟨n - 1, by omega⟩) 0 *
          ∏ j : Fin (n - 1), ∑ b ∈ S j, φ (γ ⟨j.1, by omega⟩) b =
      ∏ i : Fin n, ∑ g ∈ T i, Ψ i g := by
    rw [hT_pi]
    calc
      ∑ γ ∈ Fintype.piFinset T,
          φ (γ ⟨n - 1, by omega⟩) 0 *
            ∏ j : Fin (n - 1), ∑ b ∈ S j, φ (γ ⟨j.1, by omega⟩) b
          = ∑ γ ∈ Fintype.piFinset T, ∏ i : Fin n, Ψ i (γ i) :=
        Finset.sum_congr rfl fun γ _ => hterm γ
      _ = ∏ i : Fin n, ∑ g ∈ T i, Ψ i g := (Finset.prod_univ_sum T Ψ).symm
  rw [houter]
  let i1 : Fin n := ⟨n - 1, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  have hi2_ne : i2 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i1, i2] at this
    omega
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi2_ne, Finset.mem_univ i2⟩)]
  have hf1 : ∑ g ∈ T i1, Ψ i1 g = ∑ g ∈ Finset.univ.filter (· ≠ (0 : F)), φ g 0 := by
    simp [T, Ψ, i1]
  have hf2 : ∑ g ∈ T i2, Ψ i2 g = ∑ g : F, ∑ b ∈ Finset.univ.filter (· ≠ (0 : F)), φ g b := by
    have hlt : n - 2 < n - 1 := by omega
    have hne_val : n - 2 ≠ n - 1 := by omega
    simp [T, Ψ, S, i2, hlt, hne_val]
  have hfrest :
      ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ g ∈ T i, Ψ i g =
        (∑ g : F, ∑ b : F, φ g b) ^ (n - 2) := by
    have hconst :
        ∀ i ∈ (Finset.univ.erase i1).erase i2,
          ∑ g ∈ T i, Ψ i g = ∑ g : F, ∑ b : F, φ g b := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne2, hi'⟩
      rcases Finset.mem_erase.mp hi' with ⟨hne1, _⟩
      have hlt : i.1 < n - 1 := by
        have h1 : i.1 ≠ n - 1 := fun h => hne1 (Fin.ext h)
        omega
      have hne1' : i ≠ ⟨n - 1, by omega⟩ := hne1
      have hne2' : i.1 ≠ n - 2 := fun h => hne2 (Fin.ext h)
      simp [T, Ψ, S, hlt, hne1', hne2']
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi2_ne, Finset.mem_univ i2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hf1, hf2, hfrest, mul_assoc]

/-! ## Section 3: Truncated Polynomial Ring Submodules `R_k` and `V_a` -/

/-- The `F`-submodule `R_k ⊆ F[t] / (t^(k*M))` of elements whose coefficient at degree `i`
vanishes whenever `i % k ≠ 0`. -/
noncomputable def truncPolyRingSubmoduleRk (F : Type*) [CommRing F] (k M : ℕ) :
    Submodule F (TruncPolyRing F (k * M)) where
  carrier := {x | ∀ i : Fin (k * M), i.1 % k ≠ 0 → truncCoeffVec F (k * M) x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul, Pi.smul_apply, hx i hi, smul_zero]

/-- The `F`-submodule `V_a ⊆ F[t] / (t^(k*M))` of elements whose coefficient at degree `i`
vanishes whenever `i % k ≥ a`. -/
noncomputable def truncPolyRingSubmoduleVa (F : Type*) [CommRing F] (k a M : ℕ) :
    Submodule F (TruncPolyRing F (k * M)) where
  carrier := {x | ∀ i : Fin (k * M), a ≤ i.1 % k → truncCoeffVec F (k * M) x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul, Pi.smul_apply, hx i hi, smul_zero]

/-- Every product `θ * y` with `θ ∈ V_a` and `y ∈ R_k` lies in `V_a`. -/
theorem truncPolyRing_submodule_Va_mul_Rk_mem (p k a M : ℕ)
    {θ y : TruncPolyRing (ZMod p) (k * M)}
    (hθ : θ ∈ truncPolyRingSubmoduleVa (ZMod p) k a M)
    (hy : y ∈ truncPolyRingSubmoduleRk (ZMod p) k M) :
    θ * y ∈ truncPolyRingSubmoduleVa (ZMod p) k a M := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective θ
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  intro i hi
  change truncCoeffVec (ZMod p) (k * M)
    (truncMk (ZMod p) (k * M) P * truncMk (ZMod p) (k * M) Q) i = 0
  rw [← map_mul, truncCoeffVec_truncMk, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = i.1 := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 < k * M := by omega
  have hx2 : x.2 < k * M := by omega
  by_cases hs : x.2 % k = 0
  · have hr_mod : x.1 % k = i.1 % k := by
      have hmod : (x.1 + x.2) % k = (x.1 % k + x.2 % k) % k := Nat.add_mod x.1 x.2 k
      rw [hsum, hs, add_zero, Nat.mod_mod] at hmod
      exact hmod.symm
    have hP0 : P.coeff x.1 = 0 := hθ ⟨x.1, hx1⟩ (by dsimp; omega)
    rw [hP0, zero_mul]
  · have hQ0 : Q.coeff x.2 = 0 := hy ⟨x.2, hx2⟩ hs
    rw [hQ0, mul_zero]

/-- Supercritical graded submodule multiplication law: for `1 ≤ a`, `1 ≤ b`, `a + b ≤ k`,
every product `θ * y` with `θ ∈ V_b` and `y ∈ V_a` lies in `V_{a + b - 1}`.
This formalizes both Proposition~\ref{prop:sl2-kaufman-falconer-matching}(ii) (`V_m * V_{k-m} ⊆ V_{k-1}`)
and Remark~\ref{rem:static-furstenberg-slices} (`V_b * V_a ⊆ V_{a+b-1}`). -/
theorem truncPolyRing_submodule_Vb_mul_Va_mem (p k a b M : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ k)
    {θ y : TruncPolyRing (ZMod p) (k * M)}
    (hθ : θ ∈ truncPolyRingSubmoduleVa (ZMod p) k b M)
    (hy : y ∈ truncPolyRingSubmoduleVa (ZMod p) k a M) :
    θ * y ∈ truncPolyRingSubmoduleVa (ZMod p) k (a + b - 1) M := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective θ
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  intro i hi
  change truncCoeffVec (ZMod p) (k * M)
    (truncMk (ZMod p) (k * M) P * truncMk (ZMod p) (k * M) Q) i = 0
  rw [← map_mul, truncCoeffVec_truncMk, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = i.1 := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 < k * M := by omega
  have hx2 : x.2 < k * M := by omega
  by_cases h1 : b ≤ x.1 % k
  · have hP0 : P.coeff x.1 = 0 := hθ ⟨x.1, hx1⟩ h1
    rw [hP0, zero_mul]
  · by_cases h2 : a ≤ x.2 % k
    · have hQ0 : Q.coeff x.2 = 0 := hy ⟨x.2, hx2⟩ h2
      rw [hQ0, mul_zero]
    · exfalso
      have hr1 : x.1 % k < b := Nat.lt_of_not_le h1
      have hr2 : x.2 % k < a := Nat.lt_of_not_le h2
      have hlt_k : x.1 % k + x.2 % k < k := by omega
      have hmod : i.1 % k = x.1 % k + x.2 % k := by
        rw [← hsum, Nat.add_mod, Nat.mod_eq_of_lt hlt_k]
      omega

/-- Exact identity `R_k = V_1` inside `TruncPolyRing F (k * M)` (certifying `R_k` is the
non-trivial degree-`0 mod k` subring). -/
theorem truncPolyRing_submodule_Rk_eq_Va_one (F : Type*) [CommRing F] (k M : ℕ) :
    truncPolyRingSubmoduleRk F k M = truncPolyRingSubmoduleVa F k 1 M := by
  ext x
  simp only [truncPolyRingSubmoduleRk, truncPolyRingSubmoduleVa, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hx i hi
    exact hx i (by omega)
  · intro hx i hi
    exact hx i (by omega)

/-- Exact cardinality of `V_a` inside `TruncPolyRing (ZMod p) (k * M)` is `p ^ (a * M)`. -/
theorem truncPolyRing_submodule_Va_card (p k a M : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hak : a < k) :
    Nat.card (truncPolyRingSubmoduleVa (ZMod p) k a M) = p ^ (a * M) := by
  have hk_pos : 0 < k := hk
  let e1 : truncPolyRingSubmoduleVa (ZMod p) k a M ≃
      {v : Fin (k * M) → ZMod p // ∀ i : Fin (k * M), a ≤ i.1 % k → v i = 0} :=
    { toFun := fun x => ⟨truncPolyRingEquivFun (ZMod p) (k * M) x.1, x.2⟩
      invFun := fun v =>
        ⟨(truncPolyRingEquivFun (ZMod p) (k * M)).symm v.1, by
          intro i hi
          have h := (truncPolyRingEquivFun (ZMod p) (k * M)).apply_symm_apply v.1
          have hi_eq :
              truncCoeffVec (ZMod p) (k * M)
                ((truncPolyRingEquivFun (ZMod p) (k * M)).symm v.1) i = v.1 i :=
            congrFun h i
          rw [hi_eq]
          exact v.2 i hi⟩
      left_inv := fun x => Subtype.ext ((truncPolyRingEquivFun (ZMod p) (k * M)).symm_apply_apply x.1)
      right_inv := fun v => Subtype.ext ((truncPolyRingEquivFun (ZMod p) (k * M)).apply_symm_apply v.1) }
  let e2 : {v : Fin (k * M) → ZMod p // ∀ i : Fin (k * M), a ≤ i.1 % k → v i = 0} ≃
      (Fin a × Fin M → ZMod p) :=
    { toFun := fun v rq =>
        v.1 ⟨rq.2.1 * k + rq.1.1, by
          have hq : rq.2.1 + 1 ≤ M := rq.2.2
          have hmul : (rq.2.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k hq
          have hr : rq.1.1 < k := lt_trans rq.1.2 hak
          have hcomm : M * k = k * M := Nat.mul_comm M k
          have hadd : (rq.2.1 + 1) * k = rq.2.1 * k + k := Nat.succ_mul rq.2.1 k
          omega⟩
      invFun := fun w =>
        ⟨fun i =>
          if h : i.1 % k < a then
            w (⟨i.1 % k, h⟩, ⟨i.1 / k, Nat.div_lt_of_lt_mul i.2⟩)
          else 0,
        by
          intro i hi
          have hnot : ¬ (i.1 % k < a) := Nat.not_lt.mpr hi
          simp [hnot]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        by_cases h : i.1 % k < a
        · simp only [h, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (Nat.div_add_mod' i.1 k))
        · simp only [h, ↓reduceDIte]
          exact (v.2 i (Nat.le_of_not_lt h)).symm
      right_inv := fun w => by
        funext ⟨r, q⟩
        have hrk : r.1 < k := lt_trans r.2 hak
        have hmod : (q.1 * k + r.1) % k = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk]
        have hdiv : (q.1 * k + r.1) / k = q.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hrk, add_zero]
        have hlt : (q.1 * k + r.1) % k < a := by
          rw [hmod]
          exact r.2
        simp only [hlt, ↓reduceDIte]
        congr 1
        exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Anti-vacuity cardinality guard for `R_k`: for `2 ≤ k`, `|R_k| = p ^ M`. -/
theorem truncPolyRing_submodule_Rk_card (p k M : ℕ) [Fact p.Prime] (hk : 2 ≤ k) :
    Nat.card (truncPolyRingSubmoduleRk (ZMod p) k M) = p ^ M := by
  rw [truncPolyRing_submodule_Rk_eq_Va_one,
    truncPolyRing_submodule_Va_card p k 1 M (by omega) (by omega), one_mul]

/-! ## Section 4: Finite-Ring Haar-Average L2 Projection Identity & Linear Congruence Bound -/

/-- Exact Fubini identity for the Haar-averaged `L²` projection energy over a finite commutative
ring `R`: summing `‖(π_θ η)‖₂²` over all slopes `θ ∈ R` equals the pair-weighted count of
slope collisions `|{θ ∈ R : (u.1 - v.1) + θ * (u.2 - v.2) = 0}|`. -/
theorem finite_ring_haar_avg_proj_l2_identity {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (η : R × R → ℝ) :
    ∑ θ : R, ∑ z : R, (∑ u : R × R, if u.1 + θ * u.2 = z then η u else 0) ^ 2 =
      ∑ u : R × R, ∑ v : R × R,
        η u * η v * ((Finset.univ.filter (fun θ : R => (u.1 - v.1) + θ * (u.2 - v.2) = 0)).card : ℝ) := by
  have hsq : ∀ θ z : R,
      (∑ u : R × R, if u.1 + θ * u.2 = z then η u else 0) ^ 2 =
        ∑ u : R × R, ∑ v : R × R,
          if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0 := by
    intro θ z
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp_all
  simp_rw [hsq]
  have hswap :
      ∑ θ : R, ∑ z : R, ∑ u : R × R, ∑ v : R × R,
          (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) =
        ∑ u : R × R, ∑ v : R × R, ∑ θ : R, ∑ z : R,
          (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) := by
    calc
      ∑ θ : R, ∑ z : R, ∑ u : R × R, ∑ v : R × R,
          (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0)
        = ∑ θ : R, ∑ u : R × R, ∑ z : R, ∑ v : R × R,
            (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ u : R × R, ∑ θ : R, ∑ z : R, ∑ v : R × R,
            (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) := Finset.sum_comm
      _ = ∑ u : R × R, ∑ θ : R, ∑ v : R × R, ∑ z : R,
            (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ u : R × R, ∑ v : R × R, ∑ θ : R, ∑ z : R,
            (if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hinner : ∀ θ : R,
      (∑ z : R, if u.1 + θ * u.2 = z ∧ v.1 + θ * v.2 = z then η u * η v else 0) =
        if (u.1 - v.1) + θ * (u.2 - v.2) = 0 then η u * η v else 0 := by
    intro θ
    have heq : (u.1 - v.1) + θ * (u.2 - v.2) = 0 ↔ u.1 + θ * u.2 = v.1 + θ * v.2 := by
      constructor
      · intro h
        calc
          u.1 + θ * u.2 = (v.1 + θ * v.2) + ((u.1 - v.1) + θ * (u.2 - v.2)) := by ring
          _ = v.1 + θ * v.2 := by rw [h, add_zero]
      · intro h
        calc
          (u.1 - v.1) + θ * (u.2 - v.2) = (u.1 + θ * u.2) - (v.1 + θ * v.2) := by ring
          _ = 0 := sub_eq_zero.mpr h
    by_cases hcond : u.1 + θ * u.2 = v.1 + θ * v.2
    · have hpos : (u.1 - v.1) + θ * (u.2 - v.2) = 0 := heq.mpr hcond
      simp only [hpos, ↓reduceIte]
      rw [Finset.sum_eq_single (u.1 + θ * u.2)]
      · simp [hcond]
      · intro z _ hzne
        simp [hzne.symm]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hneg : ¬ ((u.1 - v.1) + θ * (u.2 - v.2) = 0) := mt heq.mp hcond
      simp only [hneg, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with hz
      · exact absurd (hz.1.trans hz.2.symm) hcond
      · rfl
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Discrete Kaufman linear-congruence counting bound in `TruncPolyRing (ZMod p) N`:
if `b` has exact `t`-adic valuation `j < N` (first nonzero coefficient at degree `j`), then the
congruence `a + θ * b = 0` has at most `p ^ j` solutions `θ ∈ TruncPolyRing (ZMod p) N`. -/
theorem truncPolyRing_linear_congruence_card_le (p N j : ℕ) [Fact p.Prime] (hj : j < N)
    (a b : TruncPolyRing (ZMod p) N)
    (hb_zero : ∀ i : Fin N, i.1 < j → truncCoeffVec (ZMod p) N b i = 0)
    (hb_nz : truncCoeffVec (ZMod p) N b ⟨j, hj⟩ ≠ 0) :
    Nat.card {θ : TruncPolyRing (ZMod p) N // a + θ * b = 0} ≤ p ^ j := by
  classical
  -- If two solutions θ₁, θ₂ exist, then (θ₁ - θ₂) * b = 0 forces their first (N - j) coefficients to agree.
  have hzero_mul : ∀ w : TruncPolyRing (ZMod p) N, w * b = 0 →
      ∀ r : ℕ, (hr : r < N - j) → truncCoeffVec (ZMod p) N w ⟨r, by omega⟩ = 0 := by
    intro w hwb r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      obtain ⟨W, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hWB : truncMk (ZMod p) N W * truncMk (ZMod p) N B = 0 := hwb
      have hcoeff0 :
          truncCoeffVec (ZMod p) N (truncMk (ZMod p) N W * truncMk (ZMod p) N B)
            ⟨r + j, by omega⟩ = 0 := by
        rw [hWB, map_zero, Pi.zero_apply]
      rw [← map_mul, truncCoeffVec_truncMk, Polynomial.coeff_mul] at hcoeff0
      have hsingle :
          ∑ x ∈ Finset.antidiagonal (r + j), W.coeff x.1 * B.coeff x.2 =
            W.coeff r * B.coeff j := by
        rw [Finset.sum_eq_single (r, j)]
        · intro x hx hne
          have hsum : x.1 + x.2 = r + j := Finset.mem_antidiagonal.mp hx
          by_cases hx2 : x.2 < j
          · have hB0 : B.coeff x.2 = 0 := by
              have h1 := hb_zero ⟨x.2, by omega⟩ hx2
              change truncCoeffVec (ZMod p) N (truncMk (ZMod p) N B) ⟨x.2, by omega⟩ = 0 at h1
              rwa [truncCoeffVec_truncMk] at h1
            rw [hB0, mul_zero]
          · have hx1_lt : x.1 < r := by
              by_contra hge
              have h1 : x.1 = r := by omega
              have h2 : x.2 = j := by omega
              exact hne (Prod.ext h1 h2)
            have hW0 : W.coeff x.1 = 0 := by
              have h1 := ih x.1 hx1_lt (by omega)
              change truncCoeffVec (ZMod p) N (truncMk (ZMod p) N W) ⟨x.1, by omega⟩ = 0 at h1
              rwa [truncCoeffVec_truncMk] at h1
            rw [hW0, zero_mul]
        · intro hnot
          have hmem : (r, j) ∈ Finset.antidiagonal (r + j) := Finset.mem_antidiagonal.mpr rfl
          exact absurd hmem hnot
      rw [hsingle] at hcoeff0
      have hBj_nz : B.coeff j ≠ 0 := by
        have h1 := hb_nz
        change truncCoeffVec (ZMod p) N (truncMk (ZMod p) N B) ⟨j, hj⟩ ≠ 0 at h1
        rwa [truncCoeffVec_truncMk] at h1
      have hWr0 : W.coeff r = 0 := (mul_eq_zero.mp hcoeff0).resolve_right hBj_nz
      change truncCoeffVec (ZMod p) N (truncMk (ZMod p) N W) ⟨r, by omega⟩ = 0
      rwa [truncCoeffVec_truncMk]
  -- Map each solution to its top j coefficients (Fin j → ZMod p); by hzero_mul this map is injective.
  let f : {θ : TruncPolyRing (ZMod p) N // a + θ * b = 0} → (Fin j → ZMod p) :=
    fun θ i => truncCoeffVec (ZMod p) N θ.1 ⟨(N - j) + i.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro θ₁ θ₂ hEq
    apply Subtype.ext
    have hdiff_mul : (θ₁.1 - θ₂.1) * b = 0 := by
      calc
        (θ₁.1 - θ₂.1) * b = (a + θ₁.1 * b) - (a + θ₂.1 * b) := by ring
        _ = 0 - 0 := by rw [θ₁.2, θ₂.2]
        _ = 0 := sub_self 0
    apply (truncPolyRingEquivFun (ZMod p) N).injective
    funext idx
    change truncCoeffVec (ZMod p) N θ₁.1 idx = truncCoeffVec (ZMod p) N θ₂.1 idx
    by_cases hlt : idx.1 < N - j
    · have h0 := hzero_mul (θ₁.1 - θ₂.1) hdiff_mul idx.1 hlt
      rw [map_sub, Pi.sub_apply] at h0
      exact sub_eq_zero.mp (by simpa using h0)
    · have hk : idx.1 - (N - j) < j := by omega
      have hhi := congrFun hEq ⟨idx.1 - (N - j), hk⟩
      have hidx : (⟨(N - j) + (idx.1 - (N - j)), by omega⟩ : Fin N) = idx :=
        Fin.ext (by dsimp; omega)
      simpa [f, hidx] using hhi
  calc
    Nat.card {θ : TruncPolyRing (ZMod p) N // a + θ * b = 0}
      ≤ Nat.card (Fin j → ZMod p) := Nat.card_le_card_of_injective f hf_inj
    _ = p ^ j := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end LocalFieldLqSlicing
