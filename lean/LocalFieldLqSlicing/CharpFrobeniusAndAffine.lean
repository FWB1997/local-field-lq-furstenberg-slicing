module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Characteristic-p Frobenius Collapse, `u = 1 + t^2` Counterexample, and Exact Affine Mixing

This module formalizes **Proposition C(a), (b), and (c)** for truncated polynomial rings
`R_m = F[t] / (t^m)` over a field (or commutative ring) `F`:

1. **Proposition C(a) — Universal Frobenius Slope Collapse on `R_m = F[t]/(t^m)`**:
   - `frobenius_one_unit_pow_eq_one`
   - `frobenius_one_plus_t_exact_order`
   - `frobenius_r_gen_card_lt_pm`
   - `frobenius_general_units_r_gen_card_lt`
   - `frobenius_box_dim_zero`

2. **Proposition C(b) — Explicit `u = 1 + t^2` Subfield Slicing & Projection Counterexample**:
   - `evenSubring`, `u_one_plus_t2_exact_order`, `even_subring_card`, `even_subring_units_card`
   - `even_subring_ifs_invariant`, `even_subring_full_slice_counterexample`

3. **Proposition C(c) — Exact Non-Commutative Affine Orbit Valuation Dichotomy & Exact `m`-Step
   Haar Mixing**:
   - `affine_skew_projection_equivariance`
   - `affine_powers_span_dim_eq_ceil_div`
   - `affine_walk_exact_m_step_haar_mixing`, `affineWalkEquiv`
   - `affine_walk_not_haar_mixing_of_val_ge_two`, `affine_walk_exact_m_step_haar_mixing_iff`
-/

@[expose] public section

open scoped BigOperators

namespace LocalFieldLqSlicing

/-! ## Section 1: Proposition C(a) — Universal Frobenius Slope Collapse on `R_m = F[t]/(t^m)` -/

/-- The canonical truncated polynomial ring `R_m = F[t] / (t^m)`. -/
abbrev TruncPolyRing (F : Type*) [CommRing F] (m : ℕ) : Type _ :=
  Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F) ^ m}

/-- The canonical quotient map `F[t] → F[t] / (t^m)`. -/
noncomputable def truncMk (F : Type*) [CommRing F] (m : ℕ) :
    Polynomial F →+* TruncPolyRing F m :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m})

/-- The uniformizer `t = X mod t^m` in `R_m = F[t] / (t^m)`. -/
noncomputable def tVar (F : Type*) [CommRing F] (m : ℕ) : TruncPolyRing F m :=
  truncMk F m Polynomial.X

lemma truncMk_X_pow_eq_zero {F : Type*} [CommRing F] {m k : ℕ} (hmk : m ≤ k) :
    truncMk F m ((Polynomial.X : Polynomial F) ^ k) = 0 := by
  change Ideal.Quotient.mk _ _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow Polynomial.X hmk

lemma tVar_pow_eq_zero {F : Type*} [CommRing F] {m k : ℕ} (hmk : m ≤ k) :
    (tVar F m) ^ k = 0 := by
  rw [tVar, ← map_pow]
  exact truncMk_X_pow_eq_zero hmk

lemma tVar_pow_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {m k : ℕ} (hkm : k < m) :
    (tVar F m) ^ k ≠ 0 := by
  rw [tVar, ← map_pow]
  change Ideal.Quotient.mk _ _ ≠ 0
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hcoeff := congrArg (fun P : Polynomial F => P.coeff k) hq
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hnot : ¬ m ≤ k := Nat.not_le_of_gt hkm
  simp [hnot] at hcoeff

/-- **Proposition C(a), Part 1**: For every commutative ring `F` of prime characteristic `p`,
every `m, s : ℕ` with `m ≤ p ^ s`, and every 1-unit `1 + t * h` in `R_m = F[t]/(t^m)`,
we have `(1 + t * h) ^ (p ^ s) = 1`. -/
theorem frobenius_one_unit_pow_eq_one {F : Type*} [CommRing F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (m s : ℕ) (hms : m ≤ p ^ s)
    (h : TruncPolyRing F m) :
    (1 + tVar F m * h) ^ (p ^ s) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective h
  change (1 + tVar F m * truncMk F m H) ^ (p ^ s) = 1
  have h1 : (1 : TruncPolyRing F m) + tVar F m * truncMk F m H =
      truncMk F m (1 + Polynomial.X * H) := by
    simp [tVar, truncMk, map_add, map_mul, map_one]
  rw [h1, ← map_pow, add_pow_char_pow, one_pow, mul_pow, map_add, map_one, map_mul,
    truncMk_X_pow_eq_zero hms, zero_mul, add_zero]

/-- **Proposition C(a), Part 2**: Over a nontrivial commutative ring `F` of prime
characteristic `p`, the multiplicative order of `1 + t` in `R_m = F[t]/(t^m)` is
exactly `p ^ Nat.clog p m`. -/
theorem frobenius_one_plus_t_exact_order {F : Type*} [CommRing F] [Nontrivial F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (m : ℕ) :
    orderOf (1 + tVar F m) = p ^ Nat.clog p m := by
  have : Fact p.Prime := ⟨hp⟩
  set s := Nat.clog p m
  have hms : m ≤ p ^ s := Nat.le_pow_clog hp.one_lt m
  have hpow : (1 + tVar F m) ^ (p ^ s) = 1 := by
    simpa using frobenius_one_unit_pow_eq_one (F := F) p hp m s hms 1
  have hdvd : orderOf (1 + tVar F m) ∣ p ^ s := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hks, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  suffices k = s by rw [hk, this]
  by_contra hne
  have hk_lt_s : k < s := lt_of_le_of_ne hks hne
  have hpk_lt_m : p ^ k < m := (Nat.lt_clog_iff_pow_lt hp.one_lt).mp hk_lt_s
  have hpow_k : (1 + tVar F m) ^ (p ^ k) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one (1 + tVar F m)
  have hexpand : (1 + tVar F m) ^ (p ^ k) = 1 + (tVar F m) ^ (p ^ k) := by
    have h1 : (1 : TruncPolyRing F m) + tVar F m = truncMk F m (1 + Polynomial.X) := by
      simp [tVar, truncMk]
    rw [h1, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
    rfl
  rw [hexpand] at hpow_k
  have ht0 : (tVar F m) ^ (p ^ k) = 0 := by
    have := congrArg (fun x => x - 1) hpow_k
    simpa using this
  exact tVar_pow_ne_zero (F := F) hpk_lt_m ht0

lemma pow_clog_lt_mul {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    p ^ Nat.clog p m < p * m := by
  by_cases hm1 : m = 1
  · subst hm1
    simp [hp]
  · have hm2 : 1 < m := lt_of_le_of_ne hm (Ne.symm hm1)
    have hs_pos : 0 < Nat.clog p m := (Nat.lt_clog_iff_pow_lt hp).mpr (by simpa using hm2)
    have hprev : p ^ (Nat.clog p m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt hp).mp (Nat.sub_lt hs_pos Nat.zero_lt_one)
    calc
      p ^ Nat.clog p m = p ^ (Nat.clog p m - 1 + 1) := by rw [Nat.sub_add_cancel hs_pos]
      _ = p * p ^ (Nat.clog p m - 1) := by rw [pow_succ']
      _ < p * m := Nat.mul_lt_mul_of_pos_left hprev (lt_trans Nat.zero_lt_one hp)

private lemma pow_mod_eq_pow_of_pow_eq_one {G : Type*} [Monoid G] {g : G} {N : ℕ}
    (hg : g ^ N = 1) (k : ℕ) : g ^ (k % N) = g ^ k := by
  have hdiv := Nat.div_add_mod k N
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

/-- Cardinality upper bound `Nat.card Γ ≤ (p ^ Nat.clog p m) ^ S.card` for any
finitely generated subgroup `Γ = Subgroup.closure S` of 1-units in `(F[t]/(t^m))ˣ`. -/
theorem frobenius_r_gen_card_le {F : Type*} [CommRing F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (m : ℕ)
    (S : Finset (TruncPolyRing F m)ˣ)
    (hS : ∀ g ∈ S, ∃ h : TruncPolyRing F m, (g : TruncPolyRing F m) = 1 + tVar F m * h) :
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) ≤
      (p ^ Nat.clog p m) ^ S.card := by
  classical
  set s := Nat.clog p m
  set N := p ^ s
  have hms : m ≤ N := Nat.le_pow_clog hp.one_lt m
  have hN_pos : 0 < N := pow_pos hp.pos s
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hpowN : ∀ g ∈ S, g ^ N = 1 := by
    intro g hg
    obtain ⟨h, hh⟩ := hS g hg
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hh]
    exact frobenius_one_unit_pow_eq_one p hp m s hms h
  let Γ := Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)
  let eval : (S → ZMod N) → Γ := fun c =>
    ∏ x : S, (⟨x.1, Subgroup.subset_closure x.2⟩ : Γ) ^ (c x).val
  have heval_zero : eval 0 = 1 := by
    ext
    simp [eval]
  have heval_add : ∀ c d : S → ZMod N, eval (c + d) = eval c * eval d := by
    intro c d
    simp only [eval, Pi.add_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hxN : (⟨x.1, Subgroup.subset_closure x.2⟩ : Γ) ^ N = 1 := by
      ext
      simpa using congrArg Units.val (hpowN x.1 x.2)
    rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one hxN, pow_add]
  have hsurj : Function.Surjective eval := by
    let H : Subgroup Γ :=
      { carrier := Set.range eval
        one_mem' := ⟨0, heval_zero⟩
        mul_mem' := by
          rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
          exact ⟨c + d, heval_add c d⟩
        inv_mem' := by
          rintro _ ⟨c, rfl⟩
          refine ⟨-c, ?_⟩
          have h0 : eval (-c) * eval c = 1 := by
            rw [← heval_add, neg_add_cancel, heval_zero]
          exact eq_inv_of_mul_eq_one_left h0 }
    have hH_top : H = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y.1 ∈ Subgroup.closure (S : Set (TruncPolyRing F m)ˣ) := y.2
      let H' : Subgroup (TruncPolyRing F m)ˣ := Subgroup.map Γ.subtype H
      suffices y.1 ∈ H' by
        rcases this with ⟨z, hz, hzy⟩
        have : z = y := Subtype.ext hzy
        rwa [← this]
      have hle : Γ ≤ H' := by
        rw [Subgroup.closure_le]
        intro g hg
        refine ⟨⟨g, Subgroup.subset_closure hg⟩, ?_, rfl⟩
        refine ⟨Pi.single ⟨g, hg⟩ (1 : ZMod N), ?_⟩
        have hgN : (⟨g, Subgroup.subset_closure hg⟩ : Γ) ^ N = 1 := by
          ext
          simpa using congrArg Units.val (hpowN g hg)
        simp only [eval]
        rw [Finset.prod_eq_single ⟨g, hg⟩]
        · simp only [Pi.single_eq_same]
          by_cases hN1 : N = 1
          · have hg1 : (⟨g, Subgroup.subset_closure hg⟩ : Γ) = 1 := by
              rw [hN1, pow_one] at hgN
              exact hgN
            rw [hg1, one_pow]
          · have : Fact (1 < N) := ⟨by omega⟩
            rw [ZMod.val_one, pow_one]
        · intro x _ hx
          simp [Pi.single_eq_of_ne hx]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact hle hy
    intro y
    have hyH : y ∈ H := hH_top ▸ Subgroup.mem_top y
    exact hyH
  calc
    Nat.card Γ ≤ Nat.card (S → ZMod N) := Nat.card_le_card_of_surjective eval hsurj
    _ = N ^ S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- **Proposition C(a), Part 3**: Every `r`-generator subgroup `Γ = Subgroup.closure S`
of 1-units in `(F[t]/(t^m))ˣ` (`r ≥ 1, m ≥ 1`) satisfies both
`Nat.card Γ ≤ (p ^ Nat.clog p m) ^ r` and `Nat.card Γ < (p * m) ^ r`. -/
theorem frobenius_r_gen_card_lt_pm {F : Type*} [CommRing F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (S : Finset (TruncPolyRing F m)ˣ) (hcard : S.card = r)
    (hS : ∀ g ∈ S, ∃ h : TruncPolyRing F m, (g : TruncPolyRing F m) = 1 + tVar F m * h) :
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) ≤ (p ^ Nat.clog p m) ^ r ∧
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) < (p * m) ^ r := by
  have hle : Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) ≤
      (p ^ Nat.clog p m) ^ r := by
    rw [← hcard]
    exact frobenius_r_gen_card_le p hp m S hS
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  exact Nat.pow_lt_pow_left (pow_clog_lt_mul hp.one_lt hm) (by omega)

/-- **Proposition C(a), Part 4**: Zero upper box dimension asymptotic:
`lim_{m → ∞} (r * log (p * m)) / (m * log Q) = 0`. -/
theorem frobenius_box_dim_zero (r p Q : ℕ) (hp : 0 < p) (hQ : 2 ≤ Q) :
    Filter.Tendsto
      (fun m : ℕ => ((r : ℝ) * Real.log ((p : ℝ) * (m : ℝ))) / ((m : ℝ) * Real.log (Q : ℝ)))
      Filter.atTop (nhds 0) := by
  have _hQ_log_pos : 0 < Real.log (Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hQ))
  have hlogm : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun m : ℕ => Real.log (p : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto
      (fun m : ℕ => ((r : ℝ) / Real.log (Q : ℝ)) *
        (Real.log (p : ℝ) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (hinv.add hlogm).const_mul ((r : ℝ) / Real.log (Q : ℝ))
    simpa using h0
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.log_mul hp_pos.ne' hm_pos.ne']
  ring

/-! ## Shared Truncated Polynomial Ring Basis & Coefficient Infrastructure -/

/-- The polynomial `∑ i : Fin m, C (v i) * X ^ i.val` associated to a coefficient vector. -/
noncomputable def polyOfVec {F : Type*} [CommRing F] {m : ℕ} (v : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (v i) * (Polynomial.X : Polynomial F) ^ i.val

lemma coeff_polyOfVec {F : Type*} [CommRing F] {m : ℕ} (v : Fin m → F) (n : ℕ) :
    (polyOfVec v).coeff n = if h : n < m then v ⟨n, h⟩ else 0 := by
  classical
  change (Polynomial.lcoeff F n) (polyOfVec v) = _
  rw [polyOfVec, map_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [Polynomial.lcoeff_apply]
    · intro i _ hi
      have hne : n ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : n ≠ i.val := by omega
    simp [Polynomial.lcoeff_apply, hne]

lemma X_pow_dvd_of_coeff_eq_zero {F : Type*} [CommRing F] {m : ℕ} {P : Polynomial F}
    (hP : ∀ i < m, P.coeff i = 0) :
    (Polynomial.X : Polynomial F) ^ m ∣ P := by
  classical
  refine ⟨∑ i ∈ (Finset.range (P.natDegree + 1)).filter (fun i => m ≤ i),
      Polynomial.C (P.coeff i) * (Polynomial.X : Polynomial F) ^ (i - m), ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hmn
  · change P.coeff n = (Polynomial.lcoeff F (n - m)) _
    rw [map_sum]
    by_cases hle : n ≤ P.natDegree
    · rw [Finset.sum_eq_single n]
      · simp [Polynomial.lcoeff_apply]
      · intro i hi hne
        simp only [Finset.mem_filter] at hi
        have hsub : n - m ≠ i - m := by omega
        simp [Polynomial.lcoeff_apply, hsub]
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    · have hzero : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hsub : n - m ≠ i - m := by omega
      simp [Polynomial.lcoeff_apply, hsub]
  · exact hP n (by omega)

lemma mem_span_X_pow_iff {F : Type*} [CommRing F] {m : ℕ} {P : Polynomial F} :
    P ∈ Ideal.span {(Polynomial.X : Polynomial F) ^ m} ↔ ∀ i < m, P.coeff i = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨Q, rfl⟩ i hi
    rw [Polynomial.coeff_X_pow_mul']
    have hnot : ¬ m ≤ i := Nat.not_le_of_gt hi
    simp [hnot]
  · exact X_pow_dvd_of_coeff_eq_zero

/-- The coefficient-extraction `F`-linear map `R_m →ₗ[F] (Fin m → F)`. -/
noncomputable def truncCoeffVec (F : Type*) [CommRing F] (m : ℕ) :
    TruncPolyRing F m →ₗ[F] (Fin m → F) :=
  { toFun := Quotient.lift (fun (P : Polynomial F) (i : Fin m) => P.coeff i.val) (by
      intro P Q hPQ
      have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) P =
          Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) Q :=
        Quotient.sound hPQ
      have hsub : P - Q ∈ Ideal.span {(Polynomial.X : Polynomial F) ^ m} :=
        Ideal.Quotient.eq.mp hmk
      funext i
      have hi := (mem_span_X_pow_iff.mp hsub) i.val i.isLt
      rw [Polynomial.coeff_sub, sub_eq_zero] at hi
      exact hi)
    map_add' := fun x y => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
      funext i
      exact Polynomial.coeff_add P Q i.val
    map_smul' := fun c x => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsmul : c • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) P =
          Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) (Polynomial.C c * P) := by
        calc
          c • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) P
              = algebraMap F (TruncPolyRing F m) c *
                  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) P :=
            Algebra.smul_def c (truncMk F m P)
          _ = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) (Polynomial.C c) *
                Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) P := rfl
          _ = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m})
                (Polynomial.C c * P) := (map_mul _ _ _).symm
      rw [hsmul]
      funext i
      exact Polynomial.coeff_C_mul P }

@[simp]
lemma truncCoeffVec_truncMk {F : Type*} [CommRing F] (m : ℕ) (P : Polynomial F) (i : Fin m) :
    truncCoeffVec F m (truncMk F m P) i = P.coeff i.val := rfl

/-- Elementary geometric-series unit lemma: if `z ^ n = 0` then `1 + z` is a unit. -/
lemma isUnit_one_add_of_pow_eq_zero {R : Type*} [CommRing R] {z : R} {n : ℕ}
    (hz : z ^ n = 0) : IsUnit (1 + z) := by
  refine isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range n, (-z) ^ i, ?_⟩
  have hgeom : (∑ i ∈ Finset.range n, (-z) ^ i) * ((-z) - 1) = (-z) ^ n - 1 :=
    geom_sum_mul (-z) n
  have hneg : (-z) ^ n = 0 := by rw [neg_pow, hz, mul_zero]
  rw [hneg] at hgeom
  calc
    (1 + z) * ∑ i ∈ Finset.range n, (-z) ^ i
        = -((∑ i ∈ Finset.range n, (-z) ^ i) * ((-z) - 1)) := by ring
    _ = -(0 - 1) := by rw [hgeom]
    _ = 1 := by ring

/-- The canonical `F`-linear equivalence `R_m ≃ₗ[F] (Fin m → F)`. -/
noncomputable def truncPolyRingEquivFun (F : Type*) [CommRing F] (m : ℕ) :
    TruncPolyRing F m ≃ₗ[F] (Fin m → F) :=
  LinearEquiv.ofLinearMap
    (truncCoeffVec F m)
    { toFun := fun v => truncMk F m (polyOfVec v)
      map_add' := fun v w => by
        simp only [polyOfVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change truncMk F m (polyOfVec (c • v)) = c • truncMk F m (polyOfVec v)
        have hpoly : polyOfVec (c • v) = c • polyOfVec v := by
          simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
            Finset.smul_sum, Polynomial.smul_eq_C_mul]
        rw [hpoly]
        exact Submodule.Quotient.mk_smul (Ideal.span {(Polynomial.X : Polynomial F) ^ m}) c _ }
    (by
      ext v i
      simp [coeff_polyOfVec])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      change truncMk F m (polyOfVec (fun i : Fin m =>
        truncCoeffVec F m (truncMk F m P) i)) = truncMk F m P
      simp_rw [truncCoeffVec_truncMk]
      rw [← sub_eq_zero, ← map_sub]
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff]
      intro i hi
      rw [Polynomial.coeff_sub, coeff_polyOfVec]
      simp [hi])

/-- `Fintype` instance on `TruncPolyRing F m` whenever `F` is finite. -/
@[instance_reducible]
noncomputable def truncPolyRingFintype (F : Type*) [CommRing F] [Fintype F] (m : ℕ) :
    Fintype (TruncPolyRing F m) :=
  Fintype.ofEquiv (Fin m → F) (truncPolyRingEquivFun F m).symm.toEquiv

lemma natCard_truncPolyRing (F : Type*) [CommRing F] [Fintype F] (m : ℕ) :
    Nat.card (TruncPolyRing F m) = (Fintype.card F) ^ m := by
  rw [Nat.card_congr (truncPolyRingEquivFun F m).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

lemma truncCoeffVec_zero_eq_eval_zero {F : Type*} [CommRing F] {m : ℕ} (hm : 1 ≤ m) :
    ∃ φ : TruncPolyRing F m →+* F,
      ∀ x : TruncPolyRing F m, φ x = truncCoeffVec F m x ⟨0, hm⟩ := by
  refine ⟨Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial F) ^ m})
    (Polynomial.evalRingHom (0 : F)) ?_, ?_⟩
  · intro P hP
    have h0 := (mem_span_X_pow_iff.mp hP) 0 hm
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  · intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ P) =
      truncCoeffVec F m (truncMk F m P) ⟨0, hm⟩
    rw [Ideal.Quotient.lift_mk, truncCoeffVec_truncMk]
    exact (Polynomial.coeff_zero_eq_eval_zero P).symm

/-- For `m ≥ 1` over a field `F`, `x ∈ R_m` is a unit iff its constant term is nonzero. -/
lemma isUnit_truncPolyRing_iff {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (x : TruncPolyRing F m) :
    IsUnit x ↔ truncCoeffVec F m x ⟨0, hm⟩ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := truncCoeffVec_zero_eq_eval_zero (F := F) hm
  constructor
  · intro hx
    rw [← hφ x]
    exact (hx.map φ).ne_zero
  · intro hne
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change truncCoeffVec F m (truncMk F m P) ⟨0, hm⟩ ≠ 0 at hne
    rw [truncCoeffVec_truncMk] at hne
    set c : F := P.coeff 0
    have hc : c ≠ 0 := hne
    have hX : (Polynomial.X : Polynomial F) ∣ P - Polynomial.C c := by
      have h1 : (Polynomial.X : Polynomial F) ^ 1 ∣ P - Polynomial.C c :=
        X_pow_dvd_of_coeff_eq_zero fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp [c]
      simpa using h1
    rcases hX with ⟨Q, hQ⟩
    have hpow0 : (truncMk F m (Polynomial.C c⁻¹ * (P - Polynomial.C c))) ^ m = 0 := by
      rw [← map_pow]
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(Polynomial.C c⁻¹ * Q) ^ m, ?_⟩
      rw [hQ]
      ring
    have hu1 : IsUnit (1 + truncMk F m (Polynomial.C c⁻¹ * (P - Polynomial.C c))) :=
      isUnit_one_add_of_pow_eq_zero hpow0
    have huc : IsUnit (truncMk F m (Polynomial.C c)) :=
      (isUnit_iff_ne_zero.mpr hc).map ((truncMk F m).comp Polynomial.C)
    have heq : truncMk F m P =
        truncMk F m (Polynomial.C c) *
          (1 + truncMk F m (Polynomial.C c⁻¹ * (P - Polynomial.C c))) := by
      rw [mul_add, mul_one, ← map_mul, ← map_add]
      congr 1
      have hcc : Polynomial.C c * Polynomial.C c⁻¹ = (1 : Polynomial F) := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      calc
        P = Polynomial.C c + (P - Polynomial.C c) := by ring
        _ = Polynomial.C c + (Polynomial.C c * Polynomial.C c⁻¹) * (P - Polynomial.C c) := by
          rw [hcc, one_mul]
        _ = Polynomial.C c + Polynomial.C c * (Polynomial.C c⁻¹ * (P - Polynomial.C c)) := by ring
    change IsUnit (truncMk F m P)
    rw [heq]
    exact huc.mul hu1

lemma natCard_truncPolyRing_units (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (TruncPolyRing F m)ˣ = (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) := by
  classical
  let e1 : (TruncPolyRing F m)ˣ ≃ {x : TruncPolyRing F m // IsUnit x} :=
    { toFun := fun u => ⟨u.val, u.isUnit⟩
      invFun := fun x => x.2.unit
      left_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit)
      right_inv := fun x => Subtype.ext (IsUnit.unit_spec x.2) }
  let e2 : {x : TruncPolyRing F m // IsUnit x} ≃ {v : Fin m → F // v ⟨0, hm⟩ ≠ 0} :=
    { toFun := fun x =>
        ⟨truncPolyRingEquivFun F m x.1,
          by
            change truncCoeffVec F m x.1 ⟨0, hm⟩ ≠ 0
            exact (isUnit_truncPolyRing_iff hm x.1).mp x.2⟩
      invFun := fun v =>
        ⟨(truncPolyRingEquivFun F m).symm v.1,
          (isUnit_truncPolyRing_iff hm _).mpr (by
            have h := (truncPolyRingEquivFun F m).apply_symm_apply v.1
            change truncCoeffVec F m ((truncPolyRingEquivFun F m).symm v.1) ⟨0, hm⟩ ≠ 0
            have h0 : truncCoeffVec F m ((truncPolyRingEquivFun F m).symm v.1) ⟨0, hm⟩ =
                v.1 ⟨0, hm⟩ := congrFun h ⟨0, hm⟩
            rw [h0]
            exact v.2)⟩
      left_inv := fun x => Subtype.ext ((truncPolyRingEquivFun F m).symm_apply_apply x.1)
      right_inv := fun v => Subtype.ext ((truncPolyRingEquivFun F m).apply_symm_apply v.1) }
  let e3 : {v : Fin m → F // v ⟨0, hm⟩ ≠ 0} ≃ {a : F // a ≠ 0} × (Fin (m - 1) → F) :=
    { toFun := fun v =>
        (⟨v.1 ⟨0, hm⟩, v.2⟩, fun j : Fin (m - 1) => v.1 ⟨j.val + 1, by omega⟩)
      invFun := fun p =>
        ⟨fun i : Fin m =>
          if h : i.val = 0 then p.1.1 else p.2 ⟨i.val - 1, by omega⟩,
          by simp [p.1.2]⟩
      left_inv := fun v => by
        ext i
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext hi.symm)
        · simp only [hi, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (by dsimp; omega))
      right_inv := fun p => by
        ext
        · simp
        · rename_i j
          simp }
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have hne0 : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hne0]

/-- **Proposition C(a), General Unit-Group Frobenius Bound**: Over any finite field `F` of prime
characteristic `p`, every `r`-generator subgroup `H = Subgroup.closure S` of the full unit group
`(F[t]/(t^m))ˣ` (`m ≥ 1`, `r ≥ 1`, without restricting generators to 1-units) splits via the
constant-term homomorphism `eval₀ : R_mˣ →* Fˣ` and its 1-unit part, satisfying
`Nat.card H ≤ (|F| - 1) * (p ^ Nat.clog p m) ^ r < (|F| - 1) * (p * m) ^ r`. -/
theorem frobenius_general_units_r_gen_card_lt {F : Type*} [Field F] [Fintype F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (S : Finset (TruncPolyRing F m)ˣ) (hcard : S.card = r) :
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) ≤
      (Fintype.card F - 1) * (p ^ Nat.clog p m) ^ r ∧
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) <
      (Fintype.card F - 1) * (p * m) ^ r := by
  classical
  let _ : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
  obtain ⟨φ, hφ⟩ := truncCoeffVec_zero_eq_eval_zero (F := F) hm
  have hφ_alg : ∀ c : F, φ (algebraMap F (TruncPolyRing F m) c) = c := fun c => by
    rw [hφ]
    change truncCoeffVec F m (truncMk F m (Polynomial.C c)) ⟨0, hm⟩ = c
    rw [truncCoeffVec_truncMk, Polynomial.coeff_C_zero]
  let c0 : (TruncPolyRing F m)ˣ →* Fˣ := Units.map φ.toMonoidHom
  let inc : Fˣ →* (TruncPolyRing F m)ˣ :=
    Units.map (algebraMap F (TruncPolyRing F m)).toMonoidHom
  have hc0_inc : ∀ a : Fˣ, c0 (inc a) = a := fun a => Units.ext (hφ_alg a.1)
  let u1 : (TruncPolyRing F m)ˣ →* (TruncPolyRing F m)ˣ :=
    { toFun := fun g => g * (inc (c0 g))⁻¹
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, map_mul, mul_inv_rev, mul_comm (inc (c0 h))⁻¹]
        exact mul_mul_mul_comm g h (inc (c0 g))⁻¹ (inc (c0 h))⁻¹ }
  have hu1_one_unit : ∀ g : (TruncPolyRing F m)ˣ,
      ∃ h : TruncPolyRing F m, ((u1 g : (TruncPolyRing F m)ˣ) : TruncPolyRing F m) =
        1 + tVar F m * h := by
    intro g
    have hc0_u1 : c0 (u1 g) = 1 := by
      change c0 (g * (inc (c0 g))⁻¹) = 1
      rw [map_mul, map_inv, hc0_inc, mul_inv_cancel]
    have hcoeff0 : truncCoeffVec F m (u1 g : TruncPolyRing F m) ⟨0, hm⟩ = 1 := by
      rw [← hφ]
      exact congrArg Units.val hc0_u1
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (u1 g : TruncPolyRing F m)
    change truncMk F m P = (u1 g : TruncPolyRing F m) at hP
    have hP0 : P.coeff 0 = 1 := by
      simpa [← hP, truncCoeffVec_truncMk] using hcoeff0
    have hX : (Polynomial.X : Polynomial F) ∣ P - 1 := by
      have h1 : (Polynomial.X : Polynomial F) ^ 1 ∣ P - 1 :=
        X_pow_dvd_of_coeff_eq_zero fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp [hP0]
      simpa using h1
    rcases hX with ⟨Q, hQ⟩
    refine ⟨truncMk F m Q, ?_⟩
    rw [← hP]
    have hP_eq : P = 1 + Polynomial.X * Q := by
      calc
        P = 1 + (P - 1) := by ring
        _ = 1 + Polynomial.X * Q := by rw [hQ]
    rw [hP_eq, map_add, map_one, map_mul]
    rfl
  let S1 : Finset (TruncPolyRing F m)ˣ := S.image u1
  let H := Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)
  let H1 := Subgroup.closure (S1 : Set (TruncPolyRing F m)ˣ)
  have hu1_mem : ∀ g ∈ H, u1 g ∈ H1 := by
    have hle : H ≤ H1.comap u1 := by
      rw [Subgroup.closure_le]
      intro g hg
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem u1 hg))
    exact fun g hg => hle hg
  let ψ : H → Fˣ × H1 := fun g => (c0 g.1, ⟨u1 g.1, hu1_mem g.1 g.2⟩)
  have hψ_inj : Function.Injective ψ := by
    intro g h hgh
    have hc : c0 g.1 = c0 h.1 := congrArg Prod.fst hgh
    have hu : u1 g.1 = u1 h.1 := congrArg (fun p => p.2.1) hgh
    apply Subtype.ext
    calc
      g.1 = u1 g.1 * inc (c0 g.1) := by simp [u1]
      _ = u1 h.1 * inc (c0 h.1) := by rw [hu, hc]
      _ = h.1 := by simp [u1]
  have hS1_units : ∀ g ∈ S1, ∃ h : TruncPolyRing F m, (g : TruncPolyRing F m) = 1 + tVar F m * h := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩
    exact hu1_one_unit x
  have hH1_le : Nat.card H1 ≤ (p ^ Nat.clog p m) ^ r := by
    have h1 := frobenius_r_gen_card_le p hp m S1 hS1_units
    have hcard_le : S1.card ≤ r := hcard ▸ Finset.card_image_le
    exact le_trans h1 (Nat.pow_le_pow_right (pow_pos hp.pos _) hcard_le)
  have hle : Nat.card H ≤ (Fintype.card F - 1) * (p ^ Nat.clog p m) ^ r := by
    calc
      Nat.card H ≤ Nat.card (Fˣ × H1) := Nat.card_le_card_of_injective ψ hψ_inj
      _ = Nat.card Fˣ * Nat.card H1 := Nat.card_prod Fˣ H1
      _ = (Fintype.card F - 1) * Nat.card H1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units]
      _ ≤ (Fintype.card F - 1) * (p ^ Nat.clog p m) ^ r :=
        Nat.mul_le_mul_left _ hH1_le
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  have hF_sub_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (pow_clog_lt_mul hp.one_lt hm) (by omega)) hF_sub_pos

/-! ## Section 2: Proposition C(b) — Explicit `u = 1 + t^2` Subfield Slicing & Projection Counterexample -/

/-- The polynomial substitution `P(t) ↦ P(t^2)`. -/
noncomputable def sqPolyHom (F : Type*) [CommRing F] : Polynomial F →+* Polynomial F :=
  Polynomial.eval₂RingHom Polynomial.C ((Polynomial.X : Polynomial F) ^ 2)

lemma sqPolyHom_X (F : Type*) [CommRing F] :
    sqPolyHom F Polynomial.X = (Polynomial.X : Polynomial F) ^ 2 := by
  simp [sqPolyHom]

lemma sqPolyHom_C (F : Type*) [CommRing F] (c : F) :
    sqPolyHom F (Polynomial.C c) = Polynomial.C c := by
  simp [sqPolyHom]

lemma coeff_sqPolyHom {F : Type*} [CommRing F] (P : Polynomial F) (n : ℕ) :
    (sqPolyHom F P).coeff n = if n % 2 = 0 then P.coeff (n / 2) else 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hP, hQ]
    split_ifs <;> simp
  | monomial d a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, sqPolyHom_C, sqPolyHom_X,
      ← pow_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hiff : n = 2 * d ↔ n / 2 = d := by omega
      simp [hiff]
    · simp only [hev, ↓reduceIte]
      have hne : n ≠ 2 * d := by omega
      simp [hne]

/-- The canonical embedding `R_k = F[t]/(t^k) →+* R_{2k} = F[t]/(t^{2k})` sending `t ↦ t^2`. -/
noncomputable def evenHom (F : Type*) [CommRing F] (k : ℕ) :
    TruncPolyRing F k →+* TruncPolyRing F (2 * k) :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial F) ^ k})
    ((truncMk F (2 * k)).comp (sqPolyHom F))
    (by
      intro P hP
      rw [RingHom.comp_apply]
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff]
      intro i hi
      rw [coeff_sqPolyHom]
      split_ifs with hev
      · exact (mem_span_X_pow_iff.mp hP) (i / 2) (by omega)
      · rfl)

lemma evenHom_truncMk {F : Type*} [CommRing F] (k : ℕ) (P : Polynomial F) :
    evenHom F k (truncMk F k P) = truncMk F (2 * k) (sqPolyHom F P) := rfl

lemma evenHom_tVar (F : Type*) [CommRing F] (k : ℕ) :
    evenHom F k (tVar F k) = (tVar F (2 * k)) ^ 2 := by
  change truncMk F (2 * k) (sqPolyHom F Polynomial.X) = (truncMk F (2 * k) Polynomial.X) ^ 2
  rw [sqPolyHom_X, map_pow]

lemma evenHom_injective (F : Type*) [CommRing F] (k : ℕ) :
    Function.Injective (evenHom F k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  change truncMk F (2 * k) (sqPolyHom F P) = 0 at hx
  change Ideal.Quotient.mk _ _ = 0 at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff] at hx
  change Ideal.Quotient.mk _ _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff]
  intro j hj
  have h2j := hx (2 * j) (by omega)
  rw [coeff_sqPolyHom] at h2j
  have hev : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simpa [hev, hdiv] using h2j

/-- The even-degree subring `F[t^2]/(t^{2k}) ⊆ F[t]/(t^{2k})`. -/
noncomputable def evenSubring (F : Type*) [CommRing F] (k : ℕ) :
    Subring (TruncPolyRing F (2 * k)) :=
  (evenHom F k).range

/-- Canonical ring isomorphism `R_k ≃+* evenSubring F k`. -/
noncomputable def evenSubringEquiv (F : Type*) [CommRing F] (k : ℕ) :
    TruncPolyRing F k ≃+* evenSubring F k :=
  RingEquiv.ofBijective (evenHom F k).rangeRestrict
    ⟨fun _ _ hab => evenHom_injective F k (congrArg Subtype.val hab),
     (evenHom F k).rangeRestrict_surjective⟩

/-- **Proposition C(b), Part 1**: Over a nontrivial commutative ring `F` of prime
characteristic `p`, for every `k ≥ 1`, the multiplicative order of `1 + t^2` in
`R_{2k} = F[t]/(t^{2k})` is exactly `p ^ Nat.clog p k` (growing unboundedly as `k → ∞`). -/
theorem u_one_plus_t2_exact_order {F : Type*} [CommRing F] [Nontrivial F] (p : ℕ)
    (hp : p.Prime) [CharP F p] (k : ℕ) (_hk : 1 ≤ k) :
    orderOf (1 + (tVar F (2 * k)) ^ 2) = p ^ Nat.clog p k := by
  have heq : 1 + (tVar F (2 * k)) ^ 2 = (evenHom F k).toMonoidHom (1 + tVar F k) := by
    change 1 + (tVar F (2 * k)) ^ 2 = evenHom F k (1 + tVar F k)
    rw [map_add, map_one, evenHom_tVar]
  rw [heq, orderOf_injective (evenHom F k).toMonoidHom (evenHom_injective F k)]
  exact frobenius_one_plus_t_exact_order p hp k

/-- **Proposition C(b), Part 2**: When `F` is finite, `evenSubring F k` has exact cardinality
`|F|^k` (half-dimension `k / (2k) = 1/2` inside `R_{2k}` of cardinality `|F|^{2k}`). -/
theorem even_subring_card (F : Type*) [CommRing F] [Fintype F] (k : ℕ) :
    Nat.card (evenSubring F k) = (Fintype.card F) ^ k := by
  rw [← Nat.card_congr (evenSubringEquiv F k).toEquiv]
  exact natCard_truncPolyRing F k

/-- Exact unit cardinality of `evenSubring F k` over a finite field `F` (`k ≥ 1`):
`(|F| - 1) * |F|^(k - 1)`. -/
theorem even_subring_units_card (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (evenSubring F k)ˣ = (Fintype.card F - 1) * (Fintype.card F) ^ (k - 1) := by
  rw [← Nat.card_congr (Units.mapEquiv (evenSubringEquiv F k).toMulEquiv).toEquiv]
  exact natCard_truncPolyRing_units F hk

/-- **Proposition C(b), Part 3**: For `λ₂ = t^2 (1 + t^2)` in `R_{2k}`, the even subring
`evenSubring F k` is EXACTLY invariant under the affine IFS `{x ↦ λ₂ * x + c | c ∈ F}`:
`y ∈ evenSubring F k ↔ ∃ x ∈ evenSubring F k, ∃ c : F, y = λ₂ * x + c`. -/
theorem even_subring_ifs_invariant (F : Type*) [CommRing F] (k : ℕ)
    (y : TruncPolyRing F (2 * k)) :
    let lam2 : TruncPolyRing F (2 * k) := (tVar F (2 * k)) ^ 2 * (1 + (tVar F (2 * k)) ^ 2)
    y ∈ evenSubring F k ↔
      ∃ x ∈ evenSubring F k, ∃ c : F,
        y = lam2 * x + algebraMap F (TruncPolyRing F (2 * k)) c := by
  intro lam2
  have hlam2_eq : lam2 = evenHom F k (tVar F k * (1 + tVar F k)) := by
    simp only [lam2, map_mul, map_add, map_one, evenHom_tVar]
  have hlam2_mem : lam2 ∈ evenSubring F k := ⟨tVar F k * (1 + tVar F k), hlam2_eq.symm⟩
  have hC_mem : ∀ c : F, algebraMap F (TruncPolyRing F (2 * k)) c ∈ evenSubring F k := by
    intro c
    refine ⟨truncMk F k (Polynomial.C c), ?_⟩
    rw [evenHom_truncMk, sqPolyHom_C]
    rfl
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    set c : F := P.coeff 0
    have hX : (Polynomial.X : Polynomial F) ∣ P - Polynomial.C c := by
      have h1 : (Polynomial.X : Polynomial F) ^ 1 ∣ P - Polynomial.C c :=
        X_pow_dvd_of_coeff_eq_zero fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp [c]
      simpa using h1
    rcases hX with ⟨Q, hQ⟩
    have hu : IsUnit (1 + tVar F k) :=
      isUnit_one_add_of_pow_eq_zero (tVar_pow_eq_zero (F := F) (m := k) (k := k) le_rfl)
    obtain ⟨u, hu_eq⟩ := hu
    let x0 : TruncPolyRing F k := (u⁻¹ : (TruncPolyRing F k)ˣ).val * truncMk F k Q
    refine ⟨evenHom F k x0, ⟨x0, rfl⟩, c, ?_⟩
    have hz_eq : truncMk F k P =
        tVar F k * (1 + tVar F k) * x0 + truncMk F k (Polynomial.C c) := by
      have hP : P = Polynomial.X * Q + Polynomial.C c := by
        calc
          P = (P - Polynomial.C c) + Polynomial.C c := by ring
          _ = Polynomial.X * Q + Polynomial.C c := by rw [hQ]
      have hmul : (1 + tVar F k) * (u⁻¹ : (TruncPolyRing F k)ˣ).val = 1 := by
        rw [← hu_eq]
        exact Units.mul_inv u
      calc
        truncMk F k P = truncMk F k (Polynomial.X * Q + Polynomial.C c) := by rw [hP]
        _ = tVar F k * truncMk F k Q + truncMk F k (Polynomial.C c) := by
          simp [tVar, map_add, map_mul]
        _ = tVar F k * ((1 + tVar F k) * (u⁻¹ : (TruncPolyRing F k)ˣ).val) * truncMk F k Q +
              truncMk F k (Polynomial.C c) := by rw [hmul, mul_one]
        _ = tVar F k * (1 + tVar F k) * x0 + truncMk F k (Polynomial.C c) := by
          simp only [x0]; ring
    change evenHom F k (truncMk F k P) = _
    rw [hz_eq, map_add, map_mul, ← hlam2_eq]
    congr 1
    rw [evenHom_truncMk, sqPolyHom_C]
    rfl
  · rintro ⟨x, hx, c, rfl⟩
    exact (evenSubring F k).add_mem ((evenSubring F k).mul_mem hlam2_mem hx) (hC_mem c)

/-- Discrete additive convolution `(μ * ν)(z) = ∑ x, μ(x) * ν(z - x)` on a finite additive group. -/
def discreteConv {R : Type*} [Fintype R] [AddCommGroup R] (μ ν : R → ℝ) (z : R) : ℝ :=
  ∑ x : R, μ x * ν (z - x)

/-- Pushforward of a discrete measure `ν` on `R` under multiplication by `s : R` (`S_s`). -/
def scalePushforward {R : Type*} [Fintype R] [DecidableEq R] [Mul R]
    (s : R) (ν : R → ℝ) (y : R) : ℝ :=
  ∑ b : R, if s * b = y then ν b else 0

/-- Discrete Rényi `q`-entropy `H_q(μ) = (1 / (1 - q)) * log (∑ x, μ(x)^q)`. -/
noncomputable def charpRenyiEntropy {R : Type*} [Fintype R] (q : ℝ) (μ : R → ℝ) : ℝ :=
  (1 / (1 - q)) * Real.log (∑ x : R, (μ x) ^ q)

/-- Uniform probability measure supported on `evenSubring F k ⊆ R_{2k}`. -/
noncomputable def unifEven (F : Type*) [CommRing F] [Fintype F] (k : ℕ) :
    TruncPolyRing F (2 * k) → ℝ := by
  classical
  exact fun a => if a ∈ evenSubring F k then (1 : ℝ) / ((Fintype.card F : ℝ) ^ k) else 0

/-- **Proposition C(b), Part 4**: Explicit `u = 1 + t^2` Full-Slice & Self-Convolution
Counterexample over any finite field `F` and `k ≥ 1`:
1. There are `(|F| - 1) * |F|^(k - 1)` unit slopes `θ ∈ (evenSubring F k)ˣ` (half-dimension);
2. For EVERY unit `θ ∈ (evenSubring F k)ˣ` and EVERY `x ∈ evenSubring F k`, the affine slice
   `{a ∈ evenSubring F k | ∃ b ∈ evenSubring F k, a = θ * b + x}` equals ALL of
   `evenSubring F k` (cardinality `|F|^k`, dim `1/2 > 0`);
3. Convolving `unifEven F k` with `S_θ (unifEven F k)` reproduces `unifEven F k` identically;
4. For every `q > 0` with `q ≠ 1`, the Rényi `q`-entropy of this convolution is exactly
   `k * log |F|`, giving normalized Rényi dimension `k * log |F| / (2k * log |F|) = 1/2 < 1`. -/
theorem even_subring_full_slice_counterexample (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) :
    letI : Fintype (TruncPolyRing F (2 * k)) := truncPolyRingFintype F (2 * k)
    letI : DecidableEq (TruncPolyRing F (2 * k)) := Classical.decEq _
    Nat.card (evenSubring F k)ˣ = (Fintype.card F - 1) * (Fintype.card F) ^ (k - 1) ∧
    (∀ (θ : (evenSubring F k)ˣ) (x : TruncPolyRing F (2 * k)), x ∈ evenSubring F k →
      {a : TruncPolyRing F (2 * k) |
        a ∈ evenSubring F k ∧ ∃ b ∈ evenSubring F k, a = θ.1.1 * b + x} =
        (evenSubring F k : Set (TruncPolyRing F (2 * k)))) ∧
    (∀ θ : (evenSubring F k)ˣ,
      discreteConv (unifEven F k) (scalePushforward θ.1.1 (unifEven F k)) =
        unifEven F k) ∧
    (∀ (θ : (evenSubring F k)ˣ) (q : ℝ), 0 < q → q ≠ 1 →
      charpRenyiEntropy q
        (discreteConv (unifEven F k) (scalePushforward θ.1.1 (unifEven F k))) =
        (k : ℝ) * Real.log (Fintype.card F : ℝ) ∧
      charpRenyiEntropy q
        (discreteConv (unifEven F k) (scalePushforward θ.1.1 (unifEven F k))) /
          ((2 * (k : ℝ)) * Real.log (Fintype.card F : ℝ)) = 1 / 2) := by
  classical
  let _ : Fintype (TruncPolyRing F (2 * k)) := truncPolyRingFintype F (2 * k)
  let _ : DecidableEq (TruncPolyRing F (2 * k)) := Classical.decEq _
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos hF_pos k
  have hF_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hlogF_pos : (0 : ℝ) < Real.log (Fintype.card F : ℝ) :=
    Real.log_pos (by exact_mod_cast hF_gt1)
  have hcard_filter :
      (Finset.univ.filter (fun a : TruncPolyRing F (2 * k) => a ∈ evenSubring F k)).card =
        (Fintype.card F) ^ k := by
    have h1 : (Finset.univ.filter (fun a : TruncPolyRing F (2 * k) => a ∈ evenSubring F k)).card =
        Fintype.card (evenSubring F k) := by
      simpa using (Fintype.card_subtype (fun a : TruncPolyRing F (2 * k) => a ∈ evenSubring F k)).symm
    rw [h1, ← Nat.card_eq_fintype_card, even_subring_card]
  have hconv : ∀ θ : (evenSubring F k)ˣ,
      discreteConv (unifEven F k) (scalePushforward θ.1.1 (unifEven F k)) = unifEven F k := by
    intro θ
    have hscale : scalePushforward θ.1.1 (unifEven F k) = unifEven F k := by
      funext y
      have hθ_inv_mul : θ.1.1 * (θ⁻¹ : (evenSubring F k)ˣ).1.1 = 1 :=
        congrArg Subtype.val (Units.mul_inv θ)
      have hθ_mul_inv : (θ⁻¹ : (evenSubring F k)ˣ).1.1 * θ.1.1 = 1 :=
        congrArg Subtype.val (Units.inv_mul θ)
      have huniq : ∀ b : TruncPolyRing F (2 * k),
          θ.1.1 * b = y ↔ b = (θ⁻¹ : (evenSubring F k)ˣ).1.1 * y := by
        intro b
        constructor
        · intro hb
          calc
            b = 1 * b := (one_mul b).symm
            _ = ((θ⁻¹ : (evenSubring F k)ˣ).1.1 * θ.1.1) * b := by rw [hθ_mul_inv]
            _ = (θ⁻¹ : (evenSubring F k)ˣ).1.1 * (θ.1.1 * b) := by rw [mul_assoc]
            _ = (θ⁻¹ : (evenSubring F k)ˣ).1.1 * y := by rw [hb]
        · intro hb
          rw [hb, ← mul_assoc, hθ_inv_mul, one_mul]
      simp only [scalePushforward, huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmem : (θ⁻¹ : (evenSubring F k)ˣ).1.1 * y ∈ evenSubring F k ↔ y ∈ evenSubring F k := by
        constructor
        · intro h
          have h2 := (evenSubring F k).mul_mem θ.1.2 h
          rwa [← mul_assoc, hθ_inv_mul, one_mul] at h2
        · intro h
          exact (evenSubring F k).mul_mem (θ⁻¹ : (evenSubring F k)ˣ).1.2 h
      unfold unifEven
      exact if_congr hmem rfl rfl
    rw [hscale]
    funext z
    simp only [discreteConv, unifEven]
    by_cases hz : z ∈ evenSubring F k
    · simp only [hz, ↓reduceIte]
      have hterm : ∀ x : TruncPolyRing F (2 * k),
          (if x ∈ evenSubring F k then (1 : ℝ) / (Fintype.card F : ℝ) ^ k else 0) *
            (if z - x ∈ evenSubring F k then (1 : ℝ) / (Fintype.card F : ℝ) ^ k else 0) =
          if x ∈ evenSubring F k then
            ((1 : ℝ) / (Fintype.card F : ℝ) ^ k) * ((1 : ℝ) / (Fintype.card F : ℝ) ^ k)
          else 0 := by
        intro x
        by_cases hx : x ∈ evenSubring F k
        · have hzx : z - x ∈ evenSubring F k := (evenSubring F k).sub_mem hz hx
          split_ifs
          rfl
        · split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_filter]
      push_cast
      field_simp [hFk_pos.ne']
    · simp only [hz, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ evenSubring F k
      · have hzx : z - x ∉ evenSubring F k := by
          intro hsub
          have := (evenSubring F k).add_mem hsub hx
          rw [sub_add_cancel] at this
          exact hz this
        split_ifs
        simp
      · split_ifs <;> simp
  refine ⟨even_subring_units_card F hk, ?_, hconv, ?_⟩
  · intro θ x hx
    ext a
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · exact fun h => h.1
    · intro ha
      refine ⟨ha, (θ⁻¹ : (evenSubring F k)ˣ).1.1 * (a - x),
        (evenSubring F k).mul_mem (θ⁻¹ : (evenSubring F k)ˣ).1.2
          ((evenSubring F k).sub_mem ha hx), ?_⟩
      have hθ_inv_mul : θ.1.1 * (θ⁻¹ : (evenSubring F k)ˣ).1.1 = 1 :=
        congrArg Subtype.val (Units.mul_inv θ)
      rw [← mul_assoc, hθ_inv_mul, one_mul, sub_add_cancel]
  · intro θ q hq_pos hq_ne1
    rw [hconv θ]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq_ne1)
    have hsum : ∑ x : TruncPolyRing F (2 * k), (unifEven F k x) ^ q =
        ((Fintype.card F : ℝ) ^ k) ^ (1 - q) := by
      have hterm : ∀ x : TruncPolyRing F (2 * k),
          (unifEven F k x) ^ q =
            if x ∈ evenSubring F k then ((1 : ℝ) / (Fintype.card F : ℝ) ^ k) ^ q else 0 := by
        intro x
        unfold unifEven
        by_cases hx : x ∈ evenSubring F k
        · split_ifs
          rfl
        · split_ifs
          exact Real.zero_rpow hq_pos.ne'
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_filter]
      push_cast
      rw [one_div, Real.inv_rpow hFk_pos.le, ← Real.rpow_neg hFk_pos.le]
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one ((Fintype.card F : ℝ) ^ k)]
      rw [← Real.rpow_add hFk_pos, sub_eq_add_neg]
    have hrenyi : charpRenyiEntropy q (unifEven F k) = (k : ℝ) * Real.log (Fintype.card F : ℝ) := by
      rw [charpRenyiEntropy, hsum, Real.log_rpow hFk_pos, Real.log_pow]
      field_simp [h1q]
    refine ⟨hrenyi, ?_⟩
    rw [hrenyi]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne, hlogF_pos.ne']

/-! ## Section 3: Proposition C(c) — Exact Non-Commutative Affine Orbit Valuation Dichotomy & Exact `m`-Step Haar Mixing -/

/-- Orthogonal/linear projection `π_θ(x, y) = x + θ * y` along slope `θ`. -/
def projSlope {R : Type*} [CommRing R] (θ : R) (p : R × R) : R :=
  p.1 + θ * p.2

/-- Upper-triangular shear-contraction map `M_c(x, y) = (λ₁ x + λ₁ c y, λ₂ y)`. -/
def skewAffineMap {R : Type*} [CommRing R] (lam1 lam2 c : R) (p : R × R) : R × R :=
  (lam1 * p.1 + lam1 * c * p.2, lam2 * p.2)

/-- **Proposition C(c), Part 1 — Exact Skew-Product Projection Equivariance**:
For `M_c(x, y) = (λ₁ x + λ₁ c y, λ₂ y)` with `λ₁ = u * λ₂` (`u ∈ Rˣ`),
`π_θ(M_c(x, y)) = λ₁ * π_{u⁻¹ * θ + c}(x, y)`. -/
theorem affine_skew_projection_equivariance {R : Type*} [CommRing R]
    (u : Rˣ) (lam2 c θ : R) (p : R × R) :
    let lam1 : R := (u : R) * lam2
    projSlope θ (skewAffineMap lam1 lam2 c p) =
      lam1 * projSlope ((u⁻¹ : Rˣ).val * θ + c) p := by
  intro lam1
  simp only [projSlope, skewAffineMap, lam1]
  have hu : (u : R) * (u⁻¹ : Rˣ).val = 1 := Units.mul_inv u
  calc
    (u : R) * lam2 * p.1 + (u : R) * lam2 * c * p.2 + θ * (lam2 * p.2)
        = (u : R) * lam2 * p.1 + (u : R) * lam2 * c * p.2 +
            ((u : R) * (u⁻¹ : Rˣ).val) * θ * (lam2 * p.2) := by rw [hu, one_mul]
    _ = (u : R) * lam2 * (p.1 + ((u⁻¹ : Rˣ).val * θ + c) * p.2) := by ring

private lemma lt_ceil_div_iff {m d j : ℕ} (hd : 1 ≤ d) :
    j < (m + d - 1) / d ↔ j * d < m := by
  have hd0 : 0 < d := hd
  constructor
  · intro hj
    have h1 : (j + 1) * d ≤ m + d - 1 :=
      le_trans (Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj))
        (Nat.div_mul_le_self (m + d - 1) d)
    rw [Nat.add_mul, one_mul] at h1
    omega
  · intro hj
    have h1 : (j + 1) * d ≤ m + d - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    have h2 : j + 1 ≤ (m + d - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr h1
    omega

private lemma ceil_div_le_self {m d : ℕ} (hd : 1 ≤ d) :
    (m + d - 1) / d ≤ m := by
  by_contra h
  push Not at h
  have hlt : m * d < m := (lt_ceil_div_iff hd).mp h
  have hge : m ≤ m * d := Nat.le_mul_of_pos_right m hd
  omega

private lemma truncCoeffVec_tVar_pow_mul {F : Type*} [CommRing F] {m : ℕ}
    (k : ℕ) (y : TruncPolyRing F m) (i : Fin m) :
    truncCoeffVec F m ((tVar F m) ^ k * y) i =
      if h : k ≤ i.val then truncCoeffVec F m y ⟨i.val - k, by omega⟩ else 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  have heq : (tVar F m) ^ k * truncMk F m P = truncMk F m ((Polynomial.X : Polynomial F) ^ k * P) := by
    rw [tVar, ← map_pow, ← map_mul]
  change truncCoeffVec F m ((tVar F m) ^ k * truncMk F m P) i = _
  rw [heq, truncCoeffVec_truncMk, Polynomial.coeff_X_pow_mul']
  split_ifs with h <;> rfl

private lemma span_shift_pow_le {F : Type*} [Field F] {m : ℕ}
    (c : F) (x : TruncPolyRing F m) :
    Submodule.span F (Set.range (fun j : Fin m => (algebraMap F (TruncPolyRing F m) c + x) ^ j.val)) ≤
      Submodule.span F (Set.range (fun j : Fin m => x ^ j.val)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [add_comm, add_pow]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi_lt : i < m := by
    rw [Finset.mem_range] at hi
    omega
  have hterm :
      x ^ i * (algebraMap F (TruncPolyRing F m) c) ^ (j.val - i) *
          (j.val.choose i : TruncPolyRing F m) =
        (c ^ (j.val - i) * (j.val.choose i : F)) • x ^ i := by
    have hdef : (c ^ (j.val - i) * (j.val.choose i : F)) • x ^ i =
        algebraMap F (TruncPolyRing F m) (c ^ (j.val - i) * (j.val.choose i : F)) * x ^ i :=
      Algebra.smul_def (c ^ (j.val - i) * (j.val.choose i : F)) (x ^ i)
    rw [hdef, map_mul, map_pow, map_natCast]
    ring
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi_lt⟩, rfl⟩)

/-- **Proposition C(c), Part 2 — Exact Non-Commutative Affine Orbit Valuation Dichotomy**:
If `v = 1 + w ∈ R_m` with `w = t^d * α`, `d ≥ 1`, and `IsUnit α` (exact valuation `v_t(v - 1) = d`),
then `Submodule.span F (Set.range (fun j : Fin m => v ^ j.val))` has exact `F`-dimension
`⌈m / d⌉ = (m + d - 1) / d`. -/
theorem affine_powers_span_dim_eq_ceil_div {F : Type*} [Field F] {m d : ℕ} (hd : 1 ≤ d)
    {v w α : TruncPolyRing F m} (hv : v = 1 + w) (hw : w = (tVar F m) ^ d * α)
    (hα : IsUnit α) :
    Module.finrank F (Submodule.span F (Set.range (fun j : Fin m => v ^ j.val))) =
      (m + d - 1) / d := by
  set K := (m + d - 1) / d
  have hKm : K ≤ m := ceil_div_le_self hd
  have hspan1 :
      Submodule.span F (Set.range (fun j : Fin m => v ^ j.val)) =
        Submodule.span F (Set.range (fun j : Fin m => w ^ j.val)) := by
    rw [hv]
    apply le_antisymm
    · have h1 := span_shift_pow_le (F := F) (m := m) (1 : F) w
      simpa [map_one] using h1
    · have h2 := span_shift_pow_le (F := F) (m := m) (-1 : F) (1 + w)
      have hw_eq : algebraMap F (TruncPolyRing F m) (-1 : F) + (1 + w) = w := by
        rw [map_neg, map_one]; ring
      simpa [hw_eq] using h2
  have hspan2 :
      Submodule.span F (Set.range (fun j : Fin m => w ^ j.val)) =
        Submodule.span F (Set.range (fun j : Fin K => w ^ j.val)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      by_cases hj : j.val < K
      · exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      · have hmd : m ≤ j.val * d := by
          by_contra hlt
          push Not at hlt
          exact hj ((lt_ceil_div_iff hd).mpr hlt)
        have hw0 : w ^ j.val = 0 := by
          rw [hw, mul_pow, ← pow_mul, mul_comm d j.val, tVar_pow_eq_zero hmd, zero_mul]
        rw [hw0]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      exact Submodule.subset_span ⟨⟨j.val, lt_of_lt_of_le j.isLt hKm⟩, rfl⟩
  have hli : LinearIndependent F (fun j : Fin K => w ^ j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hall : ∀ n : ℕ, (hn : n < K) → g ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        have hnd : n * d < m := (lt_ceil_div_iff hd).mp hn
        have hm1 : 1 ≤ m := by omega
        have hcoeff0 :
            truncCoeffVec F m (∑ j : Fin K, g j • w ^ j.val) ⟨n * d, hnd⟩ = 0 := by
          rw [hg, map_zero]
          rfl
        rw [map_sum] at hcoeff0
        have hsum_apply :
            (∑ j : Fin K, truncCoeffVec F m (g j • w ^ j.val)) ⟨n * d, hnd⟩ =
              ∑ j : Fin K, g j * truncCoeffVec F m (w ^ j.val) ⟨n * d, hnd⟩ := by
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        rw [hsum_apply] at hcoeff0
        rw [Finset.sum_eq_single ⟨n, hn⟩] at hcoeff0
        · have hw_pow : w ^ n = (tVar F m) ^ (n * d) * α ^ n := by
            rw [hw, mul_pow, ← pow_mul, mul_comm d n]
          rw [hw_pow, truncCoeffVec_tVar_pow_mul] at hcoeff0
          simp only [le_refl, ↓reduceDIte] at hcoeff0
          have hidx : (⟨n * d - n * d, by omega⟩ : Fin m) = ⟨0, hm1⟩ := by
            ext; simp
          rw [hidx] at hcoeff0
          have hunit : truncCoeffVec F m (α ^ n) ⟨0, hm1⟩ ≠ 0 :=
            (isUnit_truncPolyRing_iff hm1 (α ^ n)).mp (hα.pow n)
          exact (mul_eq_zero.mp hcoeff0).resolve_right hunit
        · intro j _ hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · rw [ih j.val hlt j.isLt, zero_mul]
          · have hw_pow : w ^ j.val = (tVar F m) ^ (j.val * d) * α ^ j.val := by
              rw [hw, mul_pow, ← pow_mul, mul_comm d j.val]
            rw [hw_pow, truncCoeffVec_tVar_pow_mul]
            have hnotle : ¬ j.val * d ≤ n * d := by
              have hlt_mul : n * d < j.val * d := Nat.mul_lt_mul_of_pos_right hgt hd
              omega
            simp only [hnotle, ↓reduceDIte, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    intro j
    exact hall j.val j.isLt
  rw [hspan1, hspan2, finrank_span_eq_card hli, Fintype.card_fin]

/-- The `m`-step affine slope map `Φ_m θ₀ (c) = v^m * θ₀ + ∑_{j=0}^{m-1} c_j * v^j` on `R_m`. -/
noncomputable def affineWalkMap {F : Type*} [CommRing F] {m : ℕ}
    (v θ₀ : TruncPolyRing F m) (c : Fin m → F) : TruncPolyRing F m :=
  v ^ m * θ₀ + ∑ j : Fin m, algebraMap F (TruncPolyRing F m) (c j) * v ^ j.val

/-- Pushforward of a discrete distribution `μ : A → ℝ` along a map `f : A → B`. -/
def pushforwardDist {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (μ : A → ℝ) (y : B) : ℝ :=
  ∑ a : A, if f a = y then μ a else 0

/-- The uniform probability distribution on a finite type `A`. -/
noncomputable def uniformDist (A : Type*) [Fintype A] : A → ℝ :=
  fun _ => (1 : ℝ) / (Fintype.card A : ℝ)

/-- **Proposition C(c), Part 3 — Exact `m`-Step Haar Mixing for `v_t(v - 1) = 1`**:
When `v = 1 + t * α` with `IsUnit α` (e.g. `v = 1 + t`), for EVERY starting slope `θ₀ ∈ R_m`:
1. The `m`-step affine walk map `Φ_m θ₀ : (Fin m → F) → R_m` is a **BIJECTION**;
2. Pushing forward the uniform distribution on `Fin m → F` along `Φ_m θ₀` gives the
   **EXACT UNIFORM HAAR MEASURE** `fun _ => 1 / Fintype.card R_m` on `R_m` in `m` steps. -/
theorem affine_walk_exact_m_step_haar_mixing (F : Type*) [Field F] [Fintype F] (m : ℕ)
    {v α : TruncPolyRing F m} (hv : v = 1 + tVar F m * α) (hα : IsUnit α)
    (θ₀ : TruncPolyRing F m) :
    letI : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
    letI : DecidableEq (TruncPolyRing F m) := Classical.decEq _
    Function.Bijective (affineWalkMap v θ₀) ∧
    pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) =
      uniformDist (TruncPolyRing F m) := by
  classical
  let _ : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
  let _ : DecidableEq (TruncPolyRing F m) := Classical.decEq _
  have hdim_span :
      Module.finrank F (Submodule.span F (Set.range (fun j : Fin m => v ^ j.val))) = m := by
    have h1 := affine_powers_span_dim_eq_ceil_div (F := F) (m := m) (d := 1) le_rfl
      (v := v) (w := tVar F m * α) (α := α) hv (by simp) hα
    simpa using h1
  have hli : LinearIndependent F (fun j : Fin m => v ^ j.val) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact hdim_span.symm
  let L : (Fin m → F) → TruncPolyRing F m := fun c => ∑ j : Fin m, c j • v ^ j.val
  have hL_inj : Function.Injective L := by
    intro c d hcd
    have hdiff : ∑ j : Fin m, (c j - d j) • v ^ j.val = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hcd
    have hzero := Fintype.linearIndependent_iff.mp hli (fun j => c j - d j) hdiff
    funext j
    exact sub_eq_zero.mp (hzero j)
  have hcard_eq : Fintype.card (Fin m → F) = Fintype.card (TruncPolyRing F m) :=
    Fintype.card_congr (truncPolyRingEquivFun F m).symm.toEquiv
  have hL_bij : Function.Bijective L :=
    (Fintype.bijective_iff_injective_and_card L).mpr ⟨hL_inj, hcard_eq⟩
  have hwalk_eq : affineWalkMap v θ₀ = (fun z => v ^ m * θ₀ + z) ∘ L := by
    funext c
    simp only [affineWalkMap, Function.comp_apply, L]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Algebra.smul_def (c j) (v ^ j.val)).symm
  have hbij : Function.Bijective (affineWalkMap v θ₀) := by
    rw [hwalk_eq]
    exact (Equiv.addLeft (v ^ m * θ₀)).bijective.comp hL_bij
  refine ⟨hbij, ?_⟩
  let e : (Fin m → F) ≃ TruncPolyRing F m := Equiv.ofBijective (affineWalkMap v θ₀) hbij
  funext y
  have hiff : ∀ a : Fin m → F, affineWalkMap v θ₀ a = y ↔ a = e.symm y := by
    intro a
    change e a = y ↔ a = e.symm y
    exact (e.eq_symm_apply).symm
  simp only [pushforwardDist, uniformDist, hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcard_eq]

/-- Explicit equivalence `(Fin m → F) ≃ TruncPolyRing F m` induced by the `m`-step affine walk
for `v = 1 + t * α` with `IsUnit α`. -/
noncomputable def affineWalkEquiv (F : Type*) [Field F] [Fintype F] (m : ℕ)
    {v α : TruncPolyRing F m} (hv : v = 1 + tVar F m * α) (hα : IsUnit α)
    (θ₀ : TruncPolyRing F m) :
    (Fin m → F) ≃ TruncPolyRing F m :=
  Equiv.ofBijective (affineWalkMap v θ₀)
    (affine_walk_exact_m_step_haar_mixing F m hv hα θ₀).1

/-- **Proposition C(c), Part 4 — Non-Mixing Converse for Valuation `d ≥ 2`**:
Over a finite field `F` with `m ≥ 2` and `d ≥ 2`, if `v = 1 + t^d * α` with `IsUnit α`, then the
span `W = span_F {1, v, ..., v^{m-1}}` has strict dimension `(m + d - 1) / d < m`. Consequently,
for every initial slope `θ₀ ∈ R_m`, `affineWalkMap v θ₀` is NOT surjective (hence NOT bijective),
misses some `y ∈ R_m` where its pushforward assigns mass `0 ≠ uniformDist R_m y`, and fails to
produce the uniform Haar distribution on `R_m`. -/
theorem affine_walk_not_haar_mixing_of_val_ge_two (F : Type*) [Field F] [Fintype F]
    {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    {v α : TruncPolyRing F m} (hv : v = 1 + (tVar F m) ^ d * α) (hα : IsUnit α)
    (θ₀ : TruncPolyRing F m) :
    letI : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
    letI : DecidableEq (TruncPolyRing F m) := Classical.decEq _
    ¬ Function.Surjective (affineWalkMap v θ₀) ∧
    ¬ Function.Bijective (affineWalkMap v θ₀) ∧
    (∃ y : TruncPolyRing F m,
      y ∉ Set.range (affineWalkMap v θ₀) ∧
      pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) y = 0 ∧
      pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) y ≠
        uniformDist (TruncPolyRing F m) y) ∧
    pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) ≠
      uniformDist (TruncPolyRing F m) := by
  classical
  let _ : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
  let _ : DecidableEq (TruncPolyRing F m) := Classical.decEq _
  let W : Submodule F (TruncPolyRing F m) :=
    Submodule.span F (Set.range (fun j : Fin m => v ^ j.val))
  have hdim_W : Module.finrank F W = (m + d - 1) / d :=
    affine_powers_span_dim_eq_ceil_div (F := F) (m := m) (d := d) (by omega)
      (v := v) (w := (tVar F m) ^ d * α) (α := α) hv rfl hα
  have hceil_lt : (m + d - 1) / d < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmd : m + d ≤ m * d := by
      rcases le_total m d with h | h
      · exact le_trans (by omega : m + d ≤ 2 * d) (Nat.mul_le_mul_right d hm)
      · exact le_trans (by omega : m + d ≤ m * 2) (Nat.mul_le_mul_left m hd)
    omega
  have hW_ne_top : W ≠ ⊤ := fun htop => by
    have hdim_R : Module.finrank F (TruncPolyRing F m) = m := by
      rw [(truncPolyRingEquivFun F m).finrank_eq, Module.finrank_fin_fun]
    have : Module.finrank F W = m := by rw [htop, finrank_top, hdim_R]
    omega
  have hex : ∃ x : TruncPolyRing F m, x ∉ W := by
    by_contra hall
    push Not at hall
    exact hW_ne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x, hxW⟩ := hex
  let y : TruncPolyRing F m := v ^ m * θ₀ + x
  have hy_not_range : y ∉ Set.range (affineWalkMap v θ₀) := by
    rintro ⟨c, hc⟩
    have hsum : ∑ j : Fin m, algebraMap F (TruncPolyRing F m) (c j) * v ^ j.val =
        ∑ j : Fin m, c j • v ^ j.val :=
      Finset.sum_congr rfl fun j _ => (Algebra.smul_def (c j) (v ^ j.val)).symm
    have hx_eq : x = ∑ j : Fin m, c j • v ^ j.val :=
      (by simpa [affineWalkMap, y, hsum] using hc : (∑ j : Fin m, c j • v ^ j.val) = x).symm
    exact hxW (hx_eq ▸ Submodule.sum_mem W fun j _ =>
      Submodule.smul_mem W (c j) (Submodule.subset_span ⟨j, rfl⟩))
  have hpush_zero : pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) y = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [show affineWalkMap v θ₀ c ≠ y from fun h => hy_not_range ⟨c, h⟩]
  have hy_ne : pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) y ≠
      uniformDist (TruncPolyRing F m) y := by
    rw [hpush_zero, uniformDist, one_div]
    exact ne_of_lt (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  exact ⟨fun hsurj => hy_not_range (hsurj y), fun hbij => hy_not_range (hbij.2 y),
    ⟨y, hy_not_range, hpush_zero, hy_ne⟩, fun h => hy_ne (congrFun h y)⟩

/-- **Proposition C(c), Part 5 — Sharp Two-Sided Exact `m`-Step Haar Mixing Dichotomy**:
Over any finite field `F` with `m ≥ 2` and `d ≥ 1`, for `v = 1 + t^d * α` (`IsUnit α`) and every
initial slope `θ₀ ∈ R_m`, the `m`-step affine walk `affineWalkMap v θ₀` is bijective and pushes
forward the uniform distribution on `Fin m → F` to the exact uniform Haar measure on `R_m`
**if and only if** `d = 1` (exact valuation `v_t(v - 1) = 1`). -/
theorem affine_walk_exact_m_step_haar_mixing_iff (F : Type*) [Field F] [Fintype F]
    {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    {v α : TruncPolyRing F m} (hv : v = 1 + (tVar F m) ^ d * α) (hα : IsUnit α)
    (θ₀ : TruncPolyRing F m) :
    letI : Fintype (TruncPolyRing F m) := truncPolyRingFintype F m
    letI : DecidableEq (TruncPolyRing F m) := Classical.decEq _
    (Function.Bijective (affineWalkMap v θ₀) ∧
      pushforwardDist (affineWalkMap v θ₀) (uniformDist (Fin m → F)) =
        uniformDist (TruncPolyRing F m)) ↔ d = 1 := by
  constructor
  · intro h
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    exact (affine_walk_not_haar_mixing_of_val_ge_two F hm hd2 hv hα θ₀).2.1 h.1
  · rintro rfl
    exact affine_walk_exact_m_step_haar_mixing F m (by simpa using hv) hα θ₀

end LocalFieldLqSlicing
