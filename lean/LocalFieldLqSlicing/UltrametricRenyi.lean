module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Coset.Card

/-!
# Ultrametric Rényi Entropy, Subgroup Quotient Identity, Graded-Filtration $L^q$-Contraction, and Jensen–Gibbs Telescoping

This module formalizes Section 2 of the paper unconditionally (0 `sorry`, 0 custom axioms, 0 warnings):

1. Basic definitions: `addConv`, `ultrametricConv`, `renyiEntropy`, `minEntropy`,
   `shannonEntropy`, `uniformSubgroup`, `quotPush`.
2. Ultrametric $L^q$-submultiplicativity (`ultrametric_lq_sum_le`) and superadditivity for
   Rényi ($q > 1$), min-entropy ($q = \infty$), and Shannon ($q = 1$).
3. Exact Subgroup Quotient Identity (`subgroup_quotient_renyi_identity`).
4. Exact Constant-1 $L^q$ Graded-Filtration Contraction (`graded_step_lq_contraction` and
   `exact_lq_graded_filtration_contraction`).
5. Exact 4-Line Jensen + Gibbs $L^q$-Telescoping Lemma (`jensen_gibbs_lq_step_bound1`,
   `jensen_gibbs_lq_step_bound2`, `theoremA1b_jensen_gibbs_lq_telescoping`).
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace LocalFieldLqSlicing

/-! ## Part 1: Basic Definitions -/

/-- Additive convolution of two functions on a finite additive group `B`. -/
def addConv {B : Type*} [Fintype B] [AddGroup B] (p q : B → ℝ) (y : B) : ℝ :=
  ∑ b : B, p b * q (y - b)

/-- Ultrametric refined distribution on `A × B`: convolution of `w a` with `μK` inside each
coarse coset `a : A`. -/
def ultrametricConv {A B : Type*} [Fintype B] [AddGroup B]
    (w : A → B → ℝ) (μK : B → ℝ) (x : A × B) : ℝ :=
  addConv (w x.1) μK x.2

/-- Normalized fine component weight `τ_a(b) = w a b / ν a`. -/
noncomputable def condWeight {A B : Type*} (ν : A → ℝ) (w : A → B → ℝ) (a : A) (b : B) : ℝ :=
  w a b / ν a

/-- Rényi entropy of order `q` (in natural logarithm):
`H_q(p) = (1 / (1 - q)) * log (∑ x, (p x) ^ q)`. -/
noncomputable def renyiEntropy {α : Type*} [Fintype α] (q : ℝ) (p : α → ℝ) : ℝ :=
  (1 / (1 - q)) * Real.log (∑ x : α, (p x) ^ q)

/-- Min-entropy ($q = \infty$): `H_∞(p) = -log (⨆ x, p x)`. -/
noncomputable def minEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -Real.log (⨆ x : α, p x)

/-- Shannon entropy ($q = 1$, in natural logarithm): `H_1(p) = ∑ x, negMulLog (p x)`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, Real.negMulLog (p x)

/-- Uniform probability distribution `U_H` supported on an additive subgroup `H : AddSubgroup G`. -/
noncomputable def uniformSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G) : ℝ :=
  if x ∈ H then (1 : ℝ) / (Nat.card H : ℝ) else 0

/-- Pushforward `π_H(μ)` of a distribution `μ : G → ℝ` onto the quotient `G ⧸ H`. -/
noncomputable def quotPush {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (μ : G → ℝ) (q : G ⧸ H) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : G => QuotientAddGroup.mk x = q), μ x

/-! ## Part 2: Ultrametric $L^q$-Submultiplicativity & Entropy Superadditivity -/

lemma addConv_nonneg {B : Type*} [Fintype B] [AddGroup B]
    {p q : B → ℝ} (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b) (y : B) :
    0 ≤ addConv p q y :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hq (y - b))

lemma ultrametricConv_nonneg {A B : Type*} [Fintype B] [AddGroup B]
    {w : A → B → ℝ} {μK : B → ℝ}
    (hw : ∀ a b, 0 ≤ w a b) (hμK : ∀ b, 0 ≤ μK b) (x : A × B) :
    0 ≤ ultrametricConv w μK x :=
  addConv_nonneg (hw x.1) hμK x.2

lemma sum_sub_right {B : Type*} [Fintype B] [AddGroup B] (f : B → ℝ) (b : B) :
    ∑ y : B, f (y - b) = ∑ z : B, f z :=
  Fintype.sum_equiv (Equiv.subRight b) _ _ fun _ => rfl

lemma sum_addConv {B : Type*} [Fintype B] [AddGroup B] (p q : B → ℝ) :
    ∑ y : B, addConv p q y = (∑ b : B, p b) * (∑ z : B, q z) := by
  unfold addConv
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sub_right, ← Finset.sum_mul]

lemma sum_ultrametricConv {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    (ν : A → ℝ) (w : A → B → ℝ) (μK : B → ℝ)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a) :
    ∑ x : A × B, ultrametricConv w μK x = (∑ a : A, ν a) * (∑ z : B, μK z) := by
  rw [Fintype.sum_prod_type]
  simp_rw [ultrametricConv, sum_addConv, hw_sum, ← Finset.sum_mul]

/-- Young's $L^q$-inequality for convolution with a probability weight on a finite group:
`∑ y, (addConv τ μK y) ^ q ≤ ∑ z, (μK z) ^ q` for all `q ≥ 1`. -/
lemma sum_addConv_rpow_le {B : Type*} [Fintype B] [AddGroup B]
    {τ μK : B → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hτ_nonneg : ∀ b, 0 ≤ τ b) (hτ_sum : ∑ b : B, τ b = 1)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    ∑ y : B, (addConv τ μK y) ^ q ≤ ∑ z : B, (μK z) ^ q := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) :=
    convexOn_rpow hq
  have hpoint : ∀ y : B, (addConv τ μK y) ^ q ≤ ∑ b : B, τ b * (μK (y - b)) ^ q := by
    intro y
    exact hconv.map_sum_le (t := Finset.univ) (w := τ) (p := fun b => μK (y - b))
      (fun b _ => hτ_nonneg b) hτ_sum (fun b _ => hμK_nonneg (y - b))
  calc
    ∑ y : B, (addConv τ μK y) ^ q
        ≤ ∑ y : B, ∑ b : B, τ b * (μK (y - b)) ^ q :=
          Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ b : B, τ b * ∑ y : B, (μK (y - b)) ^ q := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
    _ = ∑ b : B, τ b * ∑ z : B, (μK z) ^ q := by
          simp_rw [sum_sub_right (fun z => (μK z) ^ q)]
    _ = (∑ b : B, τ b) * ∑ z : B, (μK z) ^ q := by
          rw [← Finset.sum_mul]
    _ = ∑ z : B, (μK z) ^ q := by
          rw [hτ_sum, one_mul]

/-- Un-powered ultrametric $L^q$-submultiplicativity for all `q ≥ 1`:
`∑ x, (μ_{s+K} x) ^ q ≤ (∑ a, (ν a) ^ q) * (∑ b, (μK b) ^ q)`. -/
theorem ultrametric_lq_sum_le {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hw_nonneg : ∀ a b, 0 ≤ w a b)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    ∑ x : A × B, (ultrametricConv w μK x) ^ q ≤
      (∑ a : A, (ν a) ^ q) * (∑ b : B, (μK b) ^ q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases eq_or_lt_of_le (hν_nonneg a) with hν0 | hνpos
  · have hw0 : ∀ b, w a b = 0 := fun b => by
      have hle : w a b ≤ ∑ c : B, w a c :=
        Finset.single_le_sum (fun c _ => hw_nonneg a c) (Finset.mem_univ b)
      linarith [hw_nonneg a b, hw_sum a]
    have hzero : ∀ y : B, ultrametricConv w μK (a, y) = 0 := fun y => by
      simp [ultrametricConv, addConv, hw0]
    simp [hzero, ← hν0, Real.zero_rpow (ne_of_gt hq_pos)]
  · have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
      fun b => div_nonneg (hw_nonneg a b) (le_of_lt hνpos)
    have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
      simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt hνpos)]
    have hscale : ∀ y : B, ultrametricConv w μK (a, y) = ν a * addConv (condWeight ν w a) μK y := by
      intro y
      simp only [ultrametricConv, addConv, condWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
    calc
      ∑ y : B, (ultrametricConv w μK (a, y)) ^ q
          = ∑ y : B, (ν a) ^ q * (addConv (condWeight ν w a) μK y) ^ q := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hscale y, Real.mul_rpow (le_of_lt hνpos) (addConv_nonneg hτ_nonneg hμK_nonneg y)]
      _ = (ν a) ^ q * ∑ y : B, (addConv (condWeight ν w a) μK y) ^ q := by
            rw [← Finset.mul_sum]
      _ ≤ (ν a) ^ q * ∑ b : B, (μK b) ^ q := by
            exact mul_le_mul_of_nonneg_left
              (sum_addConv_rpow_le hq hτ_nonneg hτ_sum hμK_nonneg)
              (Real.rpow_nonneg (le_of_lt hνpos) q)

/-- $L^\infty$ ultrametric submultiplicativity:
`⨆ x, ultrametricConv w μK x ≤ (⨆ a, ν a) * (⨆ b, μK b)`. -/
theorem ultrametric_linfty_submultiplicative {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hw_nonneg : ∀ a b, 0 ≤ w a b)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    (⨆ x : A × B, ultrametricConv w μK x) ≤ (⨆ a : A, ν a) * (⨆ b : B, μK b) := by
  have hbdd_ν : BddAbove (Set.range ν) := (Set.finite_range ν).bddAbove
  have hbdd_μK : BddAbove (Set.range μK) := (Set.finite_range μK).bddAbove
  have hsup_μK_nonneg : 0 ≤ ⨆ b : B, μK b :=
    le_trans (hμK_nonneg (Classical.arbitrary B)) (le_ciSup hbdd_μK (Classical.arbitrary B))
  refine ciSup_le fun ⟨a, y⟩ => ?_
  calc
    ultrametricConv w μK (a, y)
        = ∑ b : B, w a b * μK (y - b) := rfl
    _ ≤ ∑ b : B, w a b * (⨆ z : B, μK z) :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (le_ciSup hbdd_μK (y - b)) (hw_nonneg a b)
    _ = (∑ b : B, w a b) * (⨆ z : B, μK z) := by rw [← Finset.sum_mul]
    _ = ν a * (⨆ z : B, μK z) := by rw [hw_sum a]
    _ ≤ (⨆ c : A, ν c) * (⨆ z : B, μK z) :=
          mul_le_mul_of_nonneg_right (le_ciSup hbdd_ν a) hsup_μK_nonneg

private lemma exists_pos_of_sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) : ∃ x : α, 0 < p x := by
  by_contra h
  push Not at h
  have h0 : ∀ x, p x = 0 := fun x => le_antisymm (h x) (hp x)
  simp [h0] at hsum

private lemma sum_rpow_pos_of_sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) : 0 < ∑ x : α, (p x) ^ q := by
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_sum_eq_one hp hsum
  exact Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hp x) q)
    ⟨x₀, Finset.mem_univ x₀, Real.rpow_pos_of_pos hx₀ q⟩

/-- Rényi entropy superadditivity ($q > 1$):
`H_q(ν) + H_q(μ_K) ≤ H_q(μ_{s+K})`. -/
theorem ultrametric_renyi_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ} {q : ℝ} (hq : 1 < q)
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    renyiEntropy q ν + renyiEntropy q μK ≤ renyiEntropy q (ultrametricConv w μK) := by
  have hsum_conv : ∑ x : A × B, ultrametricConv w μK x = 1 := by
    rw [sum_ultrametricConv ν w μK hw_sum, hν_sum, hμK_sum, mul_one]
  have hpos_conv : 0 < ∑ x : A × B, (ultrametricConv w μK x) ^ q :=
    sum_rpow_pos_of_sum_eq_one (ultrametricConv_nonneg hw_nonneg hμK_nonneg) hsum_conv
  have hpos_ν : 0 < ∑ a : A, (ν a) ^ q := sum_rpow_pos_of_sum_eq_one hν_nonneg hν_sum
  have hpos_μK : 0 < ∑ b : B, (μK b) ^ q := sum_rpow_pos_of_sum_eq_one hμK_nonneg hμK_sum
  have hlog : Real.log (∑ x : A × B, (ultrametricConv w μK x) ^ q) ≤
      Real.log (∑ a : A, (ν a) ^ q) + Real.log (∑ b : B, (μK b) ^ q) := by
    rw [← Real.log_mul (ne_of_gt hpos_ν) (ne_of_gt hpos_μK)]
    exact Real.log_le_log hpos_conv
      (ultrametric_lq_sum_le (le_of_lt hq) hν_nonneg hw_nonneg hw_sum hμK_nonneg)
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  unfold renyiEntropy
  rw [← mul_add]
  exact mul_le_mul_of_nonpos_left hlog hcoeff

/-- Min-entropy superadditivity ($q = \infty$):
`H_∞(ν) + H_∞(μ_K) ≤ H_∞(μ_{s+K})`. -/
theorem ultrametric_minEntropy_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    minEntropy ν + minEntropy μK ≤ minEntropy (ultrametricConv w μK) := by
  obtain ⟨a₀, ha₀⟩ := exists_pos_of_sum_eq_one hν_nonneg hν_sum
  obtain ⟨b₀, hb₀⟩ := exists_pos_of_sum_eq_one hμK_nonneg hμK_sum
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty B := ⟨b₀⟩
  have hsum_conv : ∑ x : A × B, ultrametricConv w μK x = 1 := by
    rw [sum_ultrametricConv ν w μK hw_sum, hν_sum, hμK_sum, mul_one]
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_sum_eq_one (ultrametricConv_nonneg hw_nonneg hμK_nonneg) hsum_conv
  have hpos_conv : 0 < ⨆ x : A × B, ultrametricConv w μK x :=
    lt_of_lt_of_le hx₀ (le_ciSup (Set.finite_range _).bddAbove x₀)
  have hpos_ν : 0 < ⨆ a : A, ν a :=
    lt_of_lt_of_le ha₀ (le_ciSup (Set.finite_range _).bddAbove a₀)
  have hpos_μK : 0 < ⨆ b : B, μK b :=
    lt_of_lt_of_le hb₀ (le_ciSup (Set.finite_range _).bddAbove b₀)
  have hlog : Real.log (⨆ x : A × B, ultrametricConv w μK x) ≤
      Real.log (⨆ a : A, ν a) + Real.log (⨆ b : B, μK b) := by
    rw [← Real.log_mul (ne_of_gt hpos_ν) (ne_of_gt hpos_μK)]
    exact Real.log_le_log hpos_conv
      (ultrametric_linfty_submultiplicative hw_nonneg hw_sum hμK_nonneg)
  unfold minEntropy
  linarith

private lemma negMulLog_mul_of_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.negMulLog (c * t) = t * Real.negMulLog c + c * Real.negMulLog t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.negMulLog]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt ht_pos)]
      ring

/-- Concavity of Shannon entropy under group convolution: `H_1(μ_K) ≤ H_1(τ * μ_K)`. -/
theorem shannonEntropy_addConv_ge {B : Type*} [Fintype B] [AddGroup B]
    {τ μK : B → ℝ}
    (hτ_nonneg : ∀ b, 0 ≤ τ b) (hτ_sum : ∑ b : B, τ b = 1)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    shannonEntropy μK ≤ shannonEntropy (addConv τ μK) := by
  have hpoint : ∀ y : B,
      ∑ b : B, τ b * Real.negMulLog (μK (y - b)) ≤ Real.negMulLog (addConv τ μK y) := by
    intro y
    exact Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := τ)
      (p := fun b => μK (y - b)) (fun b _ => hτ_nonneg b) hτ_sum (fun b _ => hμK_nonneg (y - b))
  calc
    shannonEntropy μK
        = (∑ b : B, τ b) * shannonEntropy μK := by rw [hτ_sum, one_mul]
    _ = ∑ b : B, τ b * ∑ z : B, Real.negMulLog (μK z) := by
          rw [Finset.sum_mul]; rfl
    _ = ∑ b : B, τ b * ∑ y : B, Real.negMulLog (μK (y - b)) := by
          simp_rw [sum_sub_right (fun z => Real.negMulLog (μK z))]
    _ = ∑ y : B, ∑ b : B, τ b * Real.negMulLog (μK (y - b)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ y : B, Real.negMulLog (addConv τ μK y) :=
          Finset.sum_le_sum fun y _ => hpoint y

/-- Exact ultrametric conditional-entropy decomposition for Shannon entropy ($q = 1$). -/
theorem ultrametric_shannon_decomp {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    shannonEntropy (ultrametricConv w μK) =
      shannonEntropy ν +
        ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a),
          ν a * shannonEntropy (addConv (condWeight ν w a) μK) := by
  have hfiber : ∀ a : A,
      ∑ y : B, Real.negMulLog (ultrametricConv w μK (a, y)) =
        Real.negMulLog (ν a) +
          if 0 < ν a then ν a * shannonEntropy (addConv (condWeight ν w a) μK) else 0 := by
    intro a
    rcases eq_or_lt_of_le (hν_nonneg a) with hν0 | hνpos
    · have hw0 : ∀ b, w a b = 0 := fun b => by
        have hle : w a b ≤ ∑ c : B, w a c :=
          Finset.single_le_sum (fun c _ => hw_nonneg a c) (Finset.mem_univ b)
        linarith [hw_nonneg a b, hw_sum a]
      have hzero : ∀ y : B, ultrametricConv w μK (a, y) = 0 := fun y => by
        simp [ultrametricConv, addConv, hw0]
      simp [hzero, ← hν0, Real.negMulLog]
    · have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
        fun b => div_nonneg (hw_nonneg a b) (le_of_lt hνpos)
      have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
        simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt hνpos)]
      have hconv_sum : ∑ y : B, addConv (condWeight ν w a) μK y = 1 := by
        rw [sum_addConv, hτ_sum, hμK_sum, mul_one]
      have hscale : ∀ y : B,
          ultrametricConv w μK (a, y) = ν a * addConv (condWeight ν w a) μK y := by
        intro y
        simp only [ultrametricConv, addConv, condWeight, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
      simp only [hνpos, ↓reduceIte]
      calc
        ∑ y : B, Real.negMulLog (ultrametricConv w μK (a, y))
            = ∑ y : B, (addConv (condWeight ν w a) μK y * Real.negMulLog (ν a) +
                ν a * Real.negMulLog (addConv (condWeight ν w a) μK y)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hscale y, negMulLog_mul_of_nonneg (le_of_lt hνpos)
                (addConv_nonneg hτ_nonneg hμK_nonneg y)]
        _ = (∑ y : B, addConv (condWeight ν w a) μK y) * Real.negMulLog (ν a) +
              ν a * ∑ y : B, Real.negMulLog (addConv (condWeight ν w a) μK y) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.negMulLog (ν a) + ν a * shannonEntropy (addConv (condWeight ν w a) μK) := by
              rw [hconv_sum, one_mul]; rfl
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [hfiber, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- Shannon entropy superadditivity ($q = 1$):
`H_1(ν) + H_1(μ_K) ≤ H_1(μ_{s+K})`. -/
theorem ultrametric_shannon_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    shannonEntropy ν + shannonEntropy μK ≤ shannonEntropy (ultrametricConv w μK) := by
  have hpos_sum : ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a), ν a = 1 := by
    rw [← hν_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (hν_nonneg a)
  have hdecomp := ultrametric_shannon_decomp hν_nonneg hw_nonneg hw_sum hμK_nonneg hμK_sum
  have hbound : ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a), ν a * shannonEntropy μK ≤
      ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a),
        ν a * shannonEntropy (addConv (condWeight ν w a) μK) := by
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
      fun b => div_nonneg (hw_nonneg a b) (le_of_lt ha)
    have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
      simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt ha)]
    exact mul_le_mul_of_nonneg_left (shannonEntropy_addConv_ge hτ_nonneg hτ_sum hμK_nonneg)
      (le_of_lt ha)
  rw [← Finset.sum_mul, hpos_sum, one_mul] at hbound
  linarith

/-! ## Part 3: Exact Subgroup Quotient Identity -/

lemma card_filter_quotientAddGroup_mk {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (c : G ⧸ H) :
    (Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c)).card = Nat.card H := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [Nat.card_eq_fintype_card]
  symm
  refine Finset.card_bij (fun (h : H) _ => y₀ + h.1) ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [QuotientAddGroup.eq]
    have : -(y₀ + h.1) + y₀ = -h.1 := by abel
    rw [this]
    exact H.neg_mem h.2
  · intro h₁ _ h₂ _ heq
    exact Subtype.ext (add_left_cancel heq)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [QuotientAddGroup.eq] at hy
    have hmem : y - y₀ ∈ H := by
      have hneg := H.neg_mem hy
      have : -(-y + y₀) = y - y₀ := by abel
      rwa [this] at hneg
    exact ⟨⟨y - y₀, hmem⟩, Finset.mem_univ _, add_sub_cancel y₀ y⟩

lemma addConv_uniformSubgroup_eq_quotPush {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (μ : G → ℝ) (y : G) :
    addConv μ (uniformSubgroup H) y =
      quotPush H μ (QuotientAddGroup.mk y) / (Nat.card H : ℝ) := by
  unfold addConv uniformSubgroup quotPush
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, mul_one_div, ← Finset.sum_div]
  congr 2
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuotientAddGroup.eq, sub_eq_neg_add,
    add_comm]

lemma quotPush_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (c : G ⧸ H) :
    0 ≤ quotPush H μ c :=
  Finset.sum_nonneg fun x _ => hμ x

lemma sum_quotPush {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (μ : G → ℝ) :
    ∑ c : G ⧸ H, quotPush H μ c = ∑ x : G, μ x := by
  unfold quotPush
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := (QuotientAddGroup.mk : G → G ⧸ H)) (fun _ _ => Finset.mem_univ _) μ

/-- Exact $L^q$-sum identity for convolution with the uniform distribution `U_H` on a subgroup `H`:
`∑ y : G, (μ * U_H)(y)^q = |H|^(1 - q) * ∑ c : G ⧸ H, (π_H μ)(c)^q`. -/
theorem sum_addConv_uniformSubgroup_rpow {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {μ : G → ℝ} {q : ℝ} (hμ_nonneg : ∀ x, 0 ≤ μ x) :
    ∑ y : G, (addConv μ (uniformSubgroup H) y) ^ q =
      (Nat.card H : ℝ) ^ (1 - q) * ∑ c : G ⧸ H, (quotPush H μ c) ^ q := by
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [← Finset.sum_fiberwise_of_maps_to (g := (QuotientAddGroup.mk : G → G ⧸ H))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : G => (QuotientAddGroup.mk y : G ⧸ H) = c),
      (addConv μ (uniformSubgroup H) y) ^ q =
        (quotPush H μ c / (Nat.card H : ℝ)) ^ q := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [addConv_uniformSubgroup_eq_quotPush, hy]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_filter_quotientAddGroup_mk, Real.div_rpow (quotPush_nonneg H hμ_nonneg c) (le_of_lt hcard_pos),
    Real.rpow_sub hcard_pos, Real.rpow_one]
  ring

/-- **Exact Subgroup Quotient Identity**:
For any finite `AddCommGroup G`, `H : AddSubgroup G`, probability distribution `μ : G → ℝ`,
and `1 < q`:
`H_q(μ * U_H) = log |H| + H_q(π_H μ)`. -/
theorem subgroup_quotient_renyi_identity {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {μ : G → ℝ} {q : ℝ} (hq : 1 < q)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x : G, μ x = 1) :
    renyiEntropy q (addConv μ (uniformSubgroup H)) =
      Real.log (Nat.card H) + renyiEntropy q (quotPush H μ) := by
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hqsum_eq : ∑ c : G ⧸ H, quotPush H μ c = 1 := by
    rw [sum_quotPush, hμ_sum]
  have hqsum_pos : 0 < ∑ c : G ⧸ H, (quotPush H μ c) ^ q :=
    sum_rpow_pos_of_sum_eq_one (quotPush_nonneg H hμ_nonneg) hqsum_eq
  have hrpow_pos : 0 < (Nat.card H : ℝ) ^ (1 - q) := Real.rpow_pos_of_pos hcard_pos (1 - q)
  have h1q_ne : (1 : ℝ) - q ≠ 0 := by linarith
  unfold renyiEntropy
  rw [sum_addConv_uniformSubgroup_rpow H hμ_nonneg,
    Real.log_mul (ne_of_gt hrpow_pos) (ne_of_gt hqsum_pos),
    Real.log_rpow hcard_pos, mul_add]
  congr 1
  field_simp [h1q_ne]

/-! ## Part 4: Exact Constant-1 $L^q$ Graded-Filtration Contraction -/

/-- Fiber pushforward `x ↦ ∑_{π z = x} μ'(z)` of `μ' : G' → ℝ` along `π : G' →+ G`. -/
noncomputable def fiberSum {G' G : Type*} [AddCommGroup G'] [AddCommGroup G] [Fintype G']
    (π : G' →+ G) (μ' : G' → ℝ) (x : G) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : G' => π z = x), μ' z

/-- Restriction of `μ' : G' → ℝ` to the fiber `π⁻¹(x)`. -/
noncomputable def fiberRestrict {G' G : Type*} [AddCommGroup G'] [AddCommGroup G]
    (π : G' →+ G) (μ' : G' → ℝ) (x : G) (z : G') : ℝ :=
  if π z = x then μ' z else 0

/-- Normalized conditional fiber distribution `μ'^x` on `G'` supported on `π⁻¹(x)`. -/
noncomputable def condFiberDist {G' G : Type*} [AddCommGroup G'] [AddCommGroup G] [Fintype G']
    (π : G' →+ G) (μ' : G' → ℝ) (x : G) (z : G') : ℝ :=
  fiberRestrict π μ' x z / fiberSum π μ' x

lemma fiberSum_nonneg {G' G : Type*} [AddCommGroup G'] [AddCommGroup G] [Fintype G']
    (π : G' →+ G) {μ' : G' → ℝ} (hμ' : ∀ z, 0 ≤ μ' z) (x : G) :
    0 ≤ fiberSum π μ' x :=
  Finset.sum_nonneg fun z _ => hμ' z

lemma sum_fiberSum {G' G : Type*} [AddCommGroup G'] [AddCommGroup G]
    [Fintype G'] [Fintype G] (π : G' →+ G) (μ' : G' → ℝ) :
    ∑ x : G, fiberSum π μ' x = ∑ z : G', μ' z := by
  unfold fiberSum
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun z : G' => π z) (fun _ _ => Finset.mem_univ _) μ'

lemma fiberRestrict_nonneg {G' G : Type*} [AddCommGroup G'] [AddCommGroup G]
    (π : G' →+ G) {μ' : G' → ℝ} (hμ' : ∀ z, 0 ≤ μ' z) (x : G) (z : G') :
    0 ≤ fiberRestrict π μ' x z := by
  unfold fiberRestrict
  split_ifs
  · exact hμ' z
  · exact le_rfl

lemma uniformSubgroup_nonneg {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G) :
    0 ≤ uniformSubgroup H x := by
  unfold uniformSubgroup
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

lemma sum_uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    ∑ x : G, uniformSubgroup H x = 1 := by
  unfold uniformSubgroup
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : G => x ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_bij (fun (h : H) _ => h.1) ?_ ?_ ?_
    · intro h _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
    · intro h₁ _ h₂ _ heq; exact Subtype.ext heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [hcard, mul_one_div_cancel (ne_of_gt hpos)]

/-- Exact coset decomposition `|H'| = |H'.map π| * |H' ⊓ π.ker|` for any homomorphism `π : G' →+ G`
between finite additive commutative groups. -/
lemma card_addSubgroup_eq_mul_map_inf_ker {G' G : Type*} [AddCommGroup G'] [AddCommGroup G]
    [Fintype G'] [Fintype G] (π : G' →+ G) (H' : AddSubgroup G') :
    Nat.card H' = Nat.card (H'.map π) * Nat.card ↥(H' ⊓ π.ker) := by
  let Hker : AddSubgroup G' := H' ⊓ π.ker
  change Nat.card H' = Nat.card (H'.map π) * Nat.card Hker
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : H' → H'.map π := fun h => ⟨π h.1, ⟨h.1, h.2, rfl⟩⟩
  have hfib : ∀ y : H'.map π,
      (Finset.univ.filter (fun h : H' => f h = y)).card = Fintype.card Hker := by
    intro y
    obtain ⟨h₀, hh₀, hy₀⟩ := y.2
    symm
    refine Finset.card_bij (fun (k : Hker) _ => ⟨h₀ + k.1, H'.add_mem hh₀ k.2.1⟩)
      ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      ext
      simp only [map_add, hy₀, AddMonoidHom.mem_ker.mp k.2.2, add_zero]
    · intro k₁ _ k₂ _ heq
      have hval : h₀ + k₁.1 = h₀ + k₂.1 := congrArg Subtype.val heq
      exact Subtype.ext (add_left_cancel hval)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hh
      have hπ : π h.1 = y.1 := congrArg Subtype.val hh
      have hmem : h.1 - h₀ ∈ Hker := by
        refine ⟨H'.sub_mem h.2 hh₀, ?_⟩
        change π (h.1 - h₀) = 0
        rw [map_sub, hπ, hy₀, sub_self]
      exact ⟨⟨h.1 - h₀, hmem⟩, Finset.mem_univ _, Subtype.ext (add_sub_cancel h₀ h.1)⟩
  calc
    Fintype.card H'
        = ∑ _h : H', (1 : ℕ) := by simp
    _ = ∑ y : H'.map π, ∑ _h ∈ Finset.univ.filter (fun h : H' => f h = y), (1 : ℕ) := by
          exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))).symm
    _ = ∑ y : H'.map π, (Finset.univ.filter (fun h : H' => f h = y)).card := by
          simp
    _ = ∑ _y : H'.map π, Fintype.card Hker := by
          refine Finset.sum_congr rfl fun y _ => hfib y
    _ = Fintype.card (H'.map π) * Fintype.card Hker := by
          simp

/-- Finite-sum Minkowski triangle inequality in `ℓ^q` for `q ≥ 1` and nonnegative functions. -/
lemma minkowski_rpow_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {f : ι → κ → ℝ} {q : ℝ} (hq : 1 ≤ q) (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j) :
    (∑ j ∈ t, (∑ i ∈ s, f i j) ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, (∑ j ∈ t, (f i j) ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have h1q_nonneg : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq_pos)
  let N : ι → ℝ := fun i => (∑ j ∈ t, (f i j) ^ q) ^ (1 / q)
  have hsum_nonneg : ∀ i ∈ s, 0 ≤ ∑ j ∈ t, (f i j) ^ q := fun i hi =>
    Finset.sum_nonneg fun j hj => Real.rpow_nonneg (hf i hi j hj) q
  have hN_nonneg : ∀ i ∈ s, 0 ≤ N i := fun i hi =>
    Real.rpow_nonneg (hsum_nonneg i hi) (1 / q)
  have hN_pow : ∀ i ∈ s, (N i) ^ q = ∑ j ∈ t, (f i j) ^ q := fun i hi => by
    dsimp only [N]
    rw [← Real.rpow_mul (hsum_nonneg i hi), one_div_mul_cancel hq_ne, Real.rpow_one]
  have hf_zero_of_N : ∀ i ∈ s, N i = 0 → ∀ j ∈ t, f i j = 0 := by
    intro i hi hNi0 j hj
    have hsum0 : ∑ k ∈ t, (f i k) ^ q = 0 := by
      rw [← hN_pow i hi, hNi0, Real.zero_rpow hq_ne]
    have hterm0 : (f i j) ^ q = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => Real.rpow_nonneg (hf i hi k hk) q)).mp
        hsum0 j hj
    by_contra hne
    have hpos : 0 < f i j := lt_of_le_of_ne (hf i hi j hj) (Ne.symm hne)
    exact (ne_of_gt (Real.rpow_pos_of_pos hpos q)) hterm0
  set S : ℝ := ∑ i ∈ s, N i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hN_nonneg
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hN0 : ∀ i ∈ s, N i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hN_nonneg).mp hS0.symm
    have hzero : ∀ j ∈ t, (∑ i ∈ s, f i j) ^ q = 0 := fun j hj => by
      have hinner : ∑ i ∈ s, f i j = 0 :=
        Finset.sum_eq_zero fun i hi => hf_zero_of_N i hi (hN0 i hi) j hj
      rw [hinner, Real.zero_rpow hq_ne]
    rw [Finset.sum_eq_zero hzero, Real.zero_rpow (ne_of_gt (div_pos zero_lt_one hq_pos)), ← hS0]
  · set s_pos := s.filter (fun i => 0 < N i)
    have hS_eq : ∑ i ∈ s_pos, N i = S := by
      refine Finset.sum_subset (Finset.filter_subset _ s) fun i hi hi' => ?_
      simp only [s_pos, Finset.mem_filter, not_and, not_lt] at hi'
      exact le_antisymm (hi' hi) (hN_nonneg i hi)
    have hw_sum : ∑ i ∈ s_pos, N i / S = 1 := by
      rw [← Finset.sum_div, hS_eq, div_self (ne_of_gt hS_pos)]
    have hw_nonneg : ∀ i ∈ s_pos, 0 ≤ N i / S := fun i hi =>
      div_nonneg (hN_nonneg i (Finset.mem_filter.mp hi).1) (le_of_lt hS_pos)
    have hinner_eq : ∀ j ∈ t,
        ∑ i ∈ s, f i j = ∑ i ∈ s_pos, (N i / S) * (S * f i j / N i) := by
      intro j hj
      have hsub : ∑ i ∈ s, f i j = ∑ i ∈ s_pos, f i j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ s) fun i hi hi' => ?_
        simp only [s_pos, Finset.mem_filter, not_and, not_lt] at hi'
        exact hf_zero_of_N i hi (le_antisymm (hi' hi) (hN_nonneg i hi)) j hj
      rw [hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hNi_pos : 0 < N i := (Finset.mem_filter.mp hi).2
      field_simp [ne_of_gt hS_pos, ne_of_gt hNi_pos]
    have hpoint : ∀ j ∈ t,
        (∑ i ∈ s, f i j) ^ q ≤ ∑ i ∈ s_pos, (N i / S) * (S * f i j / N i) ^ q := by
      intro j hj
      rw [hinner_eq j hj]
      exact (convexOn_rpow hq).map_sum_le hw_nonneg hw_sum fun i hi =>
        div_nonneg (mul_nonneg (le_of_lt hS_pos) (hf i (Finset.mem_filter.mp hi).1 j hj))
          (le_of_lt (Finset.mem_filter.mp hi).2)
    have hsum_le : ∑ j ∈ t, (∑ i ∈ s, f i j) ^ q ≤ S ^ q := by
      calc
        ∑ j ∈ t, (∑ i ∈ s, f i j) ^ q
            ≤ ∑ j ∈ t, ∑ i ∈ s_pos, (N i / S) * (S * f i j / N i) ^ q :=
              Finset.sum_le_sum hpoint
        _ = ∑ i ∈ s_pos, ∑ j ∈ t, (N i / S) * (S * f i j / N i) ^ q := Finset.sum_comm
        _ = ∑ i ∈ s_pos, (N i / S) * S ^ q := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
              have hNi_pos : 0 < N i := (Finset.mem_filter.mp hi).2
              have hNiq_pos : 0 < (N i) ^ q := Real.rpow_pos_of_pos hNi_pos q
              have hterm : ∀ j ∈ t,
                  (N i / S) * (S * f i j / N i) ^ q =
                    ((N i / S) * (S ^ q / (N i) ^ q)) * (f i j) ^ q := fun j hj => by
                rw [Real.div_rpow (mul_nonneg (le_of_lt hS_pos) (hf i hi_s j hj)) (le_of_lt hNi_pos),
                  Real.mul_rpow (le_of_lt hS_pos) (hf i hi_s j hj)]
                ring
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hN_pow i hi_s]
              field_simp [ne_of_gt hNiq_pos]
        _ = (∑ i ∈ s_pos, N i / S) * S ^ q := by rw [← Finset.sum_mul]
        _ = S ^ q := by rw [hw_sum, one_mul]
    have hL_nonneg : 0 ≤ ∑ j ∈ t, (∑ i ∈ s, f i j) ^ q :=
      Finset.sum_nonneg fun j hj => Real.rpow_nonneg (Finset.sum_nonneg fun i hi => hf i hi j hj) q
    calc
      (∑ j ∈ t, (∑ i ∈ s, f i j) ^ q) ^ (1 / q)
          ≤ (S ^ q) ^ (1 / q) := Real.rpow_le_rpow hL_nonneg hsum_le h1q_nonneg
      _ = S := by
            rw [← Real.rpow_mul (le_of_lt hS_pos), mul_one_div_cancel hq_ne, Real.rpow_one]

private lemma fiber_addConv_uniformSubgroup_decomp {G' G : Type*}
    [AddCommGroup G'] [AddCommGroup G] [Fintype G'] [Fintype G]
    (π : G' →+ G) (H' : AddSubgroup G') (μ' : G' → ℝ) (x₀ : G)
    (lift : G → G')
    (hlift : ∀ u : G, x₀ - u ∈ H'.map π → lift u ∈ H' ∧ π (lift u) = x₀ - u)
    {y : G'} (hy : π y = x₀) :
    addConv μ' (uniformSubgroup H') y =
      ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) *
        ∑ u ∈ Finset.univ.filter (fun u : G => x₀ - u ∈ H'.map π),
          addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) (y - lift u) := by
  let Hker : AddSubgroup G' := H' ⊓ π.ker
  have hcard : (Nat.card H' : ℝ) =
      (Nat.card (H'.map π) : ℝ) * (Nat.card Hker : ℝ) := by
    exact_mod_cast card_addSubgroup_eq_mul_map_inf_ker π H'
  have hL : addConv μ' (uniformSubgroup H') y =
      ((1 : ℝ) / (Nat.card H' : ℝ)) *
        ∑ u : G, ∑ z ∈ Finset.univ.filter (fun z : G' => π z = u),
          if y - z ∈ H' then μ' z else 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun z : G' => π z) (fun _ _ => Finset.mem_univ _)
      (fun z => if y - z ∈ H' then μ' z else 0), Finset.mul_sum]
    unfold addConv uniformSubgroup
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hrestrict :
      ∑ u : G, ∑ z ∈ Finset.univ.filter (fun z : G' => π z = u), (if y - z ∈ H' then μ' z else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : G => x₀ - u ∈ H'.map π),
          ∑ z ∈ Finset.univ.filter (fun z : G' => π z = u), (if y - z ∈ H' then μ' z else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hnot : y - z ∉ H' := fun hmem => by
      apply hu
      exact ⟨y - z, hmem, by rw [map_sub, hy, hz]⟩
    simp [hnot]
  have hR : ∀ u ∈ Finset.univ.filter (fun u : G => x₀ - u ∈ H'.map π),
      addConv (fiberRestrict π μ' u) (uniformSubgroup Hker) (y - lift u) =
        ((1 : ℝ) / (Nat.card Hker : ℝ)) *
          ∑ z ∈ Finset.univ.filter (fun z : G' => π z = u),
            if y - z ∈ H' then μ' z else 0 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hmem_lift, hπ_lift⟩ := hlift u hu
    unfold addConv fiberRestrict uniformSubgroup
    have hstep1 :
        ∑ z : G', (if π z = u then μ' z else 0) *
            (if (y - lift u) - z ∈ Hker then (1 : ℝ) / (Nat.card Hker : ℝ) else 0) =
          ∑ z ∈ Finset.univ.filter (fun z : G' => π z = u),
            μ' z *
              (if (y - lift u) - z ∈ Hker then (1 : ℝ) / (Nat.card Hker : ℝ) else 0) := by
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hiff : (y - lift u) - z ∈ Hker ↔ y - z ∈ H' := by
      constructor
      · intro h
        have h1 : (y - lift u) - z + lift u ∈ H' := H'.add_mem h.1 hmem_lift
        have h2 : (y - lift u) - z + lift u = y - z := by abel
        rwa [h2] at h1
      · intro h
        refine ⟨?_, ?_⟩
        · have h1 : (y - z) - lift u ∈ H' := H'.sub_mem h hmem_lift
          have h2 : (y - z) - lift u = (y - lift u) - z := by abel
          rwa [h2] at h1
        · change π ((y - lift u) - z) = 0
          rw [map_sub, map_sub, hy, hπ_lift, hz]
          abel
    by_cases hmem : y - z ∈ H'
    · simp only [hiff, hmem, ↓reduceIte]; ring
    · simp only [hiff, hmem, ↓reduceIte]; ring
  change addConv μ' (uniformSubgroup H') y =
    ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) *
      ∑ u ∈ Finset.univ.filter (fun u : G => x₀ - u ∈ H'.map π),
        addConv (fiberRestrict π μ' u) (uniformSubgroup Hker) (y - lift u)
  rw [hL, hrestrict, Finset.sum_congr rfl hR, ← Finset.mul_sum, ← mul_assoc, hcard]
  ring

private lemma fiber_lq_norm_le {G' G : Type*}
    [AddCommGroup G'] [AddCommGroup G] [Fintype G']
    (π : G' →+ G) (H' : AddSubgroup G') {μ' : G' → ℝ} {q M : ℝ}
    (hq : 1 ≤ q) (hM_nonneg : 0 ≤ M) (hμ'_nonneg : ∀ y, 0 ≤ μ' y)
    (hfiber : ∀ x : G, 0 < fiberSum π μ' x →
      ∑ w : G', (addConv (condFiberDist π μ' x) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q ≤ M ^ q)
    (u : G) :
    (∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q) ^ (1 / q) ≤
      fiberSum π μ' u * M := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have h1q_nonneg : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq_pos)
  rcases eq_or_lt_of_le (fiberSum_nonneg π hμ'_nonneg u) with h0 | hpos
  · have hμ0 : ∀ z : G', fiberRestrict π μ' u z = 0 := fun z => by
      unfold fiberRestrict
      split_ifs with hz
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hμ'_nonneg w)).mp h0.symm z
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      · rfl
    have hzero : ∀ w : G',
        (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q = 0 := fun w => by
      simp [addConv, hμ0, Real.zero_rpow hq_ne]
    rw [Finset.sum_eq_zero fun w _ => hzero w, Real.zero_rpow (ne_of_gt (div_pos zero_lt_one hq_pos)),
      ← h0, zero_mul]
  · have hscale : ∀ w : G',
        addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w =
          fiberSum π μ' u * addConv (condFiberDist π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w := by
      intro w
      simp only [addConv, condFiberDist, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
    have hcond_nonneg : ∀ z, 0 ≤ condFiberDist π μ' u z := fun z =>
      div_nonneg (fiberRestrict_nonneg π hμ'_nonneg u z) (le_of_lt hpos)
    have hsum_le :
        ∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q ≤
          (fiberSum π μ' u * M) ^ q := by
      calc
        ∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q
            = ∑ w : G', (fiberSum π μ' u) ^ q *
                (addConv (condFiberDist π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [hscale w, Real.mul_rpow (le_of_lt hpos)
                (addConv_nonneg hcond_nonneg (uniformSubgroup_nonneg _) w)]
        _ = (fiberSum π μ' u) ^ q *
              ∑ w : G', (addConv (condFiberDist π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q := by
              rw [← Finset.mul_sum]
        _ ≤ (fiberSum π μ' u) ^ q * M ^ q :=
              mul_le_mul_of_nonneg_left (hfiber u hpos) (Real.rpow_nonneg (le_of_lt hpos) q)
        _ = (fiberSum π μ' u * M) ^ q :=
              (Real.mul_rpow (le_of_lt hpos) hM_nonneg).symm
    have hL_nonneg :
        0 ≤ ∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q :=
      Finset.sum_nonneg fun w _ =>
        Real.rpow_nonneg (addConv_nonneg (fiberRestrict_nonneg π hμ'_nonneg u)
          (uniformSubgroup_nonneg _) w) q
    calc
      (∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q) ^ (1 / q)
          ≤ ((fiberSum π μ' u * M) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow hL_nonneg hsum_le h1q_nonneg
      _ = fiberSum π μ' u * M := by
            rw [← Real.rpow_mul (mul_nonneg (le_of_lt hpos) hM_nonneg),
              mul_one_div_cancel hq_ne, Real.rpow_one]

/-- **Exact 1-Step $L^q$ Graded-Filtration Contraction (Constant 1)**:
For any homomorphism `π : G' →+ G` on finite additive commutative groups, subgroup `H'`,
and nonnegative distribution `μ'` whose conditional fiber distributions over `x : G` satisfy
`∑ w, (μ'^x * U_{H' ⊓ π.ker})(w)^q ≤ M^q`:
`∑ y : G', (μ' * U_{H'})(y)^q ≤ M^q * ∑ x : G, (fiberSum π μ' * U_{H'.map π})(x)^q`. -/
theorem graded_step_lq_contraction {G' G : Type*} [AddCommGroup G'] [AddCommGroup G]
    [Fintype G'] [Fintype G]
    (π : G' →+ G) (H' : AddSubgroup G') {μ' : G' → ℝ} {q M : ℝ}
    (hq : 1 ≤ q) (hM_nonneg : 0 ≤ M) (hμ'_nonneg : ∀ y, 0 ≤ μ' y)
    (hfiber : ∀ x : G, 0 < fiberSum π μ' x →
      ∑ w : G', (addConv (condFiberDist π μ' x) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q ≤ M ^ q) :
    ∑ y : G', (addConv μ' (uniformSubgroup H') y) ^ q ≤
      M ^ q * ∑ x : G, (addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have h1q_nonneg : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq_pos)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun y : G' => π y) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun x₀ _ => ?_
  set t := Finset.univ.filter (fun y : G' => π y = x₀)
  set U := Finset.univ.filter (fun u : G => x₀ - u ∈ H'.map π)
  let lift : G → G' := fun u =>
    if hu : x₀ - u ∈ H'.map π then Classical.choose hu else 0
  have hlift : ∀ u : G, x₀ - u ∈ H'.map π → lift u ∈ H' ∧ π (lift u) = x₀ - u := fun u hu => by
    simp only [lift, hu, ↓reduceDIte]
    exact Classical.choose_spec hu
  let f : G → G' → ℝ := fun u y =>
    addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) (y - lift u)
  have hf_nonneg : ∀ u ∈ U, ∀ y ∈ t, 0 ≤ f u y := fun u _ y _ =>
    addConv_nonneg (fiberRestrict_nonneg π hμ'_nonneg u) (uniformSubgroup_nonneg _) (y - lift u)
  have hcardH_pos : (0 : ℝ) < (Nat.card (H'.map π) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (Nat.card (H'.map π) : ℝ) :=
    div_nonneg zero_le_one (le_of_lt hcardH_pos)
  have hnorm_le :
      (∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q) ^ (1 / q) ≤
        M * addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x₀ := by
    have hdecomp_sum :
        ∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q =
          ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) ^ q * ∑ y ∈ t, (∑ u ∈ U, f u y) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyπ : π y = x₀ := (Finset.mem_filter.mp hy).2
      rw [fiber_addConv_uniformSubgroup_decomp π H' μ' x₀ lift hlift hyπ,
        Real.mul_rpow hinv_nonneg (Finset.sum_nonneg fun u hu => hf_nonneg u hu y hy)]
    have hsum_f_nonneg : 0 ≤ ∑ y ∈ t, (∑ u ∈ U, f u y) ^ q :=
      Finset.sum_nonneg fun y hy =>
        Real.rpow_nonneg (Finset.sum_nonneg fun u hu => hf_nonneg u hu y hy) q
    have hshift : ∀ u ∈ U,
        (∑ y ∈ t, (f u y) ^ q) ^ (1 / q) ≤ fiberSum π μ' u * M := by
      intro u hu
      have huH : x₀ - u ∈ H'.map π := (Finset.mem_filter.mp hu).2
      have hπ_lift : π (lift u) = x₀ - u := (hlift u huH).2
      have hbij : ∑ y ∈ t, (f u y) ^ q =
          ∑ w ∈ Finset.univ.filter (fun w : G' => π w = u),
            (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q := by
        refine Finset.sum_bij (fun y _ => y - lift u) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, t] at hy ⊢
          rw [map_sub, hy, hπ_lift, sub_sub_cancel]
        · intro y₁ _ y₂ _ heq
          exact sub_left_inj.mp heq
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, t] at hw ⊢
          refine ⟨w + lift u, ?_, add_sub_cancel_right w (lift u)⟩
          rw [map_add, hw, hπ_lift, add_sub_cancel]
        · intro _ _; rfl
      have hle_univ :
          ∑ y ∈ t, (f u y) ^ q ≤
            ∑ w : G', (addConv (fiberRestrict π μ' u) (uniformSubgroup (H' ⊓ π.ker)) w) ^ q := by
        rw [hbij]
        exact Finset.sum_le_univ_sum_of_nonneg fun w =>
          Real.rpow_nonneg (addConv_nonneg (fiberRestrict_nonneg π hμ'_nonneg u)
            (uniformSubgroup_nonneg _) w) q
      have ht_nonneg : 0 ≤ ∑ y ∈ t, (f u y) ^ q :=
        Finset.sum_nonneg fun y hy => Real.rpow_nonneg (hf_nonneg u hu y hy) q
      exact le_trans (Real.rpow_le_rpow ht_nonneg hle_univ h1q_nonneg)
        (fiber_lq_norm_le π H' hq hM_nonneg hμ'_nonneg hfiber u)
    have hRHS_eq :
        ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) * ∑ u ∈ U, fiberSum π μ' u * M =
          M * addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x₀ := by
      unfold addConv uniformSubgroup
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, mul_one_div, ← Finset.sum_div,
        ← Finset.sum_mul]
      ring
    calc
      (∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q) ^ (1 / q)
          = (((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) ^ q * ∑ y ∈ t, (∑ u ∈ U, f u y) ^ q) ^ (1 / q) := by
            rw [hdecomp_sum]
      _ = ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) * (∑ y ∈ t, (∑ u ∈ U, f u y) ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hinv_nonneg q) hsum_f_nonneg,
              ← Real.rpow_mul hinv_nonneg, mul_one_div_cancel hq_ne, Real.rpow_one]
      _ ≤ ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) * ∑ u ∈ U, (∑ y ∈ t, (f u y) ^ q) ^ (1 / q) :=
            mul_le_mul_of_nonneg_left (minkowski_rpow_sum_le U t hq hf_nonneg) hinv_nonneg
      _ ≤ ((1 : ℝ) / (Nat.card (H'.map π) : ℝ)) * ∑ u ∈ U, fiberSum π μ' u * M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) hinv_nonneg
      _ = M * addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x₀ := hRHS_eq
  have hLHS_nonneg : 0 ≤ ∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q :=
    Finset.sum_nonneg fun y _ =>
      Real.rpow_nonneg (addConv_nonneg hμ'_nonneg (uniformSubgroup_nonneg _) y) q
  calc
    ∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q
        = ((∑ y ∈ t, (addConv μ' (uniformSubgroup H') y) ^ q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hLHS_nonneg, one_div_mul_cancel hq_ne, Real.rpow_one]
    _ ≤ (M * addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x₀) ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nonneg _) hnorm_le (le_of_lt hq_pos)
    _ = M ^ q * (addConv (fiberSum π μ') (uniformSubgroup (H'.map π)) x₀) ^ q :=
          Real.mul_rpow hM_nonneg
            (addConv_nonneg (fiberSum_nonneg π hμ'_nonneg) (uniformSubgroup_nonneg _) x₀)

/-- Iterated $N$-step $L^q$-sum contraction along a graded filtration of finite additive
commutative groups starting from a trivial group `G 0`. -/
theorem exact_lq_graded_filtration_sum_le {N : ℕ}
    (G : Fin (N + 1) → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    [Subsingleton (G 0)]
    (π : ∀ j : Fin N, G j.succ →+ G j.castSucc)
    (H : ∀ i : Fin (N + 1), AddSubgroup (G i))
    (hH : ∀ j : Fin N, H j.castSucc = (H j.succ).map (π j))
    (μ : ∀ i : Fin (N + 1), G i → ℝ)
    (hμ_nonneg : ∀ i x, 0 ≤ μ i x)
    (hμ_sum0 : ∑ x : G 0, μ 0 x = 1)
    (hμ_compat : ∀ j : Fin N, μ j.castSucc = fiberSum (π j) (μ j.succ))
    (β : Fin N → Type*) [∀ j, Fintype (β j)]
    (stepConv : ∀ j : Fin N, β j → ℝ)
    (hstep_nonneg : ∀ j z, 0 ≤ stepConv j z)
    {q : ℝ} (hq : 1 ≤ q)
    (hfiber : ∀ (j : Fin N) (x : G j.castSucc), 0 < μ j.castSucc x →
      ∑ w : G j.succ,
        (addConv (condFiberDist (π j) (μ j.succ) x)
          (uniformSubgroup (H j.succ ⊓ (π j).ker)) w) ^ q ≤
        ∑ z : β j, (stepConv j z) ^ q) :
    ∑ y : G (Fin.last N), (addConv (μ (Fin.last N)) (uniformSubgroup (H (Fin.last N))) y) ^ q ≤
      ∏ j : Fin N, ∑ z : β j, (stepConv j z) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hind : ∀ i : Fin (N + 1),
      ∑ y : G i, (addConv (μ i) (uniformSubgroup (H i)) y) ^ q ≤
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val),
          ∑ z : β j, (stepConv j z) ^ q := by
    intro i
    refine Fin.induction ?_ ?_ i
    · have hempty : Finset.univ.filter (fun j : Fin N => j.val < (0 : Fin (N + 1)).val) = ∅ := by
        ext j; simp
      rw [hempty, Finset.prod_empty]
      have huniq : Finset.univ = ({(0 : G 0)} : Finset (G 0)) := by
        ext x; simp [Subsingleton.elim x 0]
      have hμ0 : μ 0 0 = 1 := by
        rw [huniq, Finset.sum_singleton] at hμ_sum0; exact hμ_sum0
      have hcard0 : Nat.card (H 0) = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        exact ⟨⟨0, (H 0).zero_mem⟩, fun x => Subtype.ext (Subsingleton.elim x.1 0)⟩
      have hconv0 : addConv (μ 0) (uniformSubgroup (H 0)) 0 = 1 := by
        unfold addConv uniformSubgroup
        rw [huniq, Finset.sum_singleton, hμ0, hcard0]
        simp
      rw [huniq, Finset.sum_singleton, hconv0, Real.one_rpow]
    · intro j ih
      have hstep_sum_nonneg : 0 ≤ ∑ z : β j, (stepConv j z) ^ q :=
        Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hstep_nonneg j z) q
      set M : ℝ := (∑ z : β j, (stepConv j z) ^ q) ^ (1 / q)
      have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hstep_sum_nonneg (1 / q)
      have hMq : M ^ q = ∑ z : β j, (stepConv j z) ^ q := by
        dsimp only [M]
        rw [← Real.rpow_mul hstep_sum_nonneg, one_div_mul_cancel hq_ne, Real.rpow_one]
      have hstep := graded_step_lq_contraction (π j) (H j.succ) hq hM_nonneg (hμ_nonneg j.succ)
        (fun x hx => by
          rw [hMq]
          exact hfiber j x (by rwa [hμ_compat j]))
      rw [← hH j, ← hμ_compat j, hMq] at hstep
      have hfilt :
          Finset.univ.filter (fun k : Fin N => k.val < j.succ.val) =
            insert j (Finset.univ.filter (fun k : Fin N => k.val < j.castSucc.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc]
        constructor
        · intro hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt hlt
      have hj_not_mem : j ∉ Finset.univ.filter (fun k : Fin N => k.val < j.castSucc.val) := by
        simp
      rw [hfilt, Finset.prod_insert hj_not_mem]
      exact le_trans hstep (mul_le_mul_of_nonneg_left ih hstep_sum_nonneg)
  have hlast : Finset.univ.filter (fun j : Fin N => j.val < (Fin.last N).val) = Finset.univ := by
    ext j; simp
  simpa [hlast] using hind (Fin.last N)

/-- **Exact Constant-1 $L^q$ Graded-Filtration Contraction (Rényi Entropy Form, $q > 1$)**:
For an `N`-step filtration of finite additive commutative groups with compatible pushforwards `μ`
and subgroup images `H j.castSucc = (H j.succ).map (π j)`, if the conditional fiber distributions
at each step `j` are dominated in `L^q` by `stepConv j`, then
`∑ j : Fin N, H_q(stepConv j) ≤ H_q(μ_N * U_{H_N})`. -/
theorem exact_lq_graded_filtration_contraction {N : ℕ}
    (G : Fin (N + 1) → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    [Subsingleton (G 0)]
    (π : ∀ j : Fin N, G j.succ →+ G j.castSucc)
    (H : ∀ i : Fin (N + 1), AddSubgroup (G i))
    (hH : ∀ j : Fin N, H j.castSucc = (H j.succ).map (π j))
    (μ : ∀ i : Fin (N + 1), G i → ℝ)
    (hμ_nonneg : ∀ i x, 0 ≤ μ i x)
    (hμ_sum : ∑ y : G (Fin.last N), μ (Fin.last N) y = 1)
    (hμ_compat : ∀ j : Fin N, μ j.castSucc = fiberSum (π j) (μ j.succ))
    (β : Fin N → Type*) [∀ j, Fintype (β j)]
    (stepConv : ∀ j : Fin N, β j → ℝ)
    (hstep_nonneg : ∀ j z, 0 ≤ stepConv j z)
    (hstep_sum : ∀ j, ∑ z : β j, stepConv j z = 1)
    {q : ℝ} (hq : 1 < q)
    (hfiber : ∀ (j : Fin N) (x : G j.castSucc), 0 < μ j.castSucc x →
      ∑ w : G j.succ,
        (addConv (condFiberDist (π j) (μ j.succ) x)
          (uniformSubgroup (H j.succ ⊓ (π j).ker)) w) ^ q ≤
        ∑ z : β j, (stepConv j z) ^ q) :
    ∑ j : Fin N, renyiEntropy q (stepConv j) ≤
      renyiEntropy q (addConv (μ (Fin.last N)) (uniformSubgroup (H (Fin.last N)))) := by
  have hsum_eq : ∀ i : Fin (N + 1), ∑ x : G i, μ i x = ∑ y : G (Fin.last N), μ (Fin.last N) y := by
    have hstep_eq : ∀ j : Fin N, ∑ x : G j.castSucc, μ j.castSucc x = ∑ y : G j.succ, μ j.succ y := by
      intro j
      rw [hμ_compat j, sum_fiberSum]
    have hconst : ∀ i : Fin (N + 1), ∑ x : G i, μ i x = ∑ x : G 0, μ 0 x := fun i =>
      Fin.induction rfl (fun j ih => by rw [← hstep_eq j, ih]) i
    intro i
    rw [hconst i, hconst (Fin.last N)]
  have hμ_sum0 : ∑ x : G 0, μ 0 x = 1 := by rw [hsum_eq 0, hμ_sum]
  have hfull_sum : ∑ y : G (Fin.last N),
      addConv (μ (Fin.last N)) (uniformSubgroup (H (Fin.last N))) y = 1 := by
    rw [sum_addConv, hμ_sum, sum_uniformSubgroup, mul_one]
  have hfull_pos : 0 < ∑ y : G (Fin.last N),
      (addConv (μ (Fin.last N)) (uniformSubgroup (H (Fin.last N))) y) ^ q :=
    sum_rpow_pos_of_sum_eq_one
      (addConv_nonneg (hμ_nonneg (Fin.last N)) (uniformSubgroup_nonneg _)) hfull_sum
  have hstep_pos : ∀ j : Fin N, 0 < ∑ z : β j, (stepConv j z) ^ q := fun j =>
    sum_rpow_pos_of_sum_eq_one (hstep_nonneg j) (hstep_sum j)
  have hle := exact_lq_graded_filtration_sum_le G π H hH μ hμ_nonneg hμ_sum0 hμ_compat
    β stepConv hstep_nonneg (le_of_lt hq) hfiber
  have hlog : Real.log (∑ y : G (Fin.last N),
        (addConv (μ (Fin.last N)) (uniformSubgroup (H (Fin.last N))) y) ^ q) ≤
      ∑ j : Fin N, Real.log (∑ z : β j, (stepConv j z) ^ q) := by
    rw [← Real.log_prod (fun j _ => ne_of_gt (hstep_pos j))]
    exact Real.log_le_log hfull_pos hle
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  unfold renyiEntropy
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left hlog hcoeff

/-! ## Part 5: Exact 4-Line Jensen + Gibbs $L^q$-Telescoping Lemma -/

/-- **Jensen–Gibbs Step Bound 1 (Jensen on concave `Real.log`)**:
For probability distributions `p, q_d : α → ℝ` (`p x > 0 → q_d x > 0`) and `1 < q`:
`q * (∑ x, p x * Real.log (q_d x)) + shannonEntropy p ≤ Real.log (∑ x, (q_d x) ^ q)`. -/
theorem jensen_gibbs_lq_step_bound1 {α : Type*} [Fintype α]
    {p q_d : α → ℝ} {q : ℝ} (hq : 1 < q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1)
    (hqd_nonneg : ∀ x, 0 ≤ q_d x)
    (habs : ∀ x, 0 < p x → 0 < q_d x) :
    q * (∑ x : α, p x * Real.log (q_d x)) + shannonEntropy p ≤
      Real.log (∑ x : α, (q_d x) ^ q) := by
  have _ : 0 < q := lt_trans zero_lt_one hq
  set S_pos := Finset.univ.filter (fun x : α => 0 < p x)
  have hp_pos_sum : ∑ x ∈ S_pos, p x = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hp_nonneg x)
  have hLHS : q * (∑ x : α, p x * Real.log (q_d x)) + shannonEntropy p =
      ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) := by
    unfold shannonEntropy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsub :
        ∑ x : α, (q * (p x * Real.log (q_d x)) + Real.negMulLog (p x)) =
          ∑ x ∈ S_pos, (q * (p x * Real.log (q_d x)) + Real.negMulLog (p x)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      have hx0 : p x = 0 := le_antisymm hx (hp_nonneg x)
      simp [hx0, Real.negMulLog]
    rw [hsub]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
    have hqdx : 0 < q_d x := habs x hpx
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hqdx q)) (ne_of_gt hpx),
      Real.log_rpow hqdx, Real.negMulLog]
    ring
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_sum_eq_one hp_nonneg hp_sum
  set Z : ℝ := ∑ x ∈ S_pos, (q_d x) ^ q
  have hpos_S : 0 < Z :=
    Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hqd_nonneg x) q)
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩,
        Real.rpow_pos_of_pos (habs x₀ hx₀) q⟩
  have hjensen : ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) ≤ Real.log Z := by
    have hdiff : ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) - Real.log Z ≤ 0 := by
      calc
        ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) - Real.log Z
            = ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) -
                (∑ x ∈ S_pos, p x) * Real.log Z := by rw [hp_pos_sum, one_mul]
        _ = ∑ x ∈ S_pos, p x * (Real.log ((q_d x) ^ q / p x) - Real.log Z) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x ∈ S_pos, p x * Real.log (((q_d x) ^ q / p x) / Z) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
              have hqdx : 0 < q_d x := habs x hpx
              rw [Real.log_div (ne_of_gt (div_pos (Real.rpow_pos_of_pos hqdx q) hpx))
                (ne_of_gt hpos_S)]
        _ ≤ ∑ x ∈ S_pos, p x * (((q_d x) ^ q / p x) / Z - 1) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
              have hqdx : 0 < q_d x := habs x hpx
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos
                  (div_pos (div_pos (Real.rpow_pos_of_pos hqdx q) hpx) hpos_S))
                (le_of_lt hpx)
        _ = ∑ x ∈ S_pos, ((q_d x) ^ q / Z - p x) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
              field_simp [ne_of_gt hpx, ne_of_gt hpos_S]
        _ = (∑ x ∈ S_pos, (q_d x) ^ q) / Z - ∑ x ∈ S_pos, p x := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = 0 := by rw [div_self (ne_of_gt hpos_S), hp_pos_sum, sub_self]
    linarith
  calc
    q * (∑ x : α, p x * Real.log (q_d x)) + shannonEntropy p
        = ∑ x ∈ S_pos, p x * Real.log ((q_d x) ^ q / p x) := hLHS
    _ ≤ Real.log Z := hjensen
    _ ≤ Real.log (∑ x : α, (q_d x) ^ q) :=
          Real.log_le_log hpos_S
            (Finset.sum_le_univ_sum_of_nonneg fun x => Real.rpow_nonneg (hqd_nonneg x) q)

/-- **Jensen–Gibbs Step Bound 2 (Gibbs inequality `D_KL(p ‖ q_d) ≥ 0`)**:
For probability distributions `p, q_d : α → ℝ` (`p x > 0 → q_d x > 0`) and `1 < q`:
`q * (∑ x, p x * Real.log (q_d x)) + shannonEntropy p ≤ -(q - 1) * shannonEntropy p`. -/
theorem jensen_gibbs_lq_step_bound2 {α : Type*} [Fintype α]
    {p q_d : α → ℝ} {q : ℝ} (hq : 1 < q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1)
    (hqd_nonneg : ∀ x, 0 ≤ q_d x) (hqd_sum : ∑ x : α, q_d x = 1)
    (habs : ∀ x, 0 < p x → 0 < q_d x) :
    q * (∑ x : α, p x * Real.log (q_d x)) + shannonEntropy p ≤
      -(q - 1) * shannonEntropy p := by
  set S_pos := Finset.univ.filter (fun x : α => 0 < p x)
  have hp_pos_sum : ∑ x ∈ S_pos, p x = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hp_nonneg x)
  have hgibbs : ∑ x : α, p x * Real.log (q_d x) + shannonEntropy p ≤ 0 := by
    have hrew : ∑ x : α, p x * Real.log (q_d x) + shannonEntropy p =
        ∑ x ∈ S_pos, p x * Real.log (q_d x / p x) := by
      unfold shannonEntropy
      rw [← Finset.sum_add_distrib]
      have hsub :
          ∑ x : α, (p x * Real.log (q_d x) + Real.negMulLog (p x)) =
            ∑ x ∈ S_pos, (p x * Real.log (q_d x) + Real.negMulLog (p x)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have hx0 : p x = 0 := le_antisymm hx (hp_nonneg x)
        simp [hx0, Real.negMulLog]
      rw [hsub]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
      have hqdx : 0 < q_d x := habs x hpx
      rw [Real.log_div (ne_of_gt hqdx) (ne_of_gt hpx), Real.negMulLog]
      ring
    rw [hrew]
    calc
      ∑ x ∈ S_pos, p x * Real.log (q_d x / p x)
          ≤ ∑ x ∈ S_pos, p x * (q_d x / p x - 1) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (habs x hpx) hpx)) (le_of_lt hpx)
      _ = ∑ x ∈ S_pos, (q_d x - p x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
            rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hpx), mul_one]
      _ = (∑ x ∈ S_pos, q_d x) - ∑ x ∈ S_pos, p x := Finset.sum_sub_distrib _ _
      _ ≤ (∑ x : α, q_d x) - 1 := by
            rw [hp_pos_sum]
            exact sub_le_sub_right (Finset.sum_le_univ_sum_of_nonneg hqd_nonneg) 1
      _ = 0 := by rw [hqd_sum, sub_self]
  have hmul : q * (∑ x : α, p x * Real.log (q_d x) + shannonEntropy p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (lt_trans zero_lt_one hq)) hgibbs
  linarith

/-- Prefix of length `m` of a length-`k` path `z : Fin k → α` (for `m ≤ k`). -/
def treePrefix {k : ℕ} {α : Type*} (m : ℕ) (hm : m ≤ k) (z : Fin k → α) : Fin m → α :=
  fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

/-- Total `μ`-mass of all leaves extending the prefix `x : Fin m → α`. -/
noncomputable def treePrefixMass {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (m : ℕ) (hm : m ≤ k) (x : Fin m → α) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin k → α => treePrefix m hm z = x), μ z

/-- Level-`s` conditional distribution `μ^x(y) = μ(x · y) / μ(x)` on `α`. -/
noncomputable def treeCondDist {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (s : Fin k) (x : Fin s.val → α) (y : α) : ℝ :=
  (∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
      treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), μ z) /
    treePrefixMass μ s.val (le_of_lt s.isLt) x

/-- Uniform probability distribution on a finite set `A₁`. -/
noncomputable def uniformFinset {β : Type*} (A₁ : Finset β) (z : β) : ℝ :=
  if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0

/-- Level-`s` conditional expected Shannon entropy of the uniform distribution on `A₁`. -/
noncomputable def condExpShannon {k : ℕ} {α : Type*} [Fintype α]
    (A₁ : Finset (Fin k → α)) (s : Fin k) : ℝ :=
  ∑ x : Fin s.val → α,
    treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
      shannonEntropy (treeCondDist (uniformFinset A₁) s x)

private lemma treePrefixMass_nonneg {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ : ∀ z, 0 ≤ μ z) (m : ℕ) (hm : m ≤ k) (x : Fin m → α) :
    0 ≤ treePrefixMass μ m hm x :=
  Finset.sum_nonneg fun z _ => hμ z

private lemma sum_treePrefixMass {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (m : ℕ) (hm : m ≤ k) :
    ∑ x : Fin m → α, treePrefixMass μ m hm x = ∑ z : Fin k → α, μ z := by
  unfold treePrefixMass
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := treePrefix m hm) (fun _ _ => Finset.mem_univ _) μ

private lemma treePrefixMass_zero {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (x : Fin 0 → α) :
    treePrefixMass μ 0 (Nat.zero_le k) x = ∑ z : Fin k → α, μ z := by
  unfold treePrefixMass
  have hfilt : Finset.univ.filter (fun z : Fin k → α => treePrefix 0 (Nat.zero_le k) z = x) =
      Finset.univ := by
    ext z; simp [Subsingleton.elim (treePrefix 0 (Nat.zero_le k) z) x]
  rw [hfilt]

private lemma treePrefixMass_self {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (z : Fin k → α) :
    treePrefixMass μ k le_rfl (treePrefix k le_rfl z) = μ z := by
  unfold treePrefixMass
  have hfilt : Finset.univ.filter (fun w : Fin k → α => treePrefix k le_rfl w = treePrefix k le_rfl z) =
      {z} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext i; exact congrFun h i
    · rintro rfl; rfl
  rw [hfilt, Finset.sum_singleton]

private lemma treePrefixMass_pos_of_pos {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ : ∀ w, 0 ≤ μ w)
    (m : ℕ) (hm : m ≤ k) {z : Fin k → α} (hz : 0 < μ z) :
    0 < treePrefixMass μ m hm (treePrefix m hm z) := by
  unfold treePrefixMass
  exact Finset.sum_pos' (fun w _ => hμ w)
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩, hz⟩

private lemma treeCondDist_nonneg {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ : ∀ z, 0 ≤ μ z) (s : Fin k) (x : Fin s.val → α) (y : α) :
    0 ≤ treeCondDist μ s x y :=
  div_nonneg (Finset.sum_nonneg fun z _ => hμ z) (treePrefixMass_nonneg hμ s.val (le_of_lt s.isLt) x)

private lemma sum_treeCondDist {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (s : Fin k) (x : Fin s.val → α)
    (hpos : 0 < treePrefixMass μ s.val (le_of_lt s.isLt) x) :
    ∑ y : α, treeCondDist μ s x y = 1 := by
  unfold treeCondDist
  rw [← Finset.sum_div]
  have hnum :
      ∑ y : α, ∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
          treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), μ z =
        treePrefixMass μ s.val (le_of_lt s.isLt) x := by
    unfold treePrefixMass
    have hfilt : ∀ y : α,
        Finset.univ.filter (fun z : Fin k → α =>
          treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y) =
        (Finset.univ.filter (fun z : Fin k → α =>
          treePrefix s.val (le_of_lt s.isLt) z = x)).filter (fun z => z s = y) := by
      intro y; ext z; simp [Finset.mem_filter]
    simp_rw [hfilt]
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun z : Fin k → α => treePrefix s.val (le_of_lt s.isLt) z = x))
      (t := Finset.univ) (g := fun z : Fin k → α => z s) (fun _ _ => Finset.mem_univ _) μ
  rw [hnum, div_self (ne_of_gt hpos)]

private lemma treeCondDist_eq_ratio {k : ℕ} {α : Type*} [Fintype α]
    (μ : (Fin k → α) → ℝ) (s : Fin k) (z : Fin k → α) :
    treeCondDist μ s (treePrefix s.val (le_of_lt s.isLt) z) (z s) =
      treePrefixMass μ (s.val + 1) s.isLt (treePrefix (s.val + 1) s.isLt z) /
        treePrefixMass μ s.val (le_of_lt s.isLt) (treePrefix s.val (le_of_lt s.isLt) z) := by
  unfold treeCondDist treePrefixMass
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpref, hcoord⟩
    funext i
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
    · exact congrFun hpref ⟨i.val, hlt⟩
    · have hi : (⟨i.val, lt_of_lt_of_le i.isLt s.isLt⟩ : Fin k) = s := Fin.ext heq
      simpa [treePrefix, hi] using hcoord
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      exact congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    · exact congrFun h ⟨s.val, Nat.lt_succ_self s.val⟩

private lemma log_eq_sum_log_treeCondDist {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ_nonneg : ∀ w, 0 ≤ μ w) (hμ_sum : ∑ w, μ w = 1)
    {z : Fin k → α} (hz : 0 < μ z) :
    Real.log (μ z) =
      ∑ s : Fin k, Real.log (treeCondDist μ s (treePrefix s.val (le_of_lt s.isLt) z) (z s)) := by
  have hind : ∀ (m : ℕ) (hm : m ≤ k),
      ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.val < m),
        Real.log (treeCondDist μ s (treePrefix s.val (le_of_lt s.isLt) z) (z s)) =
      Real.log (treePrefixMass μ m hm (treePrefix m hm z)) := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hempty : Finset.univ.filter (fun s : Fin k => s.val < 0) = ∅ := by ext s; simp
        rw [hempty, Finset.sum_empty, treePrefixMass_zero, hμ_sum, Real.log_one]
    | succ m ih =>
        intro hm
        let s₀ : Fin k := ⟨m, hm⟩
        have hfilt : Finset.univ.filter (fun s : Fin k => s.val < m + 1) =
            insert s₀ (Finset.univ.filter (fun s : Fin k => s.val < m)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self m
            · exact Nat.lt_succ_of_lt hlt
        have hs₀_not : s₀ ∉ Finset.univ.filter (fun s : Fin k => s.val < m) := by simp [s₀]
        rw [hfilt, Finset.sum_insert hs₀_not, ih (Nat.le_of_succ_le hm), treeCondDist_eq_ratio]
        have hpos1 : 0 < treePrefixMass μ (m + 1) hm (treePrefix (m + 1) hm z) :=
          treePrefixMass_pos_of_pos hμ_nonneg (m + 1) hm hz
        have hpos0 : 0 < treePrefixMass μ m (Nat.le_of_succ_le hm)
            (treePrefix m (Nat.le_of_succ_le hm) z) :=
          treePrefixMass_pos_of_pos hμ_nonneg m (Nat.le_of_succ_le hm) hz
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos0)]
        ring
  have hall : Finset.univ.filter (fun s : Fin k => s.val < k) = Finset.univ := by ext s; simp
  have h := hind k le_rfl
  rw [hall, treePrefixMass_self] at h
  exact h.symm

private lemma sum_tree_eval_prefix_coord {k : ℕ} {α : Type*} [Fintype α]
    {ν : (Fin k → α) → ℝ} (hν_nonneg : ∀ z, 0 ≤ ν z)
    (s : Fin k) (f : (Fin s.val → α) → α → ℝ) :
    ∑ z : Fin k → α, ν z * f (treePrefix s.val (le_of_lt s.isLt) z) (z s) =
      ∑ x : Fin s.val → α, treePrefixMass ν s.val (le_of_lt s.isLt) x *
        ∑ y : α, treeCondDist ν s x y * f x y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun z : Fin k → α => (treePrefix s.val (le_of_lt s.isLt) z, z s))
    (fun _ _ => Finset.mem_univ _)
    (fun z => ν z * f (treePrefix s.val (le_of_lt s.isLt) z) (z s)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcongr :
      ∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
          (treePrefix s.val (le_of_lt s.isLt) z, z s) = (x, y)),
        ν z * f (treePrefix s.val (le_of_lt s.isLt) z) (z s) =
      (∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
          treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), ν z) * f x y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ ?_
    · ext z; simp [Prod.mk.injEq]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hz.1, hz.2]
  rw [hcongr]
  rcases eq_or_lt_of_le (treePrefixMass_nonneg hν_nonneg s.val (le_of_lt s.isLt) x) with h0 | hpos
  · have hnum0 :
        ∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
            treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), ν z = 0 := by
      have hle :
          ∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
              treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), ν z ≤
            treePrefixMass ν s.val (le_of_lt s.isLt) x := by
        unfold treePrefixMass
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hν_nonneg z)
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz.1
      linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun z : Fin k → α =>
        treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y)) (fun z _ => hν_nonneg z)]
    rw [hnum0, ← h0]
    ring
  · unfold treeCondDist
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]

private lemma uniformFinset_nonneg {β : Type*} (A₁ : Finset β) (z : β) :
    0 ≤ uniformFinset A₁ z := by
  unfold uniformFinset
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

private lemma sum_uniformFinset {β : Type*} [Fintype β] {A₁ : Finset β} (hA₁ : A₁.Nonempty) :
    ∑ z : β, uniformFinset A₁ z = 1 := by
  unfold uniformFinset
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  exact mul_one_div_cancel (ne_of_gt hpos)

private lemma shannonEntropy_uniformFinset {β : Type*} [Fintype β]
    {A₁ : Finset β} (hA₁ : A₁.Nonempty) :
    shannonEntropy (uniformFinset A₁) = Real.log (A₁.card : ℝ) := by
  have hpos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  unfold shannonEntropy uniformFinset
  have hsub :
      ∑ z : β, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) =
        ∑ z ∈ A₁, Real.negMulLog ((1 : ℝ) / (A₁.card : ℝ)) := by
    symm
    calc
      ∑ z ∈ A₁, Real.negMulLog ((1 : ℝ) / (A₁.card : ℝ))
          = ∑ z ∈ A₁, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) :=
            Finset.sum_congr rfl fun z hz => by simp only [hz, ↓reduceIte]
      _ = ∑ z : β, Real.negMulLog (if z ∈ A₁ then (1 : ℝ) / (A₁.card : ℝ) else 0) := by
            refine Finset.sum_subset (Finset.subset_univ A₁) fun z _ hz => ?_
            simp [hz, Real.negMulLog]
  rw [hsub, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
  field_simp [ne_of_gt hpos]

private lemma uniformFinset_log_lower_bound {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ_nonneg : ∀ z, 0 ≤ μ z)
    {A₁ : Finset (Fin k → α)} (hA₁ : A₁.Nonempty)
    {c q : ℝ} (hq : 1 < q)
    (hconst : ∀ z ∈ A₁, c / 2 < μ z ∧ μ z ≤ c) :
    Real.log ((2 : ℝ) ^ (-q) * ∑ z ∈ A₁, (μ z) ^ q) ≤
      q * (∑ z : Fin k → α, uniformFinset A₁ z * Real.log (μ z)) +
        shannonEntropy (uniformFinset A₁) := by
  have ⟨z₀, hz₀⟩ := hA₁
  have hc_pos : 0 < c := by linarith [(hconst z₀ hz₀).1, (hconst z₀ hz₀).2]
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  have hcard_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hμ_pos_on_A₁ : ∀ z ∈ A₁, 0 < μ z := fun z hz => lt_trans hc2_pos (hconst z hz).1
  have hsum_pos : 0 < ∑ z ∈ A₁, (μ z) ^ q :=
    Finset.sum_pos (fun z hz => Real.rpow_pos_of_pos (hμ_pos_on_A₁ z hz) q) hA₁
  have h2q_pos : 0 < (2 : ℝ) ^ (-q) := Real.rpow_pos_of_pos zero_lt_two (-q)
  have hsum_le : ∑ z ∈ A₁, (μ z) ^ q ≤ (A₁.card : ℝ) * c ^ q := by
    calc
      ∑ z ∈ A₁, (μ z) ^ q
          ≤ ∑ _z ∈ A₁, c ^ q :=
            Finset.sum_le_sum fun z hz =>
              Real.rpow_le_rpow (hμ_nonneg z) (hconst z hz).2 (le_of_lt hq_pos)
      _ = (A₁.card : ℝ) * c ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_eq : (2 : ℝ) ^ (-q) * ((A₁.card : ℝ) * c ^ q) = (A₁.card : ℝ) * (c / 2) ^ q := by
    rw [Real.rpow_neg zero_le_two, Real.div_rpow (le_of_lt hc_pos) zero_le_two]
    ring
  have hlog_le :
      Real.log ((2 : ℝ) ^ (-q) * ∑ z ∈ A₁, (μ z) ^ q) ≤
        Real.log (A₁.card : ℝ) + q * Real.log (c / 2) := by
    calc
      Real.log ((2 : ℝ) ^ (-q) * ∑ z ∈ A₁, (μ z) ^ q)
          ≤ Real.log ((2 : ℝ) ^ (-q) * ((A₁.card : ℝ) * c ^ q)) :=
            Real.log_le_log (mul_pos h2q_pos hsum_pos)
              (mul_le_mul_of_nonneg_left hsum_le (le_of_lt h2q_pos))
      _ = Real.log ((A₁.card : ℝ) * (c / 2) ^ q) := by rw [hprod_eq]
      _ = Real.log (A₁.card : ℝ) + Real.log ((c / 2) ^ q) :=
            Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.rpow_pos_of_pos hc2_pos q))
      _ = Real.log (A₁.card : ℝ) + q * Real.log (c / 2) := by rw [Real.log_rpow hc2_pos]
  have hexp_ge : Real.log (c / 2) ≤ ∑ z : Fin k → α, uniformFinset A₁ z * Real.log (μ z) := by
    calc
      Real.log (c / 2)
          = (∑ z : Fin k → α, uniformFinset A₁ z) * Real.log (c / 2) := by
            rw [sum_uniformFinset hA₁, one_mul]
      _ = ∑ z : Fin k → α, uniformFinset A₁ z * Real.log (c / 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ z : Fin k → α, uniformFinset A₁ z * Real.log (μ z) := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hz : z ∈ A₁
            · exact mul_le_mul_of_nonneg_left
                (Real.log_le_log hc2_pos (le_of_lt (hconst z hz).1)) (uniformFinset_nonneg A₁ z)
            · simp [uniformFinset, hz]
  have hHν : shannonEntropy (uniformFinset A₁) = Real.log (A₁.card : ℝ) :=
    shannonEntropy_uniformFinset hA₁
  nlinarith

private lemma tree_lq_telescoping_identity {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ_nonneg : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z, μ z = 1)
    {A₁ : Finset (Fin k → α)} (hA₁ : A₁.Nonempty)
    (hν_abs_μ : ∀ z, 0 < uniformFinset A₁ z → 0 < μ z) (q : ℝ) :
    q * (∑ z : Fin k → α, uniformFinset A₁ z * Real.log (μ z)) +
        shannonEntropy (uniformFinset A₁) =
      ∑ s : Fin k, ∑ x : Fin s.val → α,
        treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
          (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
            shannonEntropy (treeCondDist (uniformFinset A₁) s x)) := by
  let ν : (Fin k → α) → ℝ := uniformFinset A₁
  have hν_nonneg : ∀ z, 0 ≤ ν z := uniformFinset_nonneg A₁
  have hν_sum : ∑ z, ν z = 1 := sum_uniformFinset hA₁
  have hlogμ_tel :
      ∑ z : Fin k → α, ν z * Real.log (μ z) =
        ∑ s : Fin k, ∑ x : Fin s.val → α, treePrefixMass ν s.val (le_of_lt s.isLt) x *
          ∑ y : α, treeCondDist ν s x y * Real.log (treeCondDist μ s x y) := by
    have hterm : ∀ z : Fin k → α,
        ν z * Real.log (μ z) =
          ∑ s : Fin k, ν z * Real.log (treeCondDist μ s (treePrefix s.val (le_of_lt s.isLt) z) (z s)) := by
      intro z
      rcases eq_or_lt_of_le (hν_nonneg z) with h0 | hpos
      · simp [← h0]
      · rw [log_eq_sum_log_treeCondDist hμ_nonneg hμ_sum (hν_abs_μ z hpos), Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact sum_tree_eval_prefix_coord hν_nonneg s (fun x y => Real.log (treeCondDist μ s x y))
  have hHν_tel : shannonEntropy ν = ∑ s : Fin k, condExpShannon A₁ s := by
    have hterm : ∀ z : Fin k → α,
        Real.negMulLog (ν z) =
          ∑ s : Fin k, ν z * (-Real.log (treeCondDist ν s (treePrefix s.val (le_of_lt s.isLt) z) (z s))) := by
      intro z
      rcases eq_or_lt_of_le (hν_nonneg z) with h0 | hpos
      · simp [← h0, Real.negMulLog]
      · rw [Real.negMulLog, log_eq_sum_log_treeCondDist hν_nonneg hν_sum hpos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    unfold shannonEntropy condExpShannon
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_tree_eval_prefix_coord hν_nonneg s (fun x y => -Real.log (treeCondDist ν s x y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.negMulLog]; ring
  change q * (∑ z : Fin k → α, ν z * Real.log (μ z)) + shannonEntropy ν =
    ∑ s : Fin k, ∑ x : Fin s.val → α, treePrefixMass ν s.val (le_of_lt s.isLt) x *
      (q * (∑ y : α, treeCondDist ν s x y * Real.log (treeCondDist μ s x y)) +
        shannonEntropy (treeCondDist ν s x))
  rw [hlogμ_tel, hHν_tel, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold condExpShannon
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Full Multiscale Jensen + Gibbs $L^q$-Telescoping Lemma**:
On a finite `k`-level tree `Fin k → α` with leaf probability measure `μ`, nonempty subset `A₁`
where `μ` is factor-2 constant (`c / 2 < μ z ≤ c` for all `z ∈ A₁`), `1 < q`, scale subset `S`,
and level-`s` conditional $L^q$-sum bounds `∑ y, (μ^x y)^q ≤ M s`:
`log(2^(-q) * ∑_{z ∈ A₁} μ(z)^q) ≤ ∑_{s ∈ Sᶜ} log(M s) - (q - 1) * ∑_{s ∈ S} condExpShannon A₁ s`. -/
theorem theoremA1b_jensen_gibbs_lq_telescoping {k : ℕ} {α : Type*} [Fintype α]
    {μ : (Fin k → α) → ℝ} (hμ_nonneg : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z, μ z = 1)
    {A₁ : Finset (Fin k → α)} (hA₁ : A₁.Nonempty)
    {c q : ℝ} (hq : 1 < q)
    (hconst : ∀ z ∈ A₁, c / 2 < μ z ∧ μ z ≤ c)
    (S : Finset (Fin k)) (M : Fin k → ℝ)
    (hM : ∀ (s : Fin k) (x : Fin s.val → α),
      0 < treePrefixMass μ s.val (le_of_lt s.isLt) x →
      ∑ y : α, (treeCondDist μ s x y) ^ q ≤ M s) :
    Real.log ((2 : ℝ) ^ (-q) * ∑ z ∈ A₁, (μ z) ^ q) ≤
      (∑ s ∈ Sᶜ, Real.log (M s)) - (q - 1) * (∑ s ∈ S, condExpShannon A₁ s) := by
  have ⟨z₀, hz₀⟩ := hA₁
  have hc_pos : 0 < c := by linarith [(hconst z₀ hz₀).1, (hconst z₀ hz₀).2]
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  have hν_nonneg : ∀ z, 0 ≤ uniformFinset A₁ z := uniformFinset_nonneg A₁
  have hν_sum : ∑ z, uniformFinset A₁ z = 1 := sum_uniformFinset hA₁
  have hν_abs_μ : ∀ z, 0 < uniformFinset A₁ z → 0 < μ z := by
    intro z hz
    have hzA : z ∈ A₁ := by
      by_contra hnot
      simp [uniformFinset, hnot] at hz
    exact lt_trans hc2_pos (hconst z hzA).1
  have hlower := uniformFinset_log_lower_bound hμ_nonneg hA₁ hq hconst
  have htel := tree_lq_telescoping_identity hμ_nonneg hμ_sum hA₁ hν_abs_μ q
  have hfiber_pos_μ : ∀ (s : Fin k) (x : Fin s.val → α),
      0 < treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x →
      0 < treePrefixMass μ s.val (le_of_lt s.isLt) x := by
    intro s x hx
    unfold treePrefixMass at hx ⊢
    obtain ⟨z, hz_mem, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
    have hz_pos : 0 < uniformFinset A₁ z := lt_of_le_of_ne (hν_nonneg z) (Ne.symm hz_ne)
    exact Finset.sum_pos' (fun w _ => hμ_nonneg w) ⟨z, hz_mem, hν_abs_μ z hz_pos⟩
  have hfiber_abs : ∀ (s : Fin k) (x : Fin s.val → α),
      0 < treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x →
      ∀ y : α, 0 < treeCondDist (uniformFinset A₁) s x y → 0 < treeCondDist μ s x y := by
    intro s x hx y hy
    have hxμ : 0 < treePrefixMass μ s.val (le_of_lt s.isLt) x := hfiber_pos_μ s x hx
    unfold treeCondDist at hy ⊢
    have hnum_pos :
        0 < ∑ z ∈ Finset.univ.filter (fun z : Fin k → α =>
            treePrefix s.val (le_of_lt s.isLt) z = x ∧ z s = y), uniformFinset A₁ z :=
      (div_pos_iff_of_pos_right hx).mp hy
    obtain ⟨z, hz_mem, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hnum_pos)
    have hz_pos : 0 < uniformFinset A₁ z := lt_of_le_of_ne (hν_nonneg z) (Ne.symm hz_ne)
    exact div_pos (Finset.sum_pos' (fun w _ => hμ_nonneg w) ⟨z, hz_mem, hν_abs_μ z hz_pos⟩) hxμ
  have hbound_compl : ∀ s ∈ Sᶜ,
      ∑ x : Fin s.val → α, treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
        (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
          shannonEntropy (treeCondDist (uniformFinset A₁) s x)) ≤ Real.log (M s) := by
    intro s _
    calc
      ∑ x : Fin s.val → α, treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
          (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
            shannonEntropy (treeCondDist (uniformFinset A₁) s x))
          ≤ ∑ x : Fin s.val → α,
              treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x * Real.log (M s) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases eq_or_lt_of_le
              (treePrefixMass_nonneg hν_nonneg s.val (le_of_lt s.isLt) x) with h0 | hpos
            · simp [← h0]
            · have hxμ : 0 < treePrefixMass μ s.val (le_of_lt s.isLt) x := hfiber_pos_μ s x hpos
              have hb1 := jensen_gibbs_lq_step_bound1 hq
                (treeCondDist_nonneg hν_nonneg s x)
                (sum_treeCondDist (uniformFinset A₁) s x hpos)
                (treeCondDist_nonneg hμ_nonneg s x)
                (hfiber_abs s x hpos)
              have hqsum_pos : 0 < ∑ y : α, (treeCondDist μ s x y) ^ q :=
                sum_rpow_pos_of_sum_eq_one (treeCondDist_nonneg hμ_nonneg s x)
                  (sum_treeCondDist μ s x hxμ)
              exact mul_le_mul_of_nonneg_left
                (le_trans hb1 (Real.log_le_log hqsum_pos (hM s x hxμ))) (le_of_lt hpos)
      _ = (∑ x : Fin s.val → α,
            treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x) * Real.log (M s) := by
            rw [← Finset.sum_mul]
      _ = Real.log (M s) := by rw [sum_treePrefixMass, hν_sum, one_mul]
  have hbound_S : ∀ s ∈ S,
      ∑ x : Fin s.val → α, treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
        (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
          shannonEntropy (treeCondDist (uniformFinset A₁) s x)) ≤ -(q - 1) * condExpShannon A₁ s := by
    intro s _
    unfold condExpShannon
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases eq_or_lt_of_le
      (treePrefixMass_nonneg hν_nonneg s.val (le_of_lt s.isLt) x) with h0 | hpos
    · simp [← h0]
    · have hxμ : 0 < treePrefixMass μ s.val (le_of_lt s.isLt) x := hfiber_pos_μ s x hpos
      have hb2 := jensen_gibbs_lq_step_bound2 hq
        (treeCondDist_nonneg hν_nonneg s x)
        (sum_treeCondDist (uniformFinset A₁) s x hpos)
        (treeCondDist_nonneg hμ_nonneg s x)
        (sum_treeCondDist μ s x hxμ)
        (hfiber_abs s x hpos)
      calc
        treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))
            ≤ treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
                (-(q - 1) * shannonEntropy (treeCondDist (uniformFinset A₁) s x)) :=
              mul_le_mul_of_nonneg_left hb2 (le_of_lt hpos)
        _ = -(q - 1) * (treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
              shannonEntropy (treeCondDist (uniformFinset A₁) s x)) := by ring
  have hsplit :
      (∑ s : Fin k, ∑ x : Fin s.val → α,
          treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))) =
        (∑ s ∈ Sᶜ, ∑ x : Fin s.val → α,
          treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))) +
        (∑ s ∈ S, ∑ x : Fin s.val → α,
          treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))) := by
    have hunion : Sᶜ ∪ S = Finset.univ := by ext s; simp
    rw [← Finset.sum_union disjoint_compl_left, hunion]
  have hS_le :
      (∑ s ∈ S, ∑ x : Fin s.val → α,
          treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))) ≤
        -(q - 1) * (∑ s ∈ S, condExpShannon A₁ s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hbound_S
  have hSc_le :
      (∑ s ∈ Sᶜ, ∑ x : Fin s.val → α,
          treePrefixMass (uniformFinset A₁) s.val (le_of_lt s.isLt) x *
            (q * (∑ y : α, treeCondDist (uniformFinset A₁) s x y * Real.log (treeCondDist μ s x y)) +
              shannonEntropy (treeCondDist (uniformFinset A₁) s x))) ≤
        ∑ s ∈ Sᶜ, Real.log (M s) :=
    Finset.sum_le_sum hbound_compl
  linarith

end LocalFieldLqSlicing
