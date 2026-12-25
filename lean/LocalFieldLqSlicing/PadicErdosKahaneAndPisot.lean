module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LocalFieldLqSlicing

/-!
# p-Adic Erdős–Kahane Hensel Determinant, Strassmann & Pisot Pigeonhole

This file formalizes the finite-scale algebraic and combinatorial theorems of Theorem A3:
1. Exact `2 × 2` invertible Hensel determinant and bijectivity of the linearized Hensel map.
2. Exact mod-`p^(E*j)` Taylor linearization for `j ≥ 2` via the binomial theorem (`add_pow`).
3. Good-block lift cardinality bound `≤ 4`.
4. Finite-scale `p`-adic Erdős–Kahane bad-unit counting bound and asymptotic covering-exponent limit.
5. Finite-scale `p`-adic Pisot exact-overlap pigeonhole and Fourier non-decay factor bound.
6. Strassmann truncated-valuation lower bound.
-/

/-! ## Section 1: Exact 2 × 2 Invertible Hensel Determinant -/

/-- The `2 × 2` Hensel Jacobian determinant identity without `ℕ` subtraction, valid for all `n : ℕ`
over any commutative ring `R`. -/
theorem hensel_two_by_two_det_eq_succ {R : Type*} [CommRing R] (u₀ v₀ : R) (n : ℕ) :
    (n : R) * u₀ ^ n * v₀ * u₀ ^ (n + 2) -
      u₀ ^ (n + 1) * (((n + 1 : ℕ) : R) * u₀ ^ (n + 1) * v₀) =
    -(u₀ ^ (2 * n + 2) * v₀) := by
  push_cast
  ring

/-- The exact `2 × 2` Hensel Jacobian determinant identity for all `n ≥ 1` over any commutative
ring `R`. -/
theorem hensel_two_by_two_det_eq {R : Type*} [CommRing R] (u₀ v₀ : R) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * u₀ ^ (n - 1) * v₀ * u₀ ^ (n + 1) -
      u₀ ^ n * (((n + 1 : ℕ) : R) * u₀ ^ n * v₀) =
    -(u₀ ^ (2 * n) * v₀) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Whenever `u₀` and `v₀` are units in a commutative ring `R`, the `2 × 2` Hensel Jacobian
determinant is a unit for every `n ≥ 1`. -/
theorem hensel_two_by_two_det_isUnit {R : Type*} [CommRing R] {u₀ v₀ : R}
    (hu : IsUnit u₀) (hv : IsUnit v₀) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : R) * u₀ ^ (n - 1) * v₀ * u₀ ^ (n + 1) -
      u₀ ^ n * (((n + 1 : ℕ) : R) * u₀ ^ n * v₀)) := by
  rw [hensel_two_by_two_det_eq u₀ v₀ hn]
  exact ((hu.pow (2 * n)).mul hv).neg

/-- The `2 × 2` Hensel linearized lift map
`L(α, β) = (n * u₀^(n-1) * v₀ * α + u₀^n * β, (n+1) * u₀^n * v₀ * α + u₀^(n+1) * β)`. -/
def henselLinearMap {R : Type*} [CommRing R] (u₀ v₀ : R) (n : ℕ) : R × R → R × R :=
  fun ab =>
    ((n : R) * u₀ ^ (n - 1) * v₀ * ab.1 + u₀ ^ n * ab.2,
     ((n + 1 : ℕ) : R) * u₀ ^ n * v₀ * ab.1 + u₀ ^ (n + 1) * ab.2)

/-- Any `2 × 2` linear map over a commutative ring with unit determinant is bijective. -/
private theorem two_by_two_bijective_of_det_isUnit {R : Type*} [CommRing R] (a b c d : R)
    (hdet : IsUnit (a * d - b * c)) :
    Function.Bijective (fun ab : R × R => (a * ab.1 + b * ab.2, c * ab.1 + d * ab.2)) := by
  obtain ⟨u, hu⟩ := hdet
  have hmul : (u⁻¹ : Rˣ) * (a * d - b * c) = 1 := by
    rw [← hu]
    exact u.inv_mul
  refine Function.bijective_iff_has_inverse.mpr ⟨fun xy =>
      ((u⁻¹ : Rˣ) * (d * xy.1 - b * xy.2), (u⁻¹ : Rˣ) * (-c * xy.1 + a * xy.2)), ?_, ?_⟩
  · intro ⟨α, β⟩
    apply Prod.ext
    · calc
        (u⁻¹ : Rˣ) * (d * (a * α + b * β) - b * (c * α + d * β))
            = ((u⁻¹ : Rˣ) * (a * d - b * c)) * α := by ring
        _ = α := by rw [hmul, one_mul]
    · calc
        (u⁻¹ : Rˣ) * (-c * (a * α + b * β) + a * (c * α + d * β))
            = ((u⁻¹ : Rˣ) * (a * d - b * c)) * β := by ring
        _ = β := by rw [hmul, one_mul]
  · intro ⟨x, y⟩
    apply Prod.ext
    · calc
        a * ((u⁻¹ : Rˣ) * (d * x - b * y)) + b * ((u⁻¹ : Rˣ) * (-c * x + a * y))
            = ((u⁻¹ : Rˣ) * (a * d - b * c)) * x := by ring
        _ = x := by rw [hmul, one_mul]
    · calc
        c * ((u⁻¹ : Rˣ) * (d * x - b * y)) + d * ((u⁻¹ : Rˣ) * (-c * x + a * y))
            = ((u⁻¹ : Rˣ) * (a * d - b * c)) * y := by ring
        _ = y := by rw [hmul, one_mul]

/-- Over any commutative ring `R`, if `u₀` and `v₀` are units and `n ≥ 1`, the `2 × 2` Hensel
linear map `henselLinearMap u₀ v₀ n` is bijective. -/
theorem hensel_linear_map_bijective_ring {R : Type*} [CommRing R] {u₀ v₀ : R}
    (hu : IsUnit u₀) (hv : IsUnit v₀) {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (henselLinearMap u₀ v₀ n) := by
  exact two_by_two_bijective_of_det_isUnit
    ((n : R) * u₀ ^ (n - 1) * v₀) (u₀ ^ n)
    (((n + 1 : ℕ) : R) * u₀ ^ n * v₀) (u₀ ^ (n + 1))
    (hensel_two_by_two_det_isUnit hu hv hn)

/-- Instantiation on `ZMod (p ^ E)`: when `IsUnit u₀` and `IsUnit v₀` in `ZMod (p ^ E)` and
`n ≥ 1`, the `2 × 2` Hensel linear map is a bijection on `ZMod (p ^ E) × ZMod (p ^ E)`. -/
theorem hensel_linear_map_bijective {p E n : ℕ} (hn : 1 ≤ n)
    {u₀ v₀ : ZMod (p ^ E)} (hu : IsUnit u₀) (hv : IsUnit v₀) :
    Function.Bijective (henselLinearMap u₀ v₀ n) :=
  hensel_linear_map_bijective_ring hu hv hn

/-! ## Section 2: Exact Mod-`p^(E*j)` Taylor Linearization for `j ≥ 2` -/

/-- For `j ≥ 2`, the block exponent satisfies `E * j ≤ 2 * (E * (j - 1))`. -/
theorem block_exp_le_two_mul_pred {E j : ℕ} (hj : 2 ≤ j) :
    E * j ≤ 2 * (E * (j - 1)) := by
  have h1 : j ≤ 2 * (j - 1) := by omega
  calc
    E * j ≤ E * (2 * (j - 1)) := Nat.mul_le_mul_left E h1
    _ = 2 * (E * (j - 1)) := by ring

/-- Divisibility of `(p ^ (E * (j - 1))) ^ 2` by `p ^ (E * j)` for `j ≥ 2`. -/
theorem pow_block_dvd_sq {p E j : ℕ} (hj : 2 ≤ j) :
    p ^ (E * j) ∣ (p ^ (E * (j - 1))) ^ 2 := by
  rw [← pow_mul, mul_comm (E * (j - 1)) 2]
  exact Nat.pow_dvd_pow p (block_exp_le_two_mul_pred hj)

/-- Congruence `(p ^ (E * (j - 1))) ^ 2 ≡ 0 [MOD p ^ (E * j)]` for `j ≥ 2`. -/
theorem pow_block_sq_modEq_zero {p E j : ℕ} (hj : 2 ≤ j) :
    (p ^ (E * (j - 1))) ^ 2 ≡ 0 [MOD p ^ (E * j)] :=
  Nat.modEq_zero_iff_dvd.mpr (pow_block_dvd_sq hj)

/-- Exact mod-`p^(E*j)` first-order Taylor expansion of `(u₀ + α * p^(E*(j-1))) ^ n` via the
binomial theorem `add_pow`, for `j ≥ 2` and `n ≥ 1`. -/
theorem hensel_pow_linearization_mod_pEj {p E j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (u₀ α : ℕ) :
    (u₀ + α * p ^ (E * (j - 1))) ^ n ≡
      u₀ ^ n + n * u₀ ^ (n - 1) * α * p ^ (E * (j - 1)) [MOD p ^ (E * j)] := by
  set m := p ^ (E * (j - 1))
  set M := p ^ (E * j)
  have hM : M ∣ m ^ 2 := pow_block_dvd_sq hj
  rw [add_comm u₀ (α * m), add_pow]
  cases n with
  | zero => omega
  | succ r =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_id, zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      mul_one, pow_one, Nat.add_sub_cancel, Nat.choose_one_right]
    have htail : M ∣ ∑ x ∈ Finset.range r,
        (α * m) ^ (x + 1 + 1) * u₀ ^ (r + 1 - (x + 1 + 1)) * (r + 1).choose (x + 1 + 1) := by
      refine Finset.dvd_sum fun x _ => ?_
      have hterm : m ^ 2 ∣ (α * m) ^ (x + 1 + 1) := by
        rw [mul_pow, pow_add, pow_add, pow_one]
        refine ⟨α ^ (x + 1 + 1) * m ^ x, ?_⟩
        ring
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hM hterm) _) _
    have hzero :
        (∑ x ∈ Finset.range r,
          (α * m) ^ (x + 1 + 1) * u₀ ^ (r + 1 - (x + 1 + 1)) * (r + 1).choose (x + 1 + 1)) ≡
        0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr htail
    have h1 := hzero.add_right (α * m * u₀ ^ r * (r + 1))
    have h2 := h1.add_right (u₀ ^ (r + 1))
    rw [zero_add] at h2
    have hrhs : α * m * u₀ ^ r * (r + 1) + u₀ ^ (r + 1) =
        u₀ ^ (r + 1) + (r + 1) * u₀ ^ r * α * m := by ring
    rwa [hrhs] at h2

/-- Exact mod-`p^(E*j)` first-order Taylor expansion of
`(u₀ + α * p^(E*(j-1))) ^ n * (v₀ + β * p^(E*(j-1)))` for `j ≥ 2` and `n ≥ 1`. -/
theorem hensel_uv_linearization_mod_pEj {p E j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (u₀ v₀ α β : ℕ) :
    (u₀ + α * p ^ (E * (j - 1))) ^ n * (v₀ + β * p ^ (E * (j - 1))) ≡
      u₀ ^ n * v₀ + (n * u₀ ^ (n - 1) * v₀ * α + u₀ ^ n * β) * p ^ (E * (j - 1))
      [MOD p ^ (E * j)] := by
  set m := p ^ (E * (j - 1))
  set M := p ^ (E * j)
  have hM : M ∣ m ^ 2 := pow_block_dvd_sq hj
  have hpow := hensel_pow_linearization_mod_pEj (p := p) (E := E) hj hn u₀ α
  have hmul := hpow.mul_right (v₀ + β * m)
  refine hmul.trans ?_
  have hexpand :
      (u₀ ^ n + n * u₀ ^ (n - 1) * α * m) * (v₀ + β * m) =
        (u₀ ^ n * v₀ + (n * u₀ ^ (n - 1) * v₀ * α + u₀ ^ n * β) * m) +
        (n * u₀ ^ (n - 1) * α * β) * m ^ 2 := by ring
  rw [hexpand]
  have hquad : (n * u₀ ^ (n - 1) * α * β) * m ^ 2 ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hM _)
  simpa [add_zero] using hquad.add_left (u₀ ^ n * v₀ + (n * u₀ ^ (n - 1) * v₀ * α + u₀ ^ n * β) * m)

/-! ## Section 3: Good-Block Lift Cardinality Bound `≤ 4` -/

/-- The bad residue box at scale `p^(E*j)` consisting of residues within `p^(E*(j-1))` of `0`
modulo `p^(E*j)`. -/
def inBadBox (p E j : ℕ) (z : ZMod (p ^ (E * j))) : Prop :=
  z.val < p ^ (E * (j - 1)) ∨ p ^ (E * j) - p ^ (E * (j - 1)) ≤ z.val

instance decidableInBadBox (p E j : ℕ) (z : ZMod (p ^ (E * j))) :
    Decidable (inBadBox p E j z) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Exact decomposition of `(c + A * m) % (m * B) / m` with no carry error: for `m > 0` and
`B > 0`, `((c + A * m) % (m * B)) / m = (c / m + A) % B`. -/
private theorem add_mul_mod_div_eq {c A m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    ((c + A * m) % (m * B)) / m = (c / m + A) % B := by
  set r := c % m
  set k := c / m + A
  have hr : r < m := Nat.mod_lt c hm
  have hc : c + A * m = r + m * k := by
    have hdiv : m * (c / m) + c % m = c := Nat.div_add_mod c m
    dsimp only [r, k]
    linarith
  rw [hc]
  have hlt : r + m * (k % B) < m * B := by
    have hkB : k % B + 1 ≤ B := Nat.succ_le_of_lt (Nat.mod_lt k hB)
    calc
      r + m * (k % B) < m + m * (k % B) := Nat.add_lt_add_right hr _
      _ = m * (k % B + 1) := by ring
      _ ≤ m * B := Nat.mul_le_mul_left m hkB
  have hmod : (r + m * k) % (m * B) = r + m * (k % B) := by
    have hdecomp : r + m * k = (r + m * (k % B)) + (m * B) * (k / B) := by
      have hk : B * (k / B) + k % B = k := Nat.div_add_mod k B
      calc
        r + m * k = r + m * (B * (k / B) + k % B) := by rw [hk]
        _ = (r + m * (k % B)) + (m * B) * (k / B) := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.add_mul_div_left r (k % B) hm, Nat.div_eq_of_lt hr, zero_add]

/-- Every element of `inBadBox p E j` has top-block quotient `⌊z.val / p^(E*(j-1))⌋` equal to
either `0` or `p^E - 1`. -/
private theorem inBadBox_div_eq_zero_or_pred {p E j : ℕ} (hp : 0 < p) (hj : 1 ≤ j)
    {z : ZMod (p ^ (E * j))} (hz : inBadBox p E j z) :
    z.val / p ^ (E * (j - 1)) = 0 ∨ z.val / p ^ (E * (j - 1)) = p ^ E - 1 := by
  set m := p ^ (E * (j - 1))
  set B := p ^ E
  have hm : 0 < m := pow_pos hp _
  have hB : 0 < B := pow_pos hp _
  have hM : p ^ (E * j) = m * B := by
    have hEj : E * j = E * (j - 1) + E := by
      cases j with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hEj, pow_add]
  have : NeZero (p ^ (E * j)) := ⟨Nat.ne_of_gt (pow_pos hp _)⟩
  rcases hz with hlt | hge
  · left
    exact Nat.div_eq_of_lt hlt
  · right
    have hzlt : z.val < m * B := by
      rw [← hM]
      exact z.val_lt
    have hsub : m * (B - 1) ≤ z.val := by
      have h1 : m * B - m = m * (B - 1) := by
        cases B with
        | zero => omega
        | succ b =>
          simp only [Nat.add_sub_cancel, mul_add, mul_one]
      rw [← h1, ← hM]
      exact hge
    have hle : B - 1 ≤ z.val / m := by
      rw [Nat.le_div_iff_mul_le hm]
      linarith
    have hlt_div : z.val / m < B := by
      rw [Nat.div_lt_iff_lt_mul hm]
      linarith
    omega

/-- Casting a natural coprime to `p` into `ZMod (p ^ E)` yields a unit. -/
private theorem isUnit_natCast_zmod_pow_of_not_dvd {p E a : ℕ} (hp : Nat.Prime p)
    (ha : ¬ p ∣ a) : IsUnit (a : ZMod (p ^ E)) := by
  have : NeZero (p ^ E) := ⟨Nat.ne_of_gt (pow_pos hp.pos _)⟩
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr ha).symm).pow_right E

/-- Good-block lift cardinality bound (`≤ 4`): for prime `p`, fixed `(u₀, v₀)` with `p ∤ u₀` and
`p ∤ v₀`, `j ≥ 2`, `n ≥ 1`, the number of lifts `(α, β) ∈ (ZMod (p^E))^2` such that both
`(u₀ + α.val * p^(E*(j-1)))^n * (v₀ + β.val * p^(E*(j-1)))` and
`(u₀ + α.val * p^(E*(j-1)))^(n+1) * (v₀ + β.val * p^(E*(j-1)))` fall in `inBadBox p E j` is at
most `4`. -/
theorem erdos_kahane_good_block_lift_card_le_four {p E j n : ℕ}
    (hp : Nat.Prime p) (hj : 2 ≤ j) (hn : 1 ≤ n)
    {u₀ v₀ : ℕ} (hu : ¬ p ∣ u₀) (hv : ¬ p ∣ v₀)
    [NeZero (p ^ E)] [NeZero (p ^ (E * j))] :
    (Finset.univ.filter fun ab : ZMod (p ^ E) × ZMod (p ^ E) =>
      let u := u₀ + ab.1.val * p ^ (E * (j - 1))
      let v := v₀ + ab.2.val * p ^ (E * (j - 1))
      inBadBox p E j ((u ^ n * v : ℕ) : ZMod (p ^ (E * j))) ∧
      inBadBox p E j ((u ^ (n + 1) * v : ℕ) : ZMod (p ^ (E * j)))).card ≤ 4 := by
  set m := p ^ (E * (j - 1))
  set B := p ^ E
  set M := p ^ (E * j)
  have hm : 0 < m := pow_pos hp.pos _
  have hB : 0 < B := pow_pos hp.pos _
  have hM : M = m * B := by
    have hEj : E * j = E * (j - 1) + E := by
      cases j with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    dsimp only [M, m, B]
    rw [hEj, pow_add]
  let S : Finset (ZMod B) := {0, ((B - 1 : ℕ) : ZMod B)}
  let offset : ZMod B × ZMod B :=
    (((u₀ ^ n * v₀ / m : ℕ) : ZMod B), ((u₀ ^ (n + 1) * v₀ / m : ℕ) : ZMod B))
  let Φ : ZMod B × ZMod B → ZMod B × ZMod B := fun ab =>
    offset + henselLinearMap (u₀ : ZMod B) (v₀ : ZMod B) n ab
  have hΦ_inj : Function.Injective Φ := by
    have hbij := hensel_linear_map_bijective (p := p) (E := E) hn
      (isUnit_natCast_zmod_pow_of_not_dvd hp hu)
      (isUnit_natCast_zmod_pow_of_not_dvd hp hv)
    intro x y hxy
    exact hbij.1 (add_left_cancel hxy)
  have hcard_target : (S ×ˢ S).card ≤ 4 := by
    rw [Finset.card_product]
    have hS : S.card ≤ 2 := Finset.card_le_two
    nlinarith
  refine le_trans ?_ hcard_target
  refine Finset.card_le_card_of_injOn Φ ?_ (fun x _ y _ hxy => hΦ_inj hxy)
  intro ab hab
  rw [Finset.mem_coe, Finset.mem_filter] at hab
  rcases hab.2 with ⟨hb1, hb2⟩
  set u := u₀ + ab.1.val * m
  set v := v₀ + ab.2.val * m
  have hcoord : ∀ (k : ℕ) (hk : 1 ≤ k),
      ((((((u ^ k * v : ℕ) : ZMod M).val / m : ℕ) : ZMod B)) =
        ((u₀ ^ k * v₀ / m : ℕ) : ZMod B) +
          ((k : ZMod B) * (u₀ : ZMod B) ^ (k - 1) * (v₀ : ZMod B) * ab.1 +
            (u₀ : ZMod B) ^ k * ab.2)) := by
    intro k hk
    have hlin := hensel_uv_linearization_mod_pEj (p := p) (E := E) hj hk u₀ v₀ ab.1.val ab.2.val
    have hval : (((u ^ k * v : ℕ) : ZMod M).val) = (u ^ k * v) % M := ZMod.val_natCast M (u ^ k * v)
    have hM' : p ^ (E * j) = m * B := hM
    rw [hval, hlin, hM', add_mul_mod_div_eq hm hB]
    have hcast :
        (((u₀ ^ k * v₀ / m + (k * u₀ ^ (k - 1) * v₀ * ab.1.val + u₀ ^ k * ab.2.val)) % B : ℕ) :
          ZMod B) =
        ((u₀ ^ k * v₀ / m + (k * u₀ ^ (k - 1) * v₀ * ab.1.val + u₀ ^ k * ab.2.val) : ℕ) :
          ZMod B) := ZMod.natCast_mod _ B
    rw [hcast]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have hq1 : (Φ ab).1 = (((((u ^ n * v : ℕ) : ZMod M).val / m : ℕ) : ZMod B)) := by
    rw [hcoord n hn]
    rfl
  have hq2 : (Φ ab).2 = (((((u ^ (n + 1) * v : ℕ) : ZMod M).val / m : ℕ) : ZMod B)) := by
    have h := hcoord (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    rfl
  rw [Finset.mem_coe, Finset.mem_product]
  constructor
  · rw [hq1]
    rcases inBadBox_div_eq_zero_or_pred hp.pos (by omega) hb1 with h0 | h1
    · change (((((u ^ n * v : ℕ) : ZMod M).val / p ^ (E * (j - 1)) : ℕ) : ZMod B)) ∈ S
      rw [h0]
      simp [S]
    · change (((((u ^ n * v : ℕ) : ZMod M).val / p ^ (E * (j - 1)) : ℕ) : ZMod B)) ∈ S
      rw [h1]
      simp [S, B]
  · rw [hq2]
    rcases inBadBox_div_eq_zero_or_pred hp.pos (by omega) hb2 with h0 | h1
    · change (((((u ^ (n + 1) * v : ℕ) : ZMod M).val / p ^ (E * (j - 1)) : ℕ) : ZMod B)) ∈ S
      rw [h0]
      simp [S]
    · change (((((u ^ (n + 1) * v : ℕ) : ZMod M).val / p ^ (E * (j - 1)) : ℕ) : ZMod B)) ∈ S
      rw [h1]
      simp [S, B]

/-! ## Section 4: Finite-Scale p-Adic Erdős–Kahane Bad-Unit Counting Bound -/

/-- Exact fiberwise tree-counting bound: if a block-lifting tree of depth `J ≥ 1` has at most
`p^(2*E)` roots at block `1`, at most `B_bad ≤ J - 1` bad blocks among blocks `2, ..., J` where
each node has at most `p^(2*E)` lifts, and at every remaining good block each node has at most `4`
lifts, then the total cardinality at depth `J` is at most
`p ^ (2 * E) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad`. -/
theorem erdos_kahane_bad_units_card_bound {p E J B_bad : ℕ}
    (hp : 2 ≤ p) (hE : 1 ≤ E) (_hJ : 1 ≤ J) (hB : B_bad ≤ J - 1)
    (α : ℕ → Type*) [∀ t, DecidableEq (α t)]
    (S : ∀ t, Finset (α t))
    (proj : ∀ t, α (t + 1) → α t)
    (badBlocks : Finset (Fin (J - 1)))
    (hbad_card : badBlocks.card ≤ B_bad)
    (hroot : (S 0).card ≤ p ^ (2 * E))
    (hproj_mem : ∀ t, t < J - 1 → ∀ y ∈ S (t + 1), proj t y ∈ S t)
    (hbad_step : ∀ t (ht : t < J - 1), ⟨t, ht⟩ ∈ badBlocks →
      ∀ x ∈ S t, ((S (t + 1)).filter (fun y => proj t y = x)).card ≤ p ^ (2 * E))
    (hgood_step : ∀ t (ht : t < J - 1), ⟨t, ht⟩ ∉ badBlocks →
      ∀ x ∈ S t, ((S (t + 1)).filter (fun y => proj t y = x)).card ≤ 4) :
    (S (J - 1)).card ≤ p ^ (2 * E) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad := by
  have hstep : ∀ t (ht : t < J - 1) (c : ℕ),
      (∀ x ∈ S t, ((S (t + 1)).filter (fun y => proj t y = x)).card ≤ c) →
      (S (t + 1)).card ≤ (S t).card * c := by
    intro t ht c hc
    have hfib : (S (t + 1)).card = ∑ x ∈ S t, ((S (t + 1)).filter (fun y => proj t y = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := proj t) (s := S (t + 1)) (t := S t)
        (fun y hy => hproj_mem t ht y hy)
    rw [hfib]
    calc
      ∑ x ∈ S t, ((S (t + 1)).filter (fun y => proj t y = x)).card
          ≤ ∑ _x ∈ S t, c := Finset.sum_le_sum hc
      _ = (S t).card * c := by simp
  let badPrefix : ℕ → Finset ℕ := fun m =>
    (Finset.range m).filter (fun t => ∃ ht : t < J - 1, ⟨t, ht⟩ ∈ badBlocks)
  have hind : ∀ m (hm : m ≤ J - 1),
      (S m).card ≤ p ^ (2 * E) * 4 ^ (m - (badPrefix m).card) *
        (p ^ (2 * E)) ^ (badPrefix m).card := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa [badPrefix] using hroot
    | succ m ih =>
      intro hm
      have hm_lt : m < J - 1 := by omega
      have hih := ih (by omega)
      have hbadM_le : (badPrefix m).card ≤ m := by
        calc
          (badPrefix m).card ≤ (Finset.range m).card := Finset.card_filter_le _ _
          _ = m := Finset.card_range m
      by_cases hmem : ⟨m, hm_lt⟩ ∈ badBlocks
      · have hcard1 : (badPrefix (m + 1)).card = (badPrefix m).card + 1 := by
          have heq : badPrefix (m + 1) = insert m (badPrefix m) := by
            ext t
            simp only [badPrefix, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨ht_lt, ht_bad⟩
              by_cases htm : t = m
              · left; exact htm
              · right; exact ⟨by omega, ht_bad⟩
            · rintro (htm | ⟨ht_lt, ht_bad⟩)
              · rw [htm]
                exact ⟨Nat.lt_succ_self m, ⟨hm_lt, hmem⟩⟩
              · exact ⟨by omega, ht_bad⟩
          rw [heq, Finset.card_insert_of_notMem]
          simp [badPrefix]
        have hstep1 := hstep m hm_lt (p ^ (2 * E)) (hbad_step m hm_lt hmem)
        have hsub : m + 1 - (badPrefix (m + 1)).card = m - (badPrefix m).card := by omega
        rw [hsub, hcard1, pow_succ]
        calc
          (S (m + 1)).card ≤ (S m).card * p ^ (2 * E) := hstep1
          _ ≤ (p ^ (2 * E) * 4 ^ (m - (badPrefix m).card) *
                (p ^ (2 * E)) ^ (badPrefix m).card) * p ^ (2 * E) :=
            Nat.mul_le_mul_right _ hih
          _ = p ^ (2 * E) * 4 ^ (m - (badPrefix m).card) *
                ((p ^ (2 * E)) ^ (badPrefix m).card * p ^ (2 * E)) := by
            ring
      · have hcard1 : (badPrefix (m + 1)).card = (badPrefix m).card := by
          have heq : badPrefix (m + 1) = badPrefix m := by
            ext t
            simp only [badPrefix, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨ht_lt, ht_ex, ht_bad⟩
              refine ⟨?_, ⟨ht_ex, ht_bad⟩⟩
              by_contra hge
              have htm : t = m := by omega
              subst htm
              exact hmem ht_bad
            · rintro ⟨ht_lt, ht_bad⟩
              exact ⟨by omega, ht_bad⟩
          rw [heq]
        have hstep1 := hstep m hm_lt 4 (hgood_step m hm_lt hmem)
        have hsub : m + 1 - (badPrefix (m + 1)).card = (m - (badPrefix m).card) + 1 := by omega
        rw [hsub, hcard1, pow_succ]
        calc
          (S (m + 1)).card ≤ (S m).card * 4 := hstep1
          _ ≤ (p ^ (2 * E) * 4 ^ (m - (badPrefix m).card) *
                (p ^ (2 * E)) ^ (badPrefix m).card) * 4 :=
            Nat.mul_le_mul_right _ hih
          _ = p ^ (2 * E) * (4 ^ (m - (badPrefix m).card) * 4) *
                (p ^ (2 * E)) ^ (badPrefix m).card := by ring
  have hfull := hind (J - 1) le_rfl
  have hbad_eq : (badPrefix (J - 1)).card = badBlocks.card := by
    refine Finset.card_bij (fun t ht => ⟨t, (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)⟩)
      ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp ht
      exact hmem
    · intro t₁ _ t₂ _ h
      exact congrArg Fin.val h
    · intro b hb
      exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.isLt, ⟨b.isLt, hb⟩⟩, rfl⟩
  rw [hbad_eq] at hfull
  have h4_le : 4 ≤ p ^ (2 * E) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      _ ≤ p ^ (2 * E) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmono : 4 ^ (J - 1 - badBlocks.card) * (p ^ (2 * E)) ^ badBlocks.card ≤
      4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad := by
    have hsplit1 : J - 1 - badBlocks.card = (J - 1 - B_bad) + (B_bad - badBlocks.card) := by omega
    have hsplit2 : B_bad = badBlocks.card + (B_bad - badBlocks.card) := by omega
    have hrhs_pow : (p ^ (2 * E)) ^ B_bad =
        (p ^ (2 * E)) ^ badBlocks.card * (p ^ (2 * E)) ^ (B_bad - badBlocks.card) := by
      conv_lhs => rw [hsplit2, pow_add]
    rw [hsplit1, pow_add, hrhs_pow]
    calc
      4 ^ (J - 1 - B_bad) * 4 ^ (B_bad - badBlocks.card) * (p ^ (2 * E)) ^ badBlocks.card
          ≤ 4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ (B_bad - badBlocks.card) *
              (p ^ (2 * E)) ^ badBlocks.card := by
            gcongr
      _ = 4 ^ (J - 1 - B_bad) * ((p ^ (2 * E)) ^ badBlocks.card *
            (p ^ (2 * E)) ^ (B_bad - badBlocks.card)) := by ring
  calc
    (S (J - 1)).card ≤ p ^ (2 * E) * 4 ^ (J - 1 - badBlocks.card) * (p ^ (2 * E)) ^ badBlocks.card :=
      hfull
    _ = p ^ (2 * E) * (4 ^ (J - 1 - badBlocks.card) * (p ^ (2 * E)) ^ badBlocks.card) := by ring
    _ ≤ p ^ (2 * E) * (4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad) :=
      Nat.mul_le_mul_left _ hmono
    _ = p ^ (2 * E) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad := by ring

/-- Concrete block-lift projection from `(ZMod (p ^ (E * (t + 2))))²` to
`(ZMod (p ^ (E * (t + 1))))²` via `ZMod.castHom`. -/
def projUV (p E t : ℕ) [NeZero (p ^ (E * (t + 2)))] [NeZero (p ^ (E * (t + 1)))] :
    ZMod (p ^ (E * (t + 2))) × ZMod (p ^ (E * (t + 2))) →
    ZMod (p ^ (E * (t + 1))) × ZMod (p ^ (E * (t + 1))) :=
  let f := ZMod.castHom
    (Nat.pow_dvd_pow p (Nat.mul_le_mul_left E (Nat.le_succ (t + 1))))
    (ZMod (p ^ (E * (t + 1))))
  fun y => (f y.1, f y.2)

/-- Coordinate reconstruction for a single mod-`p^(E*(t+2))` lift projecting to `x` mod
`p^(E*(t+1))`. -/
private theorem zmod_castHom_lift_reconstruct {p E t : ℕ} (hp : 0 < p)
    [NeZero (p ^ (E * (t + 2)))] [NeZero (p ^ (E * (t + 1)))] [NeZero (p ^ E)]
    {z : ZMod (p ^ (E * (t + 2)))} {x : ZMod (p ^ (E * (t + 1)))}
    (hfz : ZMod.castHom
      (Nat.pow_dvd_pow p (Nat.mul_le_mul_left E (Nat.le_succ (t + 1))))
      (ZMod (p ^ (E * (t + 1)))) z = x) :
    ((x.val + (((z.val / p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ E)).val) *
        p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ (E * (t + 2)))) = z := by
  have hm : 0 < p ^ (E * (t + 1)) := pow_pos hp _
  have hM : p ^ (E * (t + 2)) = p ^ (E * (t + 1)) * p ^ E := by
    rw [show E * (t + 2) = E * (t + 1) + E by ring, pow_add]
  have hmod : z.val % p ^ (E * (t + 1)) = x.val := by
    have h1 : ZMod.castHom
        (Nat.pow_dvd_pow p (Nat.mul_le_mul_left E (Nat.le_succ (t + 1))))
        (ZMod (p ^ (E * (t + 1)))) (z.val : ZMod (p ^ (E * (t + 2)))) = x := by
      simpa [ZMod.natCast_zmod_val] using hfz
    rw [map_natCast] at h1
    rw [← h1, ZMod.val_natCast]
  have hdiv_lt : z.val / p ^ (E * (t + 1)) < p ^ E := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hzlt : z.val < p ^ (E * (t + 1)) * p ^ E := by
      rw [← hM]
      exact z.val_lt
    linarith
  have hα : (((z.val / p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ E))).val =
      z.val / p ^ (E * (t + 1)) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hval : x.val + (((z.val / p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ E))).val *
      p ^ (E * (t + 1)) = z.val := by
    rw [hα, ← hmod]
    have hdm := Nat.div_add_mod z.val (p ^ (E * (t + 1)))
    linarith
  rw [hval, ZMod.natCast_zmod_val]

/-- Concrete wiring of `erdos_kahane_good_block_lift_card_le_four` into
`erdos_kahane_bad_units_card_bound` for a sequence of unit-pair sets `S t` over
`(ZMod (p ^ (E * (t + 1))))²` connected by `projUV`. -/
theorem erdos_kahane_concrete_bad_units_tree_card_bound {p E J B_bad : ℕ}
    (hp : Nat.Prime p) [NeZero p] (hE : 1 ≤ E) (hJ : 1 ≤ J) (hB : B_bad ≤ J - 1)
    (badBlocks : Finset (Fin (J - 1))) (hbad_card : badBlocks.card ≤ B_bad)
    (S : ∀ t, Finset (ZMod (p ^ (E * (t + 1))) × ZMod (p ^ (E * (t + 1)))))
    (hproj_mem : ∀ t, t < J - 1 → ∀ y ∈ S (t + 1), projUV p E t y ∈ S t)
    (hgood : ∀ t (ht : t < J - 1), ⟨t, ht⟩ ∉ badBlocks →
      ∃ n : ℕ, 1 ≤ n ∧
        ∀ y ∈ S (t + 1),
          ¬ p ∣ (projUV p E t y).1.val ∧
          ¬ p ∣ (projUV p E t y).2.val ∧
          inBadBox p E (t + 2) (y.1 ^ n * y.2) ∧
          inBadBox p E (t + 2) (y.1 ^ (n + 1) * y.2)) :
    (S (J - 1)).card ≤ p ^ (2 * E) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * E)) ^ B_bad := by
  have hroot : (S 0).card ≤ p ^ (2 * E) := by
    calc
      (S 0).card ≤ Fintype.card (ZMod (p ^ (E * (0 + 1))) × ZMod (p ^ (E * (0 + 1)))) :=
        Finset.card_le_univ (S 0)
      _ = p ^ (2 * E) := by
        simp [Fintype.card_prod, ZMod.card, two_mul, pow_add]
  have hlift_inj : ∀ (t : ℕ) (x : ZMod (p ^ (E * (t + 1))) × ZMod (p ^ (E * (t + 1)))),
      Set.InjOn
        (fun y : ZMod (p ^ (E * (t + 2))) × ZMod (p ^ (E * (t + 2))) =>
          ((((y.1.val / p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ E)),
            ((y.2.val / p ^ (E * (t + 1)) : ℕ) : ZMod (p ^ E)))))
        ↑((S (t + 1)).filter (fun y => projUV p E t y = x)) := by
    intro t x y₁ hy₁ y₂ hy₂ hEq
    dsimp only at hEq
    rcases Prod.mk.inj hEq with ⟨hEq1, hEq2⟩
    have h1 : projUV p E t y₁ = x := (Finset.mem_filter.mp hy₁).2
    have h2 : projUV p E t y₂ = x := (Finset.mem_filter.mp hy₂).2
    have h1_1 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos (congrArg Prod.fst h1)
    have h1_2 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos (congrArg Prod.snd h1)
    have h2_1 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos (congrArg Prod.fst h2)
    have h2_2 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos (congrArg Prod.snd h2)
    apply Prod.ext
    · rw [← h1_1, ← h2_1, hEq1]
    · rw [← h1_2, ← h2_2, hEq2]
  refine erdos_kahane_bad_units_card_bound hp.two_le hE hJ hB
    (fun t => ZMod (p ^ (E * (t + 1))) × ZMod (p ^ (E * (t + 1))))
    S (fun t => projUV p E t) badBlocks hbad_card hroot hproj_mem ?_ ?_
  · intro t _ _ x _
    calc
      ((S (t + 1)).filter (fun y => projUV p E t y = x)).card
          ≤ (Finset.univ : Finset (ZMod (p ^ E) × ZMod (p ^ E))).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) (hlift_inj t x)
      _ = p ^ (2 * E) := by
            simp [Finset.card_univ, Fintype.card_prod, ZMod.card, two_mul, pow_add]
  · intro t ht hnotbad x _
    set F := (S (t + 1)).filter (fun y => projUV p E t y = x)
    rcases F.eq_empty_or_nonempty with hempty | ⟨y₀, hy₀⟩
    · simp [hempty]
    · obtain ⟨n, hn, hygood⟩ := hgood t ht hnotbad
      have hy₀_mem : y₀ ∈ S (t + 1) := (Finset.mem_filter.mp hy₀).1
      have hy₀_proj : projUV p E t y₀ = x := (Finset.mem_filter.mp hy₀).2
      have h0 := hygood y₀ hy₀_mem
      rw [hy₀_proj] at h0
      refine le_trans ?_
        (erdos_kahane_good_block_lift_card_le_four (p := p) (E := E) (j := t + 2) (n := n)
          hp (by omega) hn h0.1 h0.2.1)
      refine Finset.card_le_card_of_injOn _ ?_ (hlift_inj t x)
      intro y hy
      rw [Finset.mem_coe] at hy ⊢
      have hy_mem : y ∈ S (t + 1) := (Finset.mem_filter.mp hy).1
      have hy_proj : projUV p E t y = x := (Finset.mem_filter.mp hy).2
      have hrec1 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos
        (congrArg Prod.fst hy_proj)
      have hrec2 := zmod_castHom_lift_reconstruct (p := p) (E := E) (t := t) hp.pos
        (congrArg Prod.snd hy_proj)
      have hg := hygood y hy_mem
      have hsub : t + 2 - 1 = t + 1 := by omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa only [hsub, Nat.cast_mul, Nat.cast_pow, hrec1, hrec2] using hg.2.2.1
      · simpa only [hsub, Nat.cast_mul, Nat.cast_pow, hrec1, hrec2] using hg.2.2.2

/-- Exact finite-scale covering exponent upper bound derived from `erdos_kahane_bad_units_card_bound`:
when `E = e * L`, `B_bad ≤ J / (2 * L)`, and `2 * e * L * log p ≤ J * log 2`, the normalized
covering exponent `log(p^(2*E) * 4^(J - 1 - B_bad) * (p^(2*E))^B_bad) / log(p^(E*J))` is at most
`(1 + 3 * log 2 / (e * log p)) / L`. -/
theorem erdos_kahane_covering_exponent_bound {p e L J B_bad : ℕ}
    (hp : 2 ≤ p) (he : 1 ≤ e) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hB : B_bad ≤ J / (2 * L))
    (hJ_large : 2 * (e : ℝ) * (L : ℝ) * Real.log p ≤ (J : ℝ) * Real.log 2) :
    Real.log ((p ^ (2 * (e * L)) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * (e * L))) ^ B_bad : ℕ) : ℝ) /
      Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) ≤
    (1 + 3 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hnum_cast :
      ((p ^ (2 * (e * L)) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * (e * L))) ^ B_bad : ℕ) : ℝ) =
      (p : ℝ) ^ (2 * (e * L)) * ((4 : ℝ) ^ (J - 1 - B_bad)) * ((p : ℝ) ^ (2 * (e * L))) ^ B_bad := by
    push_cast
    rfl
  have hden_cast : ((p ^ ((e * L) * J) : ℕ) : ℝ) = (p : ℝ) ^ ((e * L) * J) := by
    push_cast
    rfl
  rw [hnum_cast, hden_cast, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    ring
  rw [hlog4]
  have hB_real : (B_bad : ℝ) ≤ (J : ℝ) / (2 * (L : ℝ)) := by
    have h1 : B_bad * (2 * L) ≤ J := by
      calc
        B_bad * (2 * L) ≤ (J / (2 * L)) * (2 * L) := Nat.mul_le_mul_right _ hB
        _ ≤ J := Nat.div_mul_le_self J (2 * L)
    have h2 : (B_bad : ℝ) * (2 * (L : ℝ)) ≤ (J : ℝ) := by exact_mod_cast h1
    rw [le_div_iff₀ (by positivity)]
    exact h2
  have hsub_le : ((J - 1 - B_bad : ℕ) : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast (by omega : J - 1 - B_bad ≤ J)
  have hden_eq : (((e * L * J : ℕ) : ℝ) * Real.log p) = (e : ℝ) * (L : ℝ) * (J : ℝ) * Real.log p := by
    push_cast
    ring
  rw [hden_eq, div_le_iff₀ (by positivity)]
  have h1 : ((2 * (e * L) : ℕ) : ℝ) * Real.log p = 2 * (e : ℝ) * (L : ℝ) * Real.log p := by
    push_cast; ring
  have h2 : (B_bad : ℝ) * (2 * (e : ℝ) * (L : ℝ) * Real.log p) ≤
      (e : ℝ) * (J : ℝ) * Real.log p := by
    have hmul := mul_le_mul_of_nonneg_right hB_real
      (by positivity : 0 ≤ 2 * (e : ℝ) * (L : ℝ) * Real.log p)
    calc
      (B_bad : ℝ) * (2 * (e : ℝ) * (L : ℝ) * Real.log p)
          ≤ (J : ℝ) / (2 * (L : ℝ)) * (2 * (e : ℝ) * (L : ℝ) * Real.log p) := hmul
      _ = (e : ℝ) * (J : ℝ) * Real.log p := by field_simp
  have h3 : ((J - 1 - B_bad : ℕ) : ℝ) * (2 * Real.log 2) ≤ 2 * (J : ℝ) * Real.log 2 := by
    nlinarith
  have hrhs :
      (1 + 3 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) *
        ((e : ℝ) * (L : ℝ) * (J : ℝ) * Real.log p) =
      (e : ℝ) * (J : ℝ) * Real.log p + 3 * (J : ℝ) * Real.log 2 := by
    field_simp
  rw [hrhs, h1]
  linarith

/-- Exact asymptotic covering-exponent limit: as `L → ∞`, the covering exponent
`(1 + 3 * Real.log 2 / (e * Real.log p)) / L` tends to `0`. -/
theorem erdos_kahane_covering_exponent_tendsto_zero (p e : ℕ) :
    Filter.Tendsto
      (fun L : ℕ => (1 + 3 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Elementary partial binomial sum bound: `∑_{k=0}^B C(n, k) ≤ 2^n` for `B ≤ n`. -/
theorem sum_choose_le_two_pow {n B : ℕ} (hB : B ≤ n) :
    ∑ k ∈ Finset.range (B + 1), n.choose k ≤ 2 ^ n := by
  calc
    ∑ k ∈ Finset.range (B + 1), n.choose k
        ≤ ∑ k ∈ Finset.range (n + 1), n.choose k :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hB))
    _ = 2 ^ n := Nat.sum_range_choose n

/-- Full binomial-sum covering exponent upper bound: summing over all `≤ B_bad`-element bad-block
subsets multiplies the tree bound by `∑_{k=0}^{B_bad} C(J - 1, k) ≤ 2^(J - 1)`, bumping the
`3 * log 2` constant cleanly to `4 * log 2`. -/
theorem erdos_kahane_binomial_covering_exponent_bound {p e L J B_bad : ℕ}
    (hp : 2 ≤ p) (he : 1 ≤ e) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hB : B_bad ≤ J / (2 * L))
    (hJ_large : 2 * (e : ℝ) * (L : ℝ) * Real.log p ≤ (J : ℝ) * Real.log 2) :
    Real.log (((∑ k ∈ Finset.range (B_bad + 1), (J - 1).choose k) *
        (p ^ (2 * (e * L)) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * (e * L))) ^ B_bad) : ℕ) : ℝ) /
      Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) ≤
    (1 + 4 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) := by
  set S_bin : ℕ := ∑ k ∈ Finset.range (B_bad + 1), (J - 1).choose k
  set N_tree : ℕ := p ^ (2 * (e * L)) * 4 ^ (J - 1 - B_bad) * (p ^ (2 * (e * L))) ^ B_bad
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hB_le : B_bad ≤ J - 1 := by
    have h1 : B_bad * (2 * L) ≤ J :=
      le_trans (Nat.mul_le_mul_right _ hB) (Nat.div_mul_le_self J (2 * L))
    have h2 : 2 * B_bad ≤ B_bad * (2 * L) := by nlinarith
    omega
  have hS_pos : 0 < S_bin := by
    have h0 : 1 ≤ S_bin := by
      have hmem : 0 ∈ Finset.range (B_bad + 1) := Finset.mem_range.mpr (Nat.succ_pos B_bad)
      simpa using Finset.single_le_sum (f := fun k => (J - 1).choose k) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hS_le : S_bin ≤ 2 ^ (J - 1) := sum_choose_le_two_pow hB_le
  have hN_pos : 0 < N_tree := by
    have hp0 : 0 < p := by omega
    positivity
  have hden_eq :
      Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) = (e : ℝ) * (L : ℝ) * (J : ℝ) * Real.log p := by
    have hcast : ((p ^ ((e * L) * J) : ℕ) : ℝ) = (p : ℝ) ^ ((e * L) * J) := by push_cast; rfl
    rw [hcast, Real.log_pow]
    push_cast
    ring
  have hden_pos : 0 < Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) := by
    rw [hden_eq]
    positivity
  have hlog_S : Real.log (S_bin : ℝ) ≤ (J : ℝ) * Real.log 2 := by
    calc
      Real.log (S_bin : ℝ) ≤ Real.log ((2 ^ (J - 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hS_pos) (by exact_mod_cast hS_le)
      _ = ((J - 1 : ℕ) : ℝ) * Real.log 2 := by
        have hcast : ((2 ^ (J - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (J - 1) := by push_cast; rfl
        rw [hcast, Real.log_pow]
      _ ≤ (J : ℝ) * Real.log 2 := by
        have hJm1 : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : J - 1 ≤ J)
        nlinarith
  have hdiv_S :
      Real.log (S_bin : ℝ) / Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) ≤
        (Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog_S (le_of_lt hden_pos)
    refine le_trans h1 ?_
    rw [hden_eq]
    have heq :
        (J : ℝ) * Real.log 2 / ((e : ℝ) * (L : ℝ) * (J : ℝ) * Real.log p) =
          (Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) := by
      field_simp
    rw [heq]
  have hdiv_N := erdos_kahane_covering_exponent_bound hp he hL hJ hB hJ_large
  have hsplit :
      Real.log ((S_bin * N_tree : ℕ) : ℝ) / Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) =
        Real.log (S_bin : ℝ) / Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) +
        Real.log (N_tree : ℝ) / Real.log ((p ^ ((e * L) * J) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hS_pos.ne') (by exact_mod_cast hN_pos.ne'),
      add_div]
  rw [hsplit]
  have hrhs :
      (Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) +
        (1 + 3 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) =
      (1 + 4 * Real.log 2 / ((e : ℝ) * Real.log p)) / (L : ℝ) := by
    ring
  linarith

/-! ## Section 5: Finite-Scale p-Adic Pisot Exact-Overlap Pigeonhole & Fourier Tail Bound -/

/-- Exact telescoping identity `(B - a) * ∑_{k=0}^{N-1} B^k * a^(N - 1 - k) + a^N = B^N` for
`a ≤ B`. -/
private theorem geom_sum_pow_mul_sub_add {a B : ℕ} (haB : a ≤ B) :
    ∀ N : ℕ, (B - a) * (∑ k : Fin N, B ^ k.val * a ^ (N - 1 - k.val)) + a ^ N = B ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum :
        ∑ i : Fin n, B ^ i.val * a ^ (n - i.val) =
        (∑ i : Fin n, B ^ i.val * a ^ (n - 1 - i.val)) * a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : n - i.val = (n - 1 - i.val) + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [hsum]
    have hsplit : a + (B - a) = B := Nat.add_sub_of_le haB
    calc
      (B - a) * ((∑ i : Fin n, B ^ i.val * a ^ (n - 1 - i.val)) * a + B ^ n) + a ^ (n + 1)
          = ((B - a) * (∑ i : Fin n, B ^ i.val * a ^ (n - 1 - i.val)) + a ^ n) * a +
              (B - a) * B ^ n := by rw [pow_succ]; ring
      _ = B ^ n * a + (B - a) * B ^ n := by rw [ih]
      _ = B ^ n * (a + (B - a)) := by ring
      _ = B ^ (n + 1) := by rw [hsplit, pow_succ]

/-- Elementary Bernoulli lower bound in `ℕ`: `B^N + N * B^(N - 1) ≤ (B + 1)^N` for `N ≥ 1`. -/
private theorem nat_pow_succ_ge_add_mul (B : ℕ) :
    ∀ {N : ℕ}, 1 ≤ N → B ^ N + N * B ^ (N - 1) ≤ (B + 1) ^ N := by
  intro N hN
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      calc
        B ^ (m + 2) + (m + 2) * B ^ (m + 1)
            ≤ (B ^ (m + 1) + (m + 1) * B ^ m) * (B + 1) := by
              have hexp :
                  (B ^ (m + 1) + (m + 1) * B ^ m) * (B + 1) =
                  B ^ (m + 2) + (m + 2) * B ^ (m + 1) + (m + 1) * B ^ m := by
                rw [pow_succ B (m + 1), pow_succ B m]
                ring
              omega
        _ ≤ (B + 1) ^ (m + 1) * (B + 1) := Nat.mul_le_mul_right (B + 1) hih
        _ = (B + 1) ^ (m + 2) := (pow_succ (B + 1) (m + 1)).symm

/-- Finite-scale `p`-adic Pisot exact-overlap pigeonhole (explicit threshold): for integers
`1 ≤ a < p^e`, finite digit set `D ⊆ [0, M]` with `|D| > p^e`, and every word length
`N ≥ M * p^e + 1`, the map `w : Fin N → D ↦ ∑_{k=0}^{N-1} w(k) * (p^e)^k * a^(N - 1 - k)` takes
values in `[0, M * (p^e)^N]` (cardinality `< |D|^N`), hence is **not injective**. -/
theorem padic_pisot_exact_overlap_pigeonhole_of_ge {a p e M N : ℕ}
    (ha : 1 ≤ a) (ha_lt : a < p ^ e) {D : Finset ℕ}
    (hD_bound : ∀ d ∈ D, d ≤ M) (hD_card : p ^ e < D.card)
    (hN : M * p ^ e + 1 ≤ N) :
    ¬ Function.Injective
        (fun w : Fin N → D =>
          ∑ k : Fin N, (w k : ℕ) * (p ^ e) ^ k.val * a ^ (N - 1 - k.val)) := by
  set B := p ^ e
  have hB2 : 2 ≤ B := by omega
  have hN1 : 1 ≤ N := by omega
  let f : (Fin N → D) → ℕ :=
    fun w => ∑ k : Fin N, (w k : ℕ) * B ^ k.val * a ^ (N - 1 - k.val)
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin N → D)) (Finset.range (M * B ^ N + 1)) := by
    intro w _
    rw [Finset.mem_coe, Finset.mem_range]
    have hgeom : ∑ k : Fin N, B ^ k.val * a ^ (N - 1 - k.val) ≤ B ^ N := by
      have hid := geom_sum_pow_mul_sub_add (le_of_lt ha_lt) N
      have hpos : 1 ≤ B - a := by omega
      calc
        ∑ k : Fin N, B ^ k.val * a ^ (N - 1 - k.val)
            ≤ (B - a) * ∑ k : Fin N, B ^ k.val * a ^ (N - 1 - k.val) :=
              Nat.le_mul_of_pos_left _ hpos
        _ ≤ B ^ N := by omega
    have hle : f w ≤ M * B ^ N := by
      calc
        f w = ∑ k : Fin N, (w k : ℕ) * (B ^ k.val * a ^ (N - 1 - k.val)) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin N, M * (B ^ k.val * a ^ (N - 1 - k.val)) :=
              Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hD_bound (w k).1 (w k).2)
        _ = M * ∑ k : Fin N, B ^ k.val * a ^ (N - 1 - k.val) := (Finset.mul_sum _ _ _).symm
        _ ≤ M * B ^ N := Nat.mul_le_mul_left M hgeom
    omega
  have hcard_lt : (Finset.range (M * B ^ N + 1)).card < (Finset.univ : Finset (Fin N → D)).card := by
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have h1 : B ^ N + N * B ^ (N - 1) ≤ (B + 1) ^ N := nat_pow_succ_ge_add_mul B hN1
    have h2 : (B + 1) ^ N ≤ D.card ^ N := Nat.pow_le_pow_left hD_card N
    have hBN : 2 ≤ B ^ N := by
      calc
        2 ≤ B := hB2
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ N := Nat.pow_le_pow_right (by omega) hN1
    have hBpred : 1 ≤ B ^ (N - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul_pow : (M * B + 1) * B ^ (N - 1) = M * B ^ N + B ^ (N - 1) := by
      have hpow : B * B ^ (N - 1) = B ^ N := by
        cases N with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ']
      calc
        (M * B + 1) * B ^ (N - 1) = M * (B * B ^ (N - 1)) + B ^ (N - 1) := by ring
        _ = M * B ^ N + B ^ (N - 1) := by rw [hpow]
    have hNmul : M * B ^ N + B ^ (N - 1) ≤ N * B ^ (N - 1) := by
      rw [← hmul_pow]
      exact Nat.mul_le_mul_right _ hN
    omega
  intro hinj
  obtain ⟨w₁, _, w₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  exact hne (hinj heq)

/-- Finite-scale `p`-adic Pisot exact-overlap pigeonhole: for integers `1 ≤ a < p^e` and finite
digit set `D ⊆ [0, M]` with `|D| > p^e`, for all sufficiently large `N`, the cylinder-sum map
`w : Fin N → D ↦ ∑_{k=0}^{N-1} w(k) * (p^e)^k * a^(N - 1 - k)` is **not injective**. -/
theorem padic_pisot_exact_overlap_pigeonhole {a p e M : ℕ}
    (ha : 1 ≤ a) (ha_lt : a < p ^ e) {D : Finset ℕ}
    (hD_bound : ∀ d ∈ D, d ≤ M) (hD_card : p ^ e < D.card) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ¬ Function.Injective
          (fun w : Fin N → D =>
            ∑ k : Fin N, (w k : ℕ) * (p ^ e) ^ k.val * a ^ (N - 1 - k.val)) :=
  ⟨M * p ^ e + 1, fun _ hN => padic_pisot_exact_overlap_pigeonhole_of_ge ha ha_lt hD_bound hD_card hN⟩

/-- Signed integer `p`-adic Pisot exact-overlap pigeonhole: for any signed integer `a : ℤ` with
`1 ≤ |a| < p^e` and any finite signed integer digit set `D ⊆ [-M, M]` with `|D| > p^e`, for all
sufficiently large `N`, the cylinder-sum map
`w : Fin N → D ↦ ∑_{k=0}^{N-1} w(k) * (p^e)^k * a^(N - 1 - k)` is **not injective**. -/
theorem padic_pisot_exact_overlap_pigeonhole_int {a : ℤ} {p e M : ℕ}
    (ha : 1 ≤ |a|) (ha_lt : |a| < (p ^ e : ℤ)) {D : Finset ℤ}
    (hD_bound : ∀ d ∈ D, |d| ≤ (M : ℤ)) (hD_card : p ^ e < D.card) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ¬ Function.Injective
          (fun w : Fin N → D =>
            ∑ k : Fin N, (w k : ℤ) * ((p ^ e : ℤ)) ^ k.val * a ^ (N - 1 - k.val)) := by
  set B := p ^ e
  have ha_nat_pos : 1 ≤ a.natAbs := by
    have : (1 : ℤ) ≤ (a.natAbs : ℤ) := by simpa [Int.natCast_natAbs] using ha
    exact_mod_cast this
  have ha_nat_lt : a.natAbs < B := by
    have : (a.natAbs : ℤ) < (B : ℤ) := by
      simpa [B, Int.natCast_natAbs, Nat.cast_pow] using ha_lt
    exact_mod_cast this
  have hB2 : 2 ≤ B := by omega
  refine ⟨2 * M * B + 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  let f : (Fin N → D) → ℤ :=
    fun w => ∑ k : Fin N, (w k : ℤ) * ((p ^ e : ℤ)) ^ k.val * a ^ (N - 1 - k.val)
  let K : ℕ := M * B ^ N
  have hmaps :
      Set.MapsTo f (Finset.univ : Finset (Fin N → D)) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
    intro w _
    rw [Finset.mem_coe, Finset.mem_Icc, ← abs_le]
    have hgeom : ∑ k : Fin N, B ^ k.val * a.natAbs ^ (N - 1 - k.val) ≤ B ^ N := by
      have hid := geom_sum_pow_mul_sub_add (le_of_lt ha_nat_lt) N
      have hpos : 1 ≤ B - a.natAbs := by omega
      calc
        ∑ k : Fin N, B ^ k.val * a.natAbs ^ (N - 1 - k.val)
            ≤ (B - a.natAbs) * ∑ k : Fin N, B ^ k.val * a.natAbs ^ (N - 1 - k.val) :=
              Nat.le_mul_of_pos_left _ hpos
        _ ≤ B ^ N := by omega
    calc
      |f w| ≤ ∑ k : Fin N, |(w k : ℤ) * ((p ^ e : ℤ)) ^ k.val * a ^ (N - 1 - k.val)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin N, |(w k : ℤ)| * ((B : ℤ) ^ k.val * (a.natAbs : ℤ) ^ (N - 1 - k.val)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hpabs : |(p : ℤ)| = (p : ℤ) := abs_of_nonneg (Nat.cast_nonneg p)
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, hpabs,
              ← Int.natCast_natAbs a, mul_assoc]
            simp [B]
      _ ≤ ∑ k : Fin N, (M : ℤ) * ((B : ℤ) ^ k.val * (a.natAbs : ℤ) ^ (N - 1 - k.val)) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hD_bound (w k).1 (w k).2) (by positivity)
      _ = (M : ℤ) * ((∑ k : Fin N, B ^ k.val * a.natAbs ^ (N - 1 - k.val) : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]
            congr 1
            push_cast
            rfl
      _ ≤ (M : ℤ) * ((B ^ N : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hgeom) (by positivity)
      _ = (K : ℤ) := by simp [K]
  have hcard_lt :
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).card < (Finset.univ : Finset (Fin N → D)).card := by
    have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
      rw [Int.card_Icc]
      have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hIcc, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have h1 : B ^ N + N * B ^ (N - 1) ≤ (B + 1) ^ N := nat_pow_succ_ge_add_mul B hN1
    have h2 : (B + 1) ^ N ≤ D.card ^ N := Nat.pow_le_pow_left hD_card N
    have hBN : 2 ≤ B ^ N := by
      calc
        2 ≤ B := hB2
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ N := Nat.pow_le_pow_right (by omega) hN1
    have hBpred : 1 ≤ B ^ (N - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul_pow : (2 * M * B + 1) * B ^ (N - 1) = 2 * K + B ^ (N - 1) := by
      have hpow : B * B ^ (N - 1) = B ^ N := by
        cases N with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ']
      calc
        (2 * M * B + 1) * B ^ (N - 1) = 2 * M * (B * B ^ (N - 1)) + B ^ (N - 1) := by ring
        _ = 2 * K + B ^ (N - 1) := by rw [hpow]; dsimp only [K]; ring
    have hNmul : 2 * K + B ^ (N - 1) ≤ N * B ^ (N - 1) := by
      rw [← hmul_pow]
      exact Nat.mul_le_mul_right _ hN
    omega
  intro hinj
  obtain ⟨w₁, _, w₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  exact hne (hinj heq)

/-- Uniform-digit Fourier transform factor of `D = Fin M` at frequency `r : ℝ`. -/
noncomputable def uniformDigitFourierFactor (M : ℕ) (r : ℝ) : ℂ :=
  ((1 : ℂ) / (M : ℂ)) * ∑ d : Fin M, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ))

/-- Elementary lower bound `1 - θ^2 / 2 ≤ cos θ` valid for every `θ : ℝ`. -/
private theorem one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hpy := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

/-- Lower bound on the uniform-digit Fourier factor for `D = Fin M`:
for `M ≥ 1` and `0 < r < 1 / (4 * M)`,
`‖(1/M) * ∑ d : Fin M, exp(2πi d r)‖ ≥ 1 - 2 * π^2 * M^2 * r^2`. -/
theorem padic_pisot_fourier_factor_ge_one_sub {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (_hr_pos : 0 < r) (_hr_lt : r < 1 / (4 * (M : ℝ))) :
    1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2 ≤ ‖uniformDigitFourierFactor M r‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine le_trans ?_ (Complex.re_le_norm (uniformDigitFourierFactor M r))
  have hre :
      (uniformDigitFourierFactor M r).re =
        (1 / (M : ℝ)) * ∑ d : Fin M, Real.cos (2 * Real.pi * (d : ℝ) * r) := by
    unfold uniformDigitFourierFactor
    have hcoef : ((1 : ℂ) / (M : ℂ)) = ((1 / (M : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoef, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have harg :
        (2 : ℂ) * ↑Real.pi * Complex.I * (d : ℂ) * (r : ℂ) =
          (((2 * Real.pi * (d : ℝ) * r : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hterm : ∀ d : Fin M,
      1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2 ≤ Real.cos (2 * Real.pi * (d : ℝ) * r) := by
    intro d
    have hcos := one_sub_sq_div_two_le_cos (2 * Real.pi * (d : ℝ) * r)
    have hd_le : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt d.isLt
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d.val
    have hsq : (d : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    have hbound : (2 * Real.pi * (d : ℝ) * r) ^ 2 / 2 ≤ 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2 := by
      have hrewrite : (2 * Real.pi * (d : ℝ) * r) ^ 2 / 2 =
          2 * Real.pi ^ 2 * (d : ℝ) ^ 2 * r ^ 2 := by ring
      rw [hrewrite]
      have hfac : 0 ≤ 2 * Real.pi ^ 2 * r ^ 2 := by positivity
      nlinarith
    linarith
  have hsum :
      (M : ℝ) * (1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2) ≤
        ∑ d : Fin M, Real.cos (2 * Real.pi * (d : ℝ) * r) := by
    calc
      (M : ℝ) * (1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2)
          = ∑ _d : Fin M, (1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ d : Fin M, Real.cos (2 * Real.pi * (d : ℝ) * r) :=
            Finset.sum_le_sum fun d _ => hterm d
  calc
    1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2
        = (1 / (M : ℝ)) * ((M : ℝ) * (1 - 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * r ^ 2)) := by
            field_simp
    _ ≤ (1 / (M : ℝ)) * ∑ d : Fin M, Real.cos (2 * Real.pi * (d : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Weierstrass finite-product lower bound: if `0 ≤ a k ≤ 1` for all `k`, then
`1 - ∑_{k=0}^{N-1} a k ≤ ∏_{k=0}^{N-1} (1 - a k)`. -/
private theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ)
    (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) :
    ∀ N : ℕ, 1 - ∑ k ∈ Finset.range N, a k ≤ ∏ k ∈ Finset.range N, (1 - a k) := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, a k :=
      Finset.sum_nonneg fun k _ => h0 k
    have h1sub : 0 ≤ 1 - a n := by linarith [h1 n]
    have hmul : (1 - ∑ k ∈ Finset.range n, a k) * (1 - a n) ≤
        (∏ k ∈ Finset.range n, (1 - a k)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih h1sub
    have hprod_nonneg : 0 ≤ (∑ k ∈ Finset.range n, a k) * a n :=
      mul_nonneg hsum_nonneg (h0 n)
    nlinarith

/-- Archimedean tail product bound for the `p`-adic Pisot Fourier factor: for `1 ≤ a < p^e` and
`M ≥ 1`, letting `q = a / p^e ∈ (0, 1)`, there exists a cutoff `k₀ : ℕ` such that for EVERY
truncation length `N : ℕ`, the finite Fourier product along the geometric sequence `q^(k₀ + k)`
is uniformly bounded below by `1 / 2 > 0`. -/
theorem padic_pisot_archimedean_tail_bound {a p e M : ℕ}
    (ha : 1 ≤ a) (ha_lt : a < p ^ e) (hM : 1 ≤ M) :
    ∃ k₀ : ℕ, ∀ N : ℕ,
      (1 / 2 : ℝ) ≤
        ∏ k ∈ Finset.range N,
          ‖uniformDigitFourierFactor M (((a : ℝ) / ((p ^ e : ℕ) : ℝ)) ^ (k₀ + k))‖ := by
  set q : ℝ := (a : ℝ) / ((p ^ e : ℕ) : ℝ)
  have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by
    have : 0 < p ^ e := by omega
    exact_mod_cast this
  have hq_pos : 0 < q := div_pos (by positivity) hpe_pos
  have hq_lt1 : q < 1 := by
    rw [div_lt_one hpe_pos]
    exact_mod_cast ha_lt
  have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have h1mq2_pos : 0 < 1 - q ^ 2 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Choose `k₀` so that `q^k₀ < 1 / (4 * M)` and `2 * π^2 * M^2 * q^(2*k₀) / (1 - q^2) ≤ 1 / 2`
  have htend_q : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq_pos) hq_lt1
  have htend_q2 : Filter.Tendsto (fun k : ℕ => (q ^ 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nonneg hq2_lt1
  have hε1 : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity
  have hε2 : (0 : ℝ) < (1 - q ^ 2) / (4 * Real.pi ^ 2 * (M : ℝ) ^ 2) := by positivity
  have hev1 : ∀ᶠ k in Filter.atTop, q ^ k < 1 / (4 * (M : ℝ)) :=
    (tendsto_order.mp htend_q).2 _ hε1
  have hev2 : ∀ᶠ k in Filter.atTop, (q ^ 2) ^ k < (1 - q ^ 2) / (4 * Real.pi ^ 2 * (M : ℝ) ^ 2) :=
    (tendsto_order.mp htend_q2).2 _ hε2
  obtain ⟨k₀, hk₁, hk₂⟩ := (hev1.and hev2).exists
  refine ⟨k₀, fun N => ?_⟩
  let err : ℕ → ℝ := fun k => 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ (k₀ + k)) ^ 2
  have htail_le : 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀ / (1 - q ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1mq2_pos]
    have hmul := mul_lt_mul_of_pos_left hk₂
      (by positivity : 0 < 4 * Real.pi ^ 2 * (M : ℝ) ^ 2)
    have hcancel :
        4 * Real.pi ^ 2 * (M : ℝ) ^ 2 * ((1 - q ^ 2) / (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) =
          1 - q ^ 2 := by field_simp
    rw [hcancel] at hmul
    linarith
  have herr_nonneg : ∀ k, 0 ≤ err k := fun k => by dsimp only [err]; positivity
  have herr_le1 : ∀ k, err k ≤ 1 := by
    intro k
    have hpow_le : (q ^ (k₀ + k)) ^ 2 ≤ (q ^ 2) ^ k₀ := by
      have h1 : (q ^ (k₀ + k)) ^ 2 = (q ^ 2) ^ k₀ * (q ^ 2) ^ k := by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm k₀ 2, mul_comm k 2, pow_mul, pow_mul]
      rw [h1]
      have hqk : (q ^ 2) ^ k ≤ 1 := pow_le_one₀ hq2_nonneg (le_of_lt hq2_lt1)
      have hq0 : 0 ≤ (q ^ 2) ^ k₀ := pow_nonneg hq2_nonneg k₀
      nlinarith
    have h0 : 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀ ≤ (1 - q ^ 2) / 2 := by
      have := (div_le_iff₀ h1mq2_pos).mp htail_le
      linarith
    have hconst_nonneg : 0 ≤ 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 := by positivity
    dsimp only [err]
    nlinarith
  have hsum_le : ∑ k ∈ Finset.range N, err k ≤ 1 / 2 := by
    have hrewrite :
        ∑ k ∈ Finset.range N, err k =
          (2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀) *
            ∑ k ∈ Finset.range N, (q ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [err]
      have hpow : (q ^ (k₀ + k)) ^ 2 = (q ^ 2) ^ k₀ * (q ^ 2) ^ k := by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm k₀ 2, mul_comm k 2, pow_mul, pow_mul]
      rw [hpow]
      ring
    rw [hrewrite]
    have hgeom : ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
      rw [geom_sum_eq (ne_of_lt hq2_lt1)]
      have h1 : ((q ^ 2) ^ N - 1) / (q ^ 2 - 1) = (1 - (q ^ 2) ^ N) / (1 - q ^ 2) := by
        have hne : q ^ 2 - 1 ≠ 0 := by linarith
        have hne' : 1 - q ^ 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [h1]
      have hpow_nonneg : 0 ≤ (q ^ 2) ^ N := pow_nonneg hq2_nonneg N
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mq2_pos)
    calc
      (2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀) * ∑ k ∈ Finset.range N, (q ^ 2) ^ k
          ≤ (2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀) * (1 / (1 - q ^ 2)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (q ^ 2) ^ k₀ / (1 - q ^ 2) := by ring
      _ ≤ 1 / 2 := htail_le
  have hfactor : ∀ k : ℕ,
      1 - err k ≤ ‖uniformDigitFourierFactor M (q ^ (k₀ + k))‖ := by
    intro k
    have hr_pos : 0 < q ^ (k₀ + k) := pow_pos hq_pos _
    have hr_lt : q ^ (k₀ + k) < 1 / (4 * (M : ℝ)) := by
      calc
        q ^ (k₀ + k) = q ^ k₀ * q ^ k := pow_add q k₀ k
        _ ≤ q ^ k₀ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (le_of_lt hq_pos) (le_of_lt hq_lt1)) (by positivity)
        _ = q ^ k₀ := mul_one _
        _ < 1 / (4 * (M : ℝ)) := hk₁
    exact padic_pisot_fourier_factor_ge_one_sub hM hr_pos hr_lt
  have hprod_ge :
      ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 - err k) ≤
        ∏ k ∈ Finset.range n, ‖uniformDigitFourierFactor M (q ^ (k₀ + k))‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range n, (1 - err k) :=
        Finset.prod_nonneg fun k _ => by linarith [herr_le1 k]
      exact mul_le_mul ih (hfactor n) (by linarith [herr_le1 n])
        (le_trans hprod_nonneg ih)
  have hprod_ge_N := hprod_ge N
  have hweier := one_sub_sum_le_prod_one_sub err herr_nonneg herr_le1 N
  linarith

/-! ## Section 6: Strassmann Truncated-Valuation Lower Bound -/

/-- Exact Strassmann valuation threshold: if `e ≥ 1` and `N₀ = s_max / e`, then every index
`j > N₀` satisfies `s_max < j * e`. -/
theorem strassmann_tail_valuation_strict_gt {s_max e j : ℕ} (he : 1 ≤ e) (hj : s_max / e < j) :
    s_max < j * e :=
  (Nat.div_lt_iff_lt_mul he).mp hj

/-- Divisibility form of the Strassmann tail bound: for `e ≥ 1` and every `j > s_max / e`,
`p^(s_max + 1)` divides `c * (p^e * u)^j` for every `c u : ℤ`. -/
theorem strassmann_tail_term_dvd {p e s_max j : ℕ} (he : 1 ≤ e) (hj : s_max / e < j)
    (c u : ℤ) :
    (p : ℤ) ^ (s_max + 1) ∣ c * ((p : ℤ) ^ e * u) ^ j := by
  have hlt : s_max + 1 ≤ e * j := by
    have := strassmann_tail_valuation_strict_gt he hj
    nlinarith
  rw [mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hlt) (u ^ j)) c

/-- Truncated polynomial congruence modulo `p^(s_max + 1)`: for any degree `n ≥ s_max / e`,
every term `j > s_max / e` of `∑_{j=0}^n c_j * (p^e * u)^j` vanishes modulo `p^(s_max + 1)`. -/
theorem strassmann_poly_tail_truncation_mod {p e s_max n : ℕ} (he : 1 ≤ e)
    (hn : s_max / e ≤ n) (c : ℕ → ℤ) (u : ℤ) :
    ∑ j ∈ Finset.range (n + 1), c j * ((p : ℤ) ^ e * u) ^ j ≡
      ∑ j ∈ Finset.range (s_max / e + 1), c j * ((p : ℤ) ^ e * u) ^ j
      [ZMOD (p : ℤ) ^ (s_max + 1)] := by
  set N₀ := s_max / e
  have hsub : Finset.range (N₀ + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hn)
  rw [← Finset.sum_sdiff hsub]
  have htail_dvd :
      (p : ℤ) ^ (s_max + 1) ∣
        ∑ j ∈ Finset.range (n + 1) \ Finset.range (N₀ + 1), c j * ((p : ℤ) ^ e * u) ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
    exact strassmann_tail_term_dvd he (by omega) (c j) u
  have htail_zero :
      (∑ j ∈ Finset.range (n + 1) \ Finset.range (N₀ + 1), c j * ((p : ℤ) ^ e * u) ^ j) ≡
      0 [ZMOD (p : ℤ) ^ (s_max + 1)] := Int.modEq_zero_iff_dvd.mpr htail_dvd
  simpa [zero_add] using htail_zero.add_right
    (∑ j ∈ Finset.range (N₀ + 1), c j * ((p : ℤ) ^ e * u) ^ j)

/-- Exact `p`-adic valuation dominance for every nonzero tail term `j > s_max / e`:
if `v_p(c 0) ≤ s_max`, `c j ≠ 0`, and `u ≠ 0`, then
`padicValInt p (c 0) < padicValInt p (c j * (p^e * u)^j)`. -/
theorem strassmann_poly_tail_valuation_strict_gt {p e s_max j : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hj : s_max / e < j) {c : ℕ → ℤ} {u : ℤ}
    (hc0_le : padicValInt p (c 0) ≤ s_max) (hcj : c j ≠ 0) (hu : u ≠ 0) :
    padicValInt p (c 0) < padicValInt p (c j * ((p : ℤ) ^ e * u) ^ j) := by
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpow_ne : ((p : ℤ) ^ e * u) ^ j ≠ 0 := pow_ne_zero j (mul_ne_zero (pow_ne_zero e hp_ne) hu)
  have hterm_ne : c j * ((p : ℤ) ^ e * u) ^ j ≠ 0 := mul_ne_zero hcj hpow_ne
  have hdvd : (p : ℤ) ^ (s_max + 1) ∣ c j * ((p : ℤ) ^ e * u) ^ j :=
    strassmann_tail_term_dvd he hj (c j) u
  have hle : s_max + 1 ≤ padicValInt p (c j * ((p : ℤ) ^ e * u) ^ j) := by
    rcases (padicValInt_dvd_iff (s_max + 1) _).mp hdvd with h0 | hle
    · exact absurd h0 hterm_ne
    · exact hle
  omega

end LocalFieldLqSlicing
