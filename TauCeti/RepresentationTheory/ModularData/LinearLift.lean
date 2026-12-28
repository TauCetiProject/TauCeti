/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.Modular.UniversalProperty
public import TauCeti.RepresentationTheory.ModularData.NumericalInput
import TauCeti.Algebra.Group.Pow
import TauCeti.RepresentationTheory.ModularData.LevelBound

/-!
# The twelve linear lifts of raw numerical modular data

A raw numerical input `a` satisfying the core conditions gives a projective representation of
`SL(2, ℤ)`: its `S`-matrix squares to `D² C` and `(S T) ^ 3 = p⁺ S²`. Following Ng–Rowell–Wen,
equations (16)–(17) and (39), choose a real number `D` with `D² = ∑ i, d i * conj (d i)` and a
real number `c` with `p⁺ = D exp (2πic/8)`. For each integer `α` the matrices

* `ρ_α(s) = ζ₄^(-α) S / D`, with `ζ₄ = i`;
* `ρ_α(t) = ζ₁₂^α exp (-2πic/24) T`, with `ζ₁₂ = exp (2πi/12)` and `T = diagonal θ`,

satisfy `ρ_α(s) ^ 2 = (-1) ^ α C`, `ρ_α(s) ^ 4 = 1` and `(ρ_α(s) ρ_α(t)) ^ 3 = ρ_α(s) ^ 2`. By the
presentation `SL(2, ℤ) = ⟨s, t | s⁴ = 1, (s t)³ = s²⟩`, they define a linear representation
`SL(2, ℤ) →* GL (Fin r) ℂ` sending `S` and `T` to `ρ_α(s)` and `ρ_α(t)`. The matrix `ρ_α(s)` is
symmetric and unitary, `ρ_α(t)` is unitary when the twists have absolute value one, and the order of
`T` divides the order of `ρ_α(t)` because `θ 0 = 1`. Only the residue of `α` modulo `12` matters;
the twelve residues are the twelve lifts of the source.

When a lift factors through `SL(2, ℤ/n)` for the exact order `n` of `ρ_α(t)` and the rank is at
most twelve, the level bound `TauCeti.ModularData.level_dvd` shows that `n`, and hence the order
of `T`, divides `2⁶ · 3³ · 5² · 7 · 11 · 13 · 17 · 19 · 23`. The factorization through
`SL(2, ℤ/n)` is a hypothesis: it is not a consequence of the core conditions.

## Main definitions

* `TauCeti.ModularData.NumericalInput.liftS`, `TauCeti.ModularData.NumericalInput.liftT`: the
  matrices `ρ_α(s)` and `ρ_α(t)`, with entries `TauCeti.ModularData.NumericalInput.liftS_apply`
  and `TauCeti.ModularData.NumericalInput.liftT_apply`.
* `TauCeti.ModularData.NumericalInput.CoreConditions.linearLift`: the linear representation
  `SL(2, ℤ) →* GL (Fin r) ℂ` of the `α`-th lift.

## Main statements

* `TauCeti.ModularData.NumericalInput.CoreConditions.liftS_sq`,
  `TauCeti.ModularData.NumericalInput.CoreConditions.liftS_pow_four`,
  `TauCeti.ModularData.NumericalInput.CoreConditions.liftS_mul_liftT_pow_three`: the lift
  relations.
* `TauCeti.ModularData.NumericalInput.CoreConditions.liftS_mul_conjTranspose`,
  `TauCeti.ModularData.NumericalInput.liftT_mul_conjTranspose`: unitarity, the latter for twists
  of absolute value one (`TauCeti.ModularData.NumericalInput.CoreConditions.norm_twists`).
* `TauCeti.ModularData.NumericalInput.isSymm_liftS`: `ρ_α(s)` is symmetric when `S` is.
* `TauCeti.ModularData.NumericalInput.liftS_add_mul_twelve`,
  `TauCeti.ModularData.NumericalInput.liftT_add_mul_twelve`,
  `TauCeti.ModularData.NumericalInput.liftS_emod_twelve`,
  `TauCeti.ModularData.NumericalInput.liftT_emod_twelve`,
  `TauCeti.ModularData.NumericalInput.CoreConditions.linearLift_emod_twelve`: the lifts depend only
  on `α` modulo `12`.
* `TauCeti.ModularData.NumericalInput.orderOf_diagonal_dvd_orderOf_liftT`: the order of `T`
  divides the order of every `ρ_α(t)`.
* `TauCeti.ModularData.NumericalInput.CoreConditions.orderOf_liftT_dvd`,
  `TauCeti.ModularData.NumericalInput.CoreConditions.orderOf_diagonal_dvd`: the uniform order
  bound in rank at most twelve for a lift factoring through `SL(2, ℤ/n)`.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, §II, equations (16)–(17) and (39), and Proposition II.4.
-/

public section

noncomputable section

open Complex
open scoped Matrix MatrixGroups Real ComplexOrder ComplexConjugate

namespace TauCeti.ModularData.NumericalInput

variable {r : ℕ} (a : NumericalInput r)

/-- The `s`-matrix `ρ_α(s) = ζ₄^(-α) S / D` of the `α`-th linear lift, with `ζ₄ = i`. -/
def liftS (D : ℝ) (α : ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  (I ^ (-α) / D) • a.S

/-- The `t`-matrix `ρ_α(t) = ζ₁₂^α exp (-2πic/24) T` of the `α`-th linear lift, with
`ζ₁₂ = exp (2πi/12)` and `T = diagonal θ`. -/
def liftT (c : ℝ) (α : ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  (exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24))) • Matrix.diagonal a.twists

theorem liftS_def (D : ℝ) (α : ℤ) : a.liftS D α = (I ^ (-α) / D) • a.S := (rfl)

/-- The entries of `ρ_α(s)` are those of `S` scaled by `ζ₄^(-α) / D`. -/
@[simp]
theorem liftS_apply (D : ℝ) (α : ℤ) (i j : Fin r) :
    a.liftS D α i j = I ^ (-α) / D * a.S i j := by
  rw [liftS_def, Matrix.smul_apply, smul_eq_mul]

/-- The matrix `ρ_α(s)` is unchanged when `α` moves by a multiple of `12`. -/
@[simp]
theorem liftS_add_mul_twelve (D : ℝ) (α k : ℤ) : a.liftS D (α + 12 * k) = a.liftS D α := by
  have h : I ^ (12 : ℤ) = 1 := by
    rw [zpow_ofNat, show 12 = 4 * 3 by norm_num, pow_mul, I_pow_four, one_pow]
  rw [liftS_def, liftS_def, neg_add, zpow_add₀ I_ne_zero, ← mul_neg, zpow_mul, h, one_zpow,
    mul_one]

/-- The matrix `ρ_α(s)` is unchanged when `α` moves by `12`. -/
@[simp]
theorem liftS_add_twelve (D : ℝ) (α : ℤ) : a.liftS D (α + 12) = a.liftS D α := by
  simpa using a.liftS_add_mul_twelve D α 1

/-- The matrix `ρ_α(s)` depends only on the residue of `α` modulo `12`. -/
@[simp]
theorem liftS_emod_twelve (D : ℝ) (α : ℤ) : a.liftS D (α % 12) = a.liftS D α := by
  rw [← a.liftS_add_mul_twelve D (α % 12) (α / 12), Int.emod_add_mul_ediv]

theorem liftT_def (c : ℝ) (α : ℤ) :
    a.liftT c α =
      (exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24))) • Matrix.diagonal a.twists :=
  (rfl)

/-- The matrix `ρ_α(t)` is the diagonal matrix of the twists scaled by `ζ₁₂^α exp (-2πic/24)`. -/
theorem liftT_eq_diagonal (c : ℝ) (α : ℤ) :
    a.liftT c α = Matrix.diagonal fun i =>
      exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24)) * a.twists i := by
  simp only [liftT_def, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul]

/-- The entries of `ρ_α(t)`: the scaled twist `ζ₁₂^α exp (-2πic/24) θ i` on the diagonal and `0`
off it. -/
@[simp]
theorem liftT_apply (c : ℝ) (α : ℤ) (i j : Fin r) :
    a.liftT c α i j =
      if i = j then exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24)) * a.twists i
      else 0 := by
  rw [liftT_eq_diagonal, Matrix.diagonal_apply]

/-- The matrix `ρ_α(t)` is unchanged when `α` moves by a multiple of `12`. -/
@[simp]
theorem liftT_add_mul_twelve (c : ℝ) (α k : ℤ) : a.liftT c (α + 12 * k) = a.liftT c α := by
  have h : exp (2 * π * I / 12) ^ (12 : ℤ) = 1 := by
    rw [zpow_ofNat, ← exp_natCast_mul, ← exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [liftT_def, liftT_def, zpow_add₀ (exp_ne_zero _), zpow_mul, h, one_zpow, mul_one]

/-- The matrix `ρ_α(t)` is unchanged when `α` moves by `12`. -/
@[simp]
theorem liftT_add_twelve (c : ℝ) (α : ℤ) : a.liftT c (α + 12) = a.liftT c α := by
  simpa using a.liftT_add_mul_twelve c α 1

/-- The matrix `ρ_α(t)` depends only on the residue of `α` modulo `12`. -/
@[simp]
theorem liftT_emod_twelve (c : ℝ) (α : ℤ) : a.liftT c (α % 12) = a.liftT c α := by
  rw [← a.liftT_add_mul_twelve c (α % 12) (α / 12), Int.emod_add_mul_ediv]

/-- The scalar `ζ₁₂^α exp (-2πic/24)` has absolute value one. -/
private theorem norm_liftT_scalar (c : ℝ) (α : ℤ) :
    ‖exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24))‖ = 1 := by
  have h (x : ℝ) : ‖exp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
  rw [norm_mul, norm_zpow, show 2 * π * I / 12 = ((2 * π / 12 : ℝ) : ℂ) * I by push_cast; ring,
    show -(2 * π * I * c / 24) = ((-(2 * π * c / 24)) : ℝ) * I by push_cast; ring, h, h,
    one_zpow, one_mul]

/-- The cube of `ζ₁₂^α exp (-2πic/24)` is `i ^ α exp (-2πic/8)`. -/
private theorem liftT_scalar_pow_three (c : ℝ) (α : ℤ) :
    (exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24))) ^ 3 =
      I ^ α * exp (-(2 * π * I * c / 8)) := by
  have h3 : exp (2 * π * I / 12) ^ 3 = I := by
    rw [← exp_natCast_mul]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h24 : exp (-(2 * π * I * c / 24)) ^ 3 = exp (-(2 * π * I * c / 8)) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, zpow_pow_eq_of_pow_eq h3, h24]

variable {a}

/-- If the transpose of `S` is `S`, then the transpose of `ρ_α(s)` is `ρ_α(s)`. -/
theorem isSymm_liftS (h : a.S.IsSymm) (D : ℝ) (α : ℤ) :
    (a.liftS D α).IsSymm :=
  h.smul _

/-- The order of `T = diagonal θ` divides the order of `ρ_α(t)` when `θ 0 = 1`: a power of
`ρ_α(t)` equal to `1` forces the same power of its scalar factor to be `1`. -/
theorem orderOf_diagonal_dvd_orderOf_liftT [NeZero r] (h0 : a.twists 0 = 1) (c : ℝ) (α : ℤ) :
    orderOf (Matrix.diagonal a.twists) ∣ orderOf (a.liftT c α) := by
  refine orderOf_dvd_iff_pow_eq_one.2 ?_
  set z := exp (2 * π * I / 12) ^ α * exp (-(2 * π * I * c / 24))
  set m := orderOf (a.liftT c α)
  have hT : z ^ m • Matrix.diagonal a.twists ^ m = 1 := by
    rw [← smul_pow, ← liftT_def, pow_orderOf_eq_one]
  have hz : z ^ m = 1 := by
    simpa [Matrix.diagonal_pow, h0] using congrFun (congrFun hT 0) 0
  rwa [hz, one_smul] at hT

/-- If every twist has absolute value one, then `ρ_α(t)` is unitary:
`ρ_α(t) ρ_α(t)ᴴ = 1`. -/
theorem liftT_mul_conjTranspose (h : ∀ i, ‖a.twists i‖ = 1) (c : ℝ) (α : ℤ) :
    a.liftT c α * (a.liftT c α)ᴴ = 1 := by
  have hθ : (fun i => a.twists i * conj (a.twists i)) = 1 := funext fun i => by
    rw [mul_conj', h i]
    simp
  rw [liftT_def, Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Complex.star_def, mul_conj', norm_liftT_scalar]
  simp [hθ]

namespace CoreConditions

variable [NeZero r] {N : ℕ} {D c : ℝ} (ha : a.CoreConditions N)
include ha

/-- A real square root of `D²` is nonzero, since `D² > 0` under the core conditions. -/
private theorem ofReal_ne_zero (hD : (D : ℂ) ^ 2 = a.dimensionSquared) : (D : ℂ) ≠ 0 := by
  rintro h
  rw [h, zero_pow two_ne_zero] at hD
  exact ha.dimensionSquared_pos.ne' hD.symm

variable (hD : (D : ℂ) ^ 2 = a.dimensionSquared)
include hD

/-- **The first lift relation.** `ρ_α(s) ^ 2 = (-1) ^ α C`. -/
theorem liftS_sq (α : ℤ) : a.liftS D α ^ 2 = (-1 : ℂ) ^ α • a.chargeMatrix := by
  have hscalar : (I ^ (-α) / D) ^ 2 * a.dimensionSquared = (-1) ^ α := by
    have hD0 := ha.ofReal_ne_zero hD
    rw [← hD, div_pow, zpow_pow_eq_of_pow_eq I_sq, zpow_neg, ← inv_zpow, inv_neg_one]
    field_simp
  rw [liftS_def, smul_pow, sq a.S, ha.mul_self, smul_smul, hscalar]

/-- **The second lift relation.** `ρ_α(s) ^ 4 = 1`. -/
theorem liftS_pow_four (α : ℤ) : a.liftS D α ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by norm_num, pow_mul, ha.liftS_sq hD, smul_pow, sq a.chargeMatrix,
    a.chargeMatrix_mul_self ha.involutive_dual, zpow_pow_eq_of_pow_eq neg_one_sq, one_zpow,
    one_smul]

/-- **The third lift relation.** If `p⁺ = D exp (2πic/8)`, then
`(ρ_α(s) ρ_α(t)) ^ 3 = ρ_α(s) ^ 2`. -/
theorem liftS_mul_liftT_pow_three (hc : a.gaussPlus = D * exp (2 * π * I * c / 8)) (α : ℤ) :
    (a.liftS D α * a.liftT c α) ^ 3 = a.liftS D α ^ 2 := by
  have hI : I ^ (-α) * I ^ α = 1 := by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ I_ne_zero)]
  have he : exp (-(2 * π * I * c / 8)) * exp (2 * π * I * c / 8) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [liftS_def, liftT_def, smul_mul_smul_comm, smul_pow, ha.mul_diagonal_pow_three, smul_smul,
    smul_pow, ← sq a.S, mul_pow, liftT_scalar_pow_three, hc]
  congr 1
  calc (I ^ (-α) / D) ^ 3 * (I ^ α * exp (-(2 * π * I * c / 8))) *
        (D * exp (2 * π * I * c / 8))
      = (I ^ (-α) / D) ^ 2 * ((I ^ (-α) * I ^ α) * ((D : ℂ)⁻¹ * D) *
          (exp (-(2 * π * I * c / 8)) * exp (2 * π * I * c / 8))) := by ring
    _ = (I ^ (-α) / D) ^ 2 := by rw [hI, inv_mul_cancel₀ (ha.ofReal_ne_zero hD), he]; ring

/-- **Unitarity of `ρ_α(s)`.** `ρ_α(s) ρ_α(s)ᴴ = 1`. -/
theorem liftS_mul_conjTranspose (α : ℤ) : a.liftS D α * (a.liftS D α)ᴴ = 1 := by
  have hD0 := ha.ofReal_ne_zero hD
  have hstar : (star (I ^ (-α) / D) : ℂ) = I ^ α / D := by
    rw [star_div₀, star_zpow₀, Complex.star_def, conj_I, conj_ofReal, ← inv_I, inv_zpow',
      neg_neg]
  have hscalar : I ^ (-α) / D * (I ^ α / D) * D ^ 2 = 1 := by
    rw [zpow_neg]
    field_simp
  rw [liftS_def, Matrix.conjTranspose_smul, smul_mul_smul_comm, ha.mul_conjTranspose, smul_smul,
    hstar, ← hD, hscalar, one_smul]

variable (hc : a.gaussPlus = D * exp (2 * π * I * c / 8))
include hc

/-- **The `α`-th linear lift.** The representation `SL(2, ℤ) →* GL (Fin r) ℂ` sending `S` to
`ρ_α(s)` and `T` to `ρ_α(t)`, given by the presentation `SL(2, ℤ) = ⟨s, t | s⁴ = 1, (s t)³ = s²⟩`
in the form of `TauCeti.ModularGroup.slLiftST`. -/
def linearLift (α : ℤ) : SL(2, ℤ) →* GL (Fin r) ℂ :=
  (ModularGroup.slLiftST (a.liftS D α) (a.liftT c α) (ha.liftS_pow_four hD α)
    (ha.liftS_mul_liftT_pow_three hD hc α)).toHomUnits

/-- The `α`-th linear lift sends `S` to `ρ_α(s)`. -/
@[simp]
theorem linearLift_S (α : ℤ) :
    (ha.linearLift hD hc α _root_.ModularGroup.S : Matrix (Fin r) (Fin r) ℂ) = a.liftS D α := by
  simp [linearLift]

/-- The `α`-th linear lift sends `T` to `ρ_α(t)`. -/
@[simp]
theorem linearLift_T (α : ℤ) :
    (ha.linearLift hD hc α _root_.ModularGroup.T : Matrix (Fin r) (Fin r) ℂ) = a.liftT c α := by
  simp [linearLift]

/-- The `α`-th linear lift sends the central element `-1 = S²` to `ρ_α(s) ^ 2 = (-1) ^ α C`. -/
@[simp]
theorem linearLift_neg_one (α : ℤ) :
    (ha.linearLift hD hc α (-1) : Matrix (Fin r) (Fin r) ℂ) = (-1 : ℂ) ^ α • a.chargeMatrix := by
  rw [linearLift, MonoidHom.coe_toHomUnits, ModularGroup.slLiftST_neg_one, ha.liftS_sq hD]

/-- The `α`-th linear lift is unchanged when `α` moves by a multiple of `12`. -/
@[simp]
theorem linearLift_add_mul_twelve (α k : ℤ) :
    ha.linearLift hD hc (α + 12 * k) = ha.linearLift hD hc α := by
  simp only [linearLift, liftS_add_mul_twelve, liftT_add_mul_twelve]

/-- The `α`-th linear lift is unchanged when `α` moves by `12`. -/
@[simp]
theorem linearLift_add_twelve (α : ℤ) :
    ha.linearLift hD hc (α + 12) = ha.linearLift hD hc α := by
  simpa using ha.linearLift_add_mul_twelve hD hc α 1

/-- The `α`-th linear lift depends only on the residue of `α` modulo `12`. -/
@[simp]
theorem linearLift_emod_twelve (α : ℤ) :
    ha.linearLift hD hc (α % 12) = ha.linearLift hD hc α := by
  rw [← ha.linearLift_add_mul_twelve hD hc (α % 12) (α / 12), Int.emod_add_mul_ediv]

/-- **The order bound for a lift of level `n`.** If the `α`-th linear lift of an input of rank at
most twelve factors through `SL(2, ℤ/n)`, where `n ≠ 0` is the exact order of `ρ_α(t)`, then
`n` divides `2⁶ · 3³ · 5² · 7 · 11 · 13 · 17 · 19 · 23`. -/
theorem orderOf_liftT_dvd (hr : r ≤ 12) {α : ℤ} {n : ℕ} (hn : n ≠ 0)
    (horder : orderOf (a.liftT c α) = n) (ρ : SL(2, ZMod n) →* GL (Fin r) ℂ)
    (hρ : ρ.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))) =
      ha.linearLift hD hc α) :
    n ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23 := by
  refine level_dvd n (Nat.cast_ne_zero.2 hn) (by simpa using hr) ρ ?_
  have hT : (⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ZMod n)) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) _root_.ModularGroup.T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.ModularGroup.T]
  rw [hT, ← MonoidHom.comp_apply, hρ, ← orderOf_units, linearLift_T, horder]

/-- **The raw order bound.** Under the hypotheses of `orderOf_liftT_dvd`, the order of
`T = diagonal θ` divides `2⁶ · 3³ · 5² · 7 · 11 · 13 · 17 · 19 · 23`. -/
theorem orderOf_diagonal_dvd (hr : r ≤ 12) {α : ℤ} {n : ℕ} (hn : n ≠ 0)
    (horder : orderOf (a.liftT c α) = n) (ρ : SL(2, ZMod n) →* GL (Fin r) ℂ)
    (hρ : ρ.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))) =
      ha.linearLift hD hc α) :
    orderOf (Matrix.diagonal a.twists) ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23 :=
  (orderOf_diagonal_dvd_orderOf_liftT ha.twists_zero c α).trans <|
    horder ▸ ha.orderOf_liftT_dvd hD hc hr hn horder ρ hρ

end CoreConditions

end TauCeti.ModularData.NumericalInput
