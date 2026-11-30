/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.RotationTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Euler coordinates on `SU(2)` and `SO(3)`

Every element of `SU(2)` admits an Euler decomposition

`euler α β γ = torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)`,

where `torusExp θ = diag (e^{iθ}, e^{-iθ})` is the maximal-torus parametrisation from
`TauCeti/RepresentationTheory/SU2/Basic.lean` and
`eulerMiddle β = !![cos (β / 2), sin (β / 2); -sin (β / 2), cos (β / 2)]` is Edmonds's
`exp (i β J_y)` at spin one half. This matches Edmonds's
`D^j_{m'm}(α, β, γ) = e^{i m' α} d^j_{m'm}(β) e^{i m γ}` convention directly.

For `0 ≤ α < 2π`, `0 ≤ β ≤ π`, and `-2π ≤ γ < 2π`, the map `(α, β, γ) ↦ euler α β γ` covers
`SU(2)` (`TauCeti.SU2.exists_euler_eq`); the `4π` range for `γ` is required because
`euler α β (γ + 2π) = -euler α β γ`. On the open-middle box `eulerBox` (`0 < β < π`), the
Euler parametrization bijects onto the generic locus where both first-row entries are nonzero
(`TauCeti.SU2.bijOn_euler`).

Through the double cover `TauCeti.SU2.toSO3 : SU(2) →* SO(3)`, `torusExp (α / 2)` maps to the
rotation `rotationZ (-α)` about the third axis and `eulerMiddle β` maps to `rotationY (-β)`
about the second axis, giving `toSO3 (euler α β γ) = R_z(-α) R_y(-β) R_z(-γ)`
(`TauCeti.SU2.coe_toSO3_euler`). Since `toSO3` is surjective and `R_z(-γ)` is `2π`-periodic,
every rotation in `SO(3)` has the form `rotationZ (-α) * rotationY (-β) * rotationZ (-γ)` with
`0 ≤ α < 2π`, `0 ≤ β ≤ π`, and `0 ≤ γ < 2π`
(`TauCeti.SU2.exists_eq_rotationZ_mul_rotationY_mul_rotationZ`).

## Main definitions

* `TauCeti.SU2.ofPair`: construct an element of `SU(2)` from its first row `(a, b)` with
  `|a|² + |b|² = 1`.
* `TauCeti.SU2.eulerMiddle`: the middle Euler factor
  `!![cos (β / 2), sin (β / 2); -sin (β / 2), cos (β / 2)]`.
* `TauCeti.SU2.euler`: the Euler parametrization
  `torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)`.
* `TauCeti.SU2.eulerBox`: the parameter box `Ico 0 (2 * π) ×ˢ Ioo 0 π ×ˢ Ico (-(2 * π)) (2 * π)`.
* `TauCeti.SU2.rotationZ`, `TauCeti.SU2.rotationY`: counterclockwise `3 × 3` rotation matrices
  about the third and second coordinate axes.

## Main results

* `TauCeti.SU2.coe_euler`: explicit `2 × 2` complex matrix of `euler α β γ`.
* `TauCeti.SU2.exists_euler_eq`: surjectivity of the Euler parametrization on `SU(2)`.
* `TauCeti.SU2.bijOn_euler`: bijection between `eulerBox` and `{g : SU2 | g 0 0 * g 0 1 ≠ 0}`.
* `TauCeti.SU2.coe_toSO3_euler`: image of `euler α β γ` under `SU(2) → SO(3)`.
* `TauCeti.SU2.exists_eq_rotationZ_mul_rotationY_mul_rotationZ`: Euler-angle coverage of `SO(3)`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  §1.3 and §§4.1–4.2.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §§6.1.1, 6.1.3.
-/

public section

open Complex Matrix Real Set
open scoped ComplexConjugate

namespace TauCeti.SU2

/-! ### Constructing elements of `SU(2)` from the first row -/

/-- Construct an element `!![a, b; -conj b, conj a]` of `SU(2)` from complex numbers `a, b` with
`normSq a + normSq b = 1`. -/
noncomputable def ofPair (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : SU2 :=
  ⟨!![a, b; -conj b, conj a], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hc : a * conj a + b * conj b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hc] <;>
        simp_all [mul_comm, add_comm]
    · simp only [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add]
      exact hc⟩

/-- The underlying matrix of `ofPair a b h` is `!![a, b; -conj b, conj a]`. -/
@[simp]
theorem coe_ofPair (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    (ofPair a b h : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; -conj b, conj a] :=
  (rfl)

/-- `ofPair` depends continuously on its complex entries. -/
@[fun_prop]
theorem continuous_ofPair {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    {h : ∀ x, Complex.normSq (a x) + Complex.normSq (b x) = 1}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ ofPair (a x) (b x) (h x) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_def, coe_ofPair]
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-- The identity of `SU(2)` comes from the pair `(1, 0)`. -/
@[simp]
theorem ofPair_one_zero (h : Complex.normSq 1 + Complex.normSq 0 = 1) :
    ofPair 1 0 h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The first row of an element of `SU(2)` has unit squared norm: `|g₀₀|² + |g₀₁|² = 1`. -/
theorem normSq_apply_zero_zero_add_zero_one (g : SU2) :
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have hunit := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup g.property)
  have h00 := congrFun (congrFun hunit 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
    Matrix.one_apply_eq] at h00
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add] at h00
  exact Complex.ofReal_injective h00

/-- The first column of an element of `SU(2)` has unit squared norm: `|g₀₀|² + |g₁₀|² = 1`. -/
theorem normSq_apply_zero_zero_add_one_zero (g : SU2) :
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  have hunit := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup g.property)
  have h00 := congrFun (congrFun hunit 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
    Matrix.one_apply_eq] at h00
  rw [mul_comm (conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)), Complex.mul_conj,
    mul_comm (conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)), Complex.mul_conj,
    ← Complex.ofReal_add] at h00
  exact Complex.ofReal_injective h00

/-- Every element of `SU(2)` has the form `ofPair g₀₀ g₀₁`: its second row is determined by its
first row because its conjugate transpose equals its adjugate. -/
theorem coe_eq_ofPair (g : SU2) :
    g = ofPair ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      (normSq_apply_zero_zero_add_zero_one g) := by
  have hstar := Matrix.specialUnitaryGroup.star_eq_adjugate g
  rw [Matrix.adjugate_fin_two] at hstar
  have h10 : -conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
    have h := congrFun (congrFun hstar 1) 0
    simp only [Matrix.star_apply, RCLike.star_def, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero] at h
    exact neg_eq_iff_eq_neg.mpr h
  have h11 : conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    have h := congrFun (congrFun hstar 0) 0
    simp only [Matrix.star_apply, RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero] at h
    exact h
  refine Subtype.ext ?_
  rw [coe_ofPair]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- An element of `SU(2)` is determined by the two entries of its first row. -/
theorem eq_of_zero_zero_eq_of_zero_one_eq {g h : SU2}
    (h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :
    g = h := by
  rw [coe_eq_ofPair g, coe_eq_ofPair h]
  simp_rw [h00, h01]

private theorem apply_zero_one_eq_neg_conj_one_zero (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hstar := Matrix.specialUnitaryGroup.star_eq_adjugate g
  rw [Matrix.adjugate_fin_two] at hstar
  have h := congrFun (congrFun hstar 0) 1
  simp only [Matrix.star_apply, RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- An element of `SU(2)` is determined by the two entries of its first column. -/
theorem eq_of_zero_zero_eq_of_one_zero_eq {g h : SU2}
    (h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0) :
    g = h :=
  eq_of_zero_zero_eq_of_zero_one_eq h00 <| by
    rw [apply_zero_one_eq_neg_conj_one_zero g, apply_zero_one_eq_neg_conj_one_zero h, h10]

/-! ### The middle Euler factor `eulerMiddle` -/

/-- Edmonds's middle Euler factor `exp (i β J_y)` at spin one half:
`!![cos (β / 2), sin (β / 2); -sin (β / 2), cos (β / 2)]`. -/
noncomputable def eulerMiddle (β : ℝ) : SU2 :=
  ofPair (Real.cos (β / 2)) (Real.sin (β / 2)) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    nlinarith [Real.cos_sq_add_sin_sq (β / 2)])

/-- The underlying `2 × 2` matrix of `eulerMiddle β`. -/
@[simp]
theorem coe_eulerMiddle (β : ℝ) :
    (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (β / 2) : ℂ), (Real.sin (β / 2) : ℂ);
        -(Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)] := by
  rw [eulerMiddle, coe_ofPair]
  simp only [Complex.conj_ofReal]

/-- `eulerMiddle 0` is the identity of `SU(2)`. -/
@[simp]
theorem eulerMiddle_zero : eulerMiddle 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The middle Euler parameters add under multiplication. -/
theorem eulerMiddle_add (β β' : ℝ) :
    eulerMiddle (β + β') = eulerMiddle β * eulerMiddle β' := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, coe_eulerMiddle, coe_eulerMiddle, coe_eulerMiddle, add_div,
    Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Negating the middle Euler angle inverts the group element. -/
@[simp]
theorem eulerMiddle_neg (β : ℝ) : eulerMiddle (-β) = (eulerMiddle β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← eulerMiddle_add, neg_add_cancel, eulerMiddle_zero])

/-- At `β = π`, `eulerMiddle π` is Edmonds's `!![0, 1; -1, 0]`. -/
theorem eulerMiddle_pi :
    (eulerMiddle Real.pi : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  rw [coe_eulerMiddle]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At `β = 2π`, `eulerMiddle (2π) = -1` (not the identity). -/
theorem eulerMiddle_two_pi :
    (eulerMiddle (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [coe_eulerMiddle]
  have h2 : (2 * Real.pi) / 2 = Real.pi := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h2]

/-- The middle Euler factor depends continuously on its angle. -/
@[fun_prop]
theorem continuous_eulerMiddle : Continuous eulerMiddle := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_def, coe_eulerMiddle]
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-! ### The Euler parametrization on `SU(2)` -/

/-- The Euler element of Edmonds's angles `(α, β, γ)`: the spin-one-half value
`torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)` of
`exp (i α J_z) exp (i β J_y) exp (i γ J_z)`. -/
noncomputable def euler (α β γ : ℝ) : SU2 :=
  torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)

/-- Unfolding lemma for `TauCeti.SU2.euler`. -/
theorem euler_def (α β γ : ℝ) :
    euler α β γ = torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2) :=
  (rfl)

/-- The Euler parametrization depends continuously on `(α, β, γ)`. -/
@[fun_prop]
theorem continuous_euler : Continuous fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2 := by
  simp only [euler_def]
  exact ((continuous_torusExp.comp (continuous_fst.div_const 2)).mul
    (continuous_eulerMiddle.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_torusExp.comp ((continuous_snd.comp continuous_snd).div_const 2))

/-- The explicit `2 × 2` complex matrix of `euler α β γ`. -/
theorem coe_euler (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (β / 2) : ℂ) * Complex.exp (Complex.I * ((α + γ) / 2)),
          (Real.sin (β / 2) : ℂ) * Complex.exp (Complex.I * ((α - γ) / 2));
        -((Real.sin (β / 2) : ℂ) * Complex.exp (-(Complex.I * ((α - γ) / 2)))),
          (Real.cos (β / 2) : ℂ) * Complex.exp (-(Complex.I * ((α + γ) / 2)))] := by
  rw [euler_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_torusExp, coe_eulerMiddle, coe_torusExp]
  have hexp (a b c : ℂ) : Complex.exp a * b * Complex.exp c = b * Complex.exp (a + c) := by
    rw [mul_right_comm, ← Complex.exp_add, mul_comm]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  all_goals
    simp only [Fin.isValue, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_cos, Complex.ofReal_sin]
  · rw [hexp]; congr 2; push_cast; ring
  · rw [hexp]; congr 2; push_cast; ring
  · rw [mul_neg, neg_mul, hexp, neg_inj]; congr 2; push_cast; ring
  · rw [hexp]; congr 2; push_cast; ring

/-- The Euler element at `(0, 0, 0)` is the identity. -/
theorem euler_zero : euler 0 0 0 = 1 := by
  simp [euler_def]

/-- Fixing `β = γ = 0` recovers the maximal-torus element `torusExp (α / 2)`. -/
@[simp]
theorem euler_zero_zero (α : ℝ) : euler α 0 0 = torusExp (α / 2) := by
  simp [euler_def]

/-- Fixing `α = γ = 0` recovers the middle Euler factor `eulerMiddle β`. -/
@[simp]
theorem euler_zero_left_zero (β : ℝ) : euler 0 β 0 = eulerMiddle β := by
  simp [euler_def]

/-- Fixing `α = β = 0` recovers the maximal-torus element `torusExp (γ / 2)`. -/
@[simp]
theorem euler_zero_zero_left (γ : ℝ) : euler 0 0 γ = torusExp (γ / 2) := by
  simp [euler_def]

/-- Inverting an Euler element negates and reverses the Euler angles. -/
theorem euler_inv (α β γ : ℝ) : (euler α β γ)⁻¹ = euler (-γ) (-β) (-α) := by
  simp [euler_def, _root_.mul_inv_rev, neg_div, mul_assoc]

/-- Shifting `γ` by `2π` negates `euler α β γ`, showing why a `4π` interval for `γ` is needed to
parametrize `SU(2)`. -/
theorem coe_euler_add_two_pi_right (α β γ : ℝ) :
    (euler α β (γ + 2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hpi : euler α β (γ + 2 * Real.pi) = euler α β γ * torusExp Real.pi := by
    have h2 : 2 * Real.pi / 2 = Real.pi := by ring
    rw [euler_def, euler_def, add_div, h2, torusExp_add]
    simp only [mul_assoc]
  rw [hpi, Submonoid.coe_mul, coe_torusExp]
  have hmat : Matrix.diagonal ![Complex.exp ((Real.pi : ℂ) * Complex.I),
      Complex.exp (-((Real.pi : ℂ) * Complex.I))] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg]
  rw [hmat, mul_neg, mul_one]

/-- The parameter box `0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π` for Euler coordinates on
`SU(2)`. -/
noncomputable def eulerBox : Set (ℝ × ℝ × ℝ) :=
  Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi ×ˢ Set.Ico (-(2 * Real.pi)) (2 * Real.pi)

/-- Unfolding lemma for `TauCeti.SU2.eulerBox`. -/
theorem eulerBox_def :
    eulerBox =
      Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi ×ˢ Set.Ico (-(2 * Real.pi)) (2 * Real.pi) :=
  (rfl)

/-- Membership criterion for `eulerBox`. -/
@[simp]
theorem mem_eulerBox {α β γ : ℝ} :
    (α, β, γ) ∈ eulerBox ↔
      α ∈ Set.Ico 0 (2 * Real.pi) ∧ β ∈ Set.Ioo 0 Real.pi ∧
        γ ∈ Set.Ico (-(2 * Real.pi)) (2 * Real.pi) :=
  Iff.rfl

/-- **Euler angles cover `SU(2)`.** Every element of `SU(2)` is `euler α β γ` with
`0 ≤ α < 2π`, `0 ≤ β ≤ π`, and `-2π ≤ γ < 2π`. -/
theorem exists_euler_eq (g : SU2) :
    ∃ α β γ, α ∈ Set.Ico 0 (2 * Real.pi) ∧ β ∈ Set.Icc 0 Real.pi ∧
      γ ∈ Set.Ico (-(2 * Real.pi)) (2 * Real.pi) ∧ euler α β γ = g := by
  -- Step 1: recover `β ∈ [0, π]` from `|g 0 0| = cos (β / 2)` and `|g 0 1| = sin (β / 2)`.
  let a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simpa [a, b, Complex.sq_norm] using normSq_apply_zero_zero_add_zero_one g
  have ha_le : ‖a‖ ≤ 1 := by
    nlinarith [sq_nonneg ‖b‖, norm_nonneg a]
  let β : ℝ := 2 * Real.arccos ‖a‖
  have hβ_half : β / 2 = Real.arccos ‖a‖ := by ring
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [hβ_half, Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    rw [hβ_half, Real.sin_arccos]
    have hsq : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg b)]
  have hβ_mem : β ∈ Set.Icc 0 Real.pi := by
    have harc_nonneg : 0 ≤ Real.arccos ‖a‖ := Real.arccos_nonneg _
    have harc_le : Real.arccos ‖a‖ ≤ Real.pi / 2 := by
      simp
    exact ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  -- Step 2: choose `α ∈ [0, 2π)` and `δ = γ / 2 ∈ [-π, π)` matching the phases of `g 0 0`, `g 0 1`.
  let u := Circle.exp (Complex.arg a)
  let v := Circle.exp (Complex.arg b)
  have hexp (l : ℝ) (z : Circle) : ∃ x ∈ Set.Ico l (l + 2 * Real.pi), Circle.exp x = z := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨y, hy, heq⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ l
    exact ⟨y, hy, heq.symm⟩
  obtain ⟨α, hα, hαphase⟩ := hexp 0 (u * v)
  obtain ⟨δ, hδ, hδphase⟩ := hexp (-Real.pi) (u / Circle.exp (α / 2))
  have hpA : Circle.exp ((α + 2 * δ) / 2) = u := by
    rw [add_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Circle.exp_add,
      hδphase, mul_div_cancel]
  have hpB : Circle.exp ((α - 2 * δ) / 2) = v := by
    have hadd : (α - 2 * δ) / 2 + (α + 2 * δ) / 2 = α := by ring
    apply mul_right_cancel (b := u)
    rw [← hpA, ← Circle.exp_add, hadd, hαphase, hpA, mul_comm]
  -- Step 3: verify the first row of `euler α β (2 * δ)` agrees with `(a, b)`.
  refine ⟨α, β, 2 * δ, by simpa only [zero_add] using hα, hβ_mem,
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩, ?_⟩
  refine eq_of_zero_zero_eq_of_zero_one_eq ?_ ?_
  · rw [coe_euler]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
    have harg : Complex.exp (Complex.I * ((α + ↑(2 * δ)) / 2)) = (u : ℂ) := by
      rw [← hpA, Circle.coe_exp]
      push_cast
      rw [mul_comm Complex.I]
    rw [hcos, harg, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  · rw [coe_euler]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have harg : Complex.exp (Complex.I * ((α - ↑(2 * δ)) / 2)) = (v : ℂ) := by
      rw [← hpB, Circle.coe_exp]
      push_cast
      rw [mul_comm Complex.I]
    rw [hsin, harg, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

private theorem injOn_euler :
    Set.InjOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerBox := by
  rintro ⟨α, β, γ⟩ hmem ⟨α', β', γ'⟩ hmem' h
  obtain ⟨hα, hβ, hγ⟩ := mem_eulerBox.mp hmem
  obtain ⟨hα', hβ', hγ'⟩ := mem_eulerBox.mp hmem'
  -- Step 1: deduce `β = β'` from `‖euler₀₀‖ = cos (β / 2)` on `(0, π / 2)`.
  have hpi := Real.pi_pos
  have hβ_half : β / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hβ'_half : β' / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩
  have hcos_pos : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ_half.1, hpi], hβ_half.2⟩
  have hcos'_pos : 0 < Real.cos (β' / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ'_half.1, hpi], hβ'_half.2⟩
  have hsin_pos : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hβ_half.1 (by linarith [hβ_half.2, hpi])
  have h00 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  have h01 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp only [coe_euler, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01
  have hnorm00 := congrArg norm h00
  have hnorm_exp (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I t
  have hcast (a c : ℝ) : ((a : ℂ) + c) / 2 = (((a + c) / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hcos_pos.le,
    Real.norm_of_nonneg hcos'_pos.le, hcast α γ, hcast α' γ', hnorm_exp, hnorm_exp, mul_one,
    mul_one] at hnorm00
  have hβ_eq : β = β' := by
    have hhalf : β / 2 = β' / 2 := Real.strictAntiOn_cos.injOn
      ⟨hβ_half.1.le, by linarith [hβ_half.2, hpi]⟩
      ⟨hβ'_half.1.le, by linarith [hβ'_half.2, hpi]⟩ hnorm00
    linarith
  subst β'
  -- Step 2: cancel the positive radial factors to equate `Circle.exp ((α ± γ) / 2)`, then `α`, `γ`.
  have hcircle (t : ℝ) : (Circle.exp t : ℂ) = Complex.exp (Complex.I * ((t : ℝ) : ℂ)) := by
    rw [Circle.coe_exp, mul_comm Complex.I]
  have hpA : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) := by
    refine Circle.coe_injective ?_
    rw [hcircle, hcircle]
    push_cast
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hcos_pos.ne') h00
  have hpB : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) := by
    refine Circle.coe_injective ?_
    rw [hcircle, hcircle]
    push_cast
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hsin_pos.ne') h01
  have hsum (a c : ℝ) : (a + c) / 2 + (a - c) / 2 = a := by ring
  have hα_eq : α = α' := Circle.exp_injOn_Ico (by simp) hα hα' (by
    rw [← hsum α γ, Circle.exp_add, hpA, hpB, ← Circle.exp_add, hsum])
  subst α'
  have hδ : γ / 2 = γ' / 2 :=
    Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by rw [sub_neg_eq_add, two_mul])
      ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
      ⟨by linarith [hγ'.1], by linarith [hγ'.2]⟩
      (by simpa only [add_div, Circle.exp_add, mul_right_inj] using hpA)
  have hγ_eq : γ = γ' := by linarith
  subst γ'
  rfl

/-- **Euler angles are a bijection on the generic set.** On `eulerBox`, the Euler parametrization
bijects onto the elements of `SU(2)` whose first row has two nonzero entries. -/
theorem bijOn_euler :
    Set.BijOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerBox
      {g : SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0} := by
  have hpi := Real.pi_pos
  refine ⟨?_, injOn_euler, ?_⟩
  · rintro ⟨α, β, γ⟩ hmem
    obtain ⟨-, hβ, -⟩ := mem_eulerBox.mp hmem
    have hcos_ne : Real.cos (β / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, hpi], by linarith [hβ.2]⟩).ne'
    have hsin_ne : Real.sin (β / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, hpi])).ne'
    simp only [Set.mem_ofPred_eq, coe_euler, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, mul_eq_zero,
      Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false, not_or]
    exact ⟨hcos_ne, hsin_ne⟩
  · intro g hg
    obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := exists_euler_eq g
    simp only [Set.mem_ofPred_eq, coe_euler, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, mul_eq_zero,
      Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false, not_or] at hg
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hg.2 (by simp)
    have hβpi : β ≠ Real.pi := by
      rintro rfl
      exact hg.1 (by simp)
    have hβ' : β ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne hβ.1 hβ0.symm, lt_of_le_of_ne hβ.2 hβpi⟩
    exact ⟨(α, β, γ), mem_eulerBox.mpr ⟨hα, hβ', hγ⟩, rfl⟩

/-! ### Rotations and `SO(3)` -/

/-- Counterclockwise rotation of `ℝ³` about the third axis by angle `α`. -/
noncomputable def rotationZ (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1]

/-- Unfolding lemma for `TauCeti.SU2.rotationZ`. -/
theorem rotationZ_def (α : ℝ) :
    rotationZ α = !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1] :=
  (rfl)

/-- Rotating about the third axis by `0` is the identity. -/
@[simp]
theorem rotationZ_zero : rotationZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Rotations about the third axis add under matrix multiplication. -/
theorem rotationZ_add (a b : ℝ) : rotationZ (a + b) = rotationZ a * rotationZ b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Shifting the third-axis rotation angle by `2π` leaves the matrix unchanged. -/
theorem rotationZ_add_two_pi (α : ℝ) : rotationZ (α + 2 * Real.pi) = rotationZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- Shifting the third-axis rotation angle by `-2π` leaves the matrix unchanged. -/
theorem rotationZ_sub_two_pi (α : ℝ) : rotationZ (α - 2 * Real.pi) = rotationZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationZ]

/-- `rotationTorusHom (Circle.exp α)` is the matrix `rotationZ (-α)`. -/
theorem coe_rotationTorusHom_exp (α : ℝ) :
    (rotationTorusHom (Circle.exp α) : Matrix (Fin 3) (Fin 3) ℝ) = rotationZ (-α) := by
  rw [coe_rotationTorusHom, rotationZ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Every third-axis rotation lies in `SO(3)`. -/
theorem rotationZ_mem_specialOrthogonalGroup (α : ℝ) :
    rotationZ α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simpa only [coe_rotationTorusHom_exp, neg_neg] using
    (rotationTorusHom (Circle.exp (-α))).property

/-- Counterclockwise rotation of `ℝ³` about the second axis by angle `β`. -/
noncomputable def rotationY (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos β, 0, Real.sin β; 0, 1, 0; -Real.sin β, 0, Real.cos β]

/-- Unfolding lemma for `TauCeti.SU2.rotationY`. -/
theorem rotationY_def (β : ℝ) :
    rotationY β = !![Real.cos β, 0, Real.sin β; 0, 1, 0; -Real.sin β, 0, Real.cos β] :=
  (rfl)

/-- Rotating about the second axis by `0` is the identity. -/
@[simp]
theorem rotationY_zero : rotationY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

/-- Rotations about the second axis add under matrix multiplication. -/
theorem rotationY_add (a b : ℝ) : rotationY (a + b) = rotationY a * rotationY b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The double cover `SU(2) → SO(3)` sends `torusExp θ` to `rotationZ (-2θ)`. -/
theorem coe_toSO3_torusExp (θ : ℝ) :
    (toSO3 (torusExp θ) : Matrix (Fin 3) (Fin 3) ℝ) = rotationZ (-(2 * θ)) := by
  rw [torusExp_def, toSO3_torusHom, sq, ← Circle.exp_add, ← two_mul, coe_rotationTorusHom_exp]

/-- The double cover `SU(2) → SO(3)` sends `eulerMiddle β` to `rotationY (-β)`. -/
theorem coe_toSO3_eulerMiddle (β : ℝ) :
    (toSO3 (eulerMiddle β) : Matrix (Fin 3) (Fin 3) ℝ) = rotationY (-β) := by
  refine Matrix.ext_iff_mulVec.mpr fun x ↦ ?_
  rw [coe_toSO3, pauliRotation_mulVec, Submonoid.coe_inclusion, coe_eulerMiddle, pauliCoord_apply]
  have hsq : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have h2 : 2 * (β / 2) = β := by ring
  have hcos : Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 = Real.cos β := by
    have h := (Real.cos_two_mul (β / 2)).symm
    rw [h2] at h
    linarith [h, hsq]
  have hsin : 2 * Real.sin (β / 2) * Real.cos (β / 2) = Real.sin β := by
    simpa [h2] using (Real.sin_two_mul (β / 2)).symm
  ext i
  fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply, rotationY, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination x 0 * hcos - x 2 * hsin
  · simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply, rotationY, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination x 1 * hsq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply, rotationY, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination x 2 * hcos + x 0 * hsin

/-- Every second-axis rotation lies in `SO(3)`. -/
theorem rotationY_mem_specialOrthogonalGroup (β : ℝ) :
    rotationY β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simpa only [coe_toSO3_eulerMiddle, neg_neg] using (toSO3 (eulerMiddle (-β))).property

/-- **Euler angles on `SO(3)`.** The double cover sends `euler α β γ` to
`rotationZ (-α) * rotationY (-β) * rotationZ (-γ)`. -/
theorem coe_toSO3_euler (α β γ : ℝ) :
    (toSO3 (euler α β γ) : Matrix (Fin 3) (Fin 3) ℝ) =
      rotationZ (-α) * rotationY (-β) * rotationZ (-γ) := by
  rw [euler_def, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    coe_toSO3_torusExp, coe_toSO3_eulerMiddle, coe_toSO3_torusExp]
  simp [mul_div_cancel₀]

/-- The image of the north pole `e₃` under `toSO3 (euler α β γ)`. -/
theorem coe_toSO3_euler_mulVec_single_two (α β γ : ℝ) :
    (toSO3 (euler α β γ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 =
      ![-Real.sin β * Real.cos α, Real.sin β * Real.sin α, Real.cos β] := by
  rw [coe_toSO3_euler]
  ext i
  fin_cases i <;>
    simp [rotationZ, rotationY, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- **Euler angles cover `SO(3)`.** Every rotation in `SO(3)` has the form
`rotationZ (-α) * rotationY (-β) * rotationZ (-γ)` with `0 ≤ α < 2π`, `0 ≤ β ≤ π`, and
`0 ≤ γ < 2π`. -/
theorem exists_eq_rotationZ_mul_rotationY_mul_rotationZ
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α β γ, α ∈ Set.Ico 0 (2 * Real.pi) ∧ β ∈ Set.Icc 0 Real.pi ∧
      γ ∈ Set.Ico 0 (2 * Real.pi) ∧
      (R : Matrix (Fin 3) (Fin 3) ℝ) = rotationZ (-α) * rotationY (-β) * rotationZ (-γ) := by
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := exists_euler_eq g
  by_cases hγ0 : 0 ≤ γ
  · exact ⟨α, β, γ, hα, hβ, ⟨hγ0, hγ.2⟩, coe_toSO3_euler α β γ⟩
  · refine ⟨α, β, γ + 2 * Real.pi, hα, hβ, ⟨by linarith [hγ.1], by linarith⟩, ?_⟩
    rw [coe_toSO3_euler, neg_add, ← sub_eq_add_neg, rotationZ_sub_two_pi (-γ)]

end TauCeti.SU2
