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

* `TauCeti.SU2.eulerMiddle`: the middle Euler factor
  `!![cos (β / 2), sin (β / 2); -sin (β / 2), cos (β / 2)]`.
* `TauCeti.SU2.euler`: the Euler parametrization
  `torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)`.
* `TauCeti.SU2.eulerBox`: the parameter box `Ico 0 (2 * π) ×ˢ Ioo 0 π ×ˢ Ico (-(2 * π)) (2 * π)`.
* `TauCeti.SU2.rotationY`: counterclockwise `3 × 3` rotation matrix about the second coordinate
  axis.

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
theorem coe_eulerMiddle_pi :
    (eulerMiddle Real.pi : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  rw [coe_eulerMiddle]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At `β = 2π`, `eulerMiddle (2π) = -1` (not the identity). -/
theorem coe_eulerMiddle_two_pi :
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
  let a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simpa [a, b, Complex.sq_norm] using normSq_apply_zero_zero_add_zero_one g
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖, norm_nonneg a]
  let β : ℝ := 2 * Real.arccos ‖a‖
  have hβ_half : β / 2 = Real.arccos ‖a‖ := by ring
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [hβ_half, Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    rw [hβ_half, Real.sin_arccos, show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg b)]
  have hβ_mem : β ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _),
      by linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg a)]⟩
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
    apply mul_right_cancel (b := u)
    rw [← hpA, ← Circle.exp_add, show (α - 2 * δ) / 2 + (α + 2 * δ) / 2 = α by ring,
      hαphase, hpA, mul_comm]
  have harg (x : ℝ) (z : ℂ) (hx : Circle.exp x = Circle.exp z.arg) :
      Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (z.arg * Complex.I) := by
    rw [mul_comm Complex.I]
    exact congrArg (fun w : Circle ↦ (w : ℂ)) hx
  refine ⟨α, β, 2 * δ, by simpa only [zero_add] using hα, hβ_mem,
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩, eq_of_zero_zero_eq_of_zero_one_eq ?_ ?_⟩
  · rw [coe_euler, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, hcos,
      show (((α : ℂ) + ↑(2 * δ)) / 2) = (((α + 2 * δ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      harg _ a hpA]
    exact Complex.norm_mul_exp_arg_mul_I a
  · rw [coe_euler, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsin,
      show (((α : ℂ) - ↑(2 * δ)) / 2) = (((α - 2 * δ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      harg _ b hpB]
    exact Complex.norm_mul_exp_arg_mul_I b

private theorem injOn_euler :
    Set.InjOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerBox := by
  rintro ⟨α, β, γ⟩ hmem ⟨α', β', γ'⟩ hmem' h
  obtain ⟨hα, hβ, hγ⟩ := mem_eulerBox.mp hmem
  obtain ⟨hα', hβ', hγ'⟩ := mem_eulerBox.mp hmem'
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, hpi], by linarith [hβ.2]⟩
  have hcos'_pos : 0 < Real.cos (β' / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ'.1, hpi], by linarith [hβ'.2]⟩
  have hsin_pos : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, hpi])
  have h00 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  have h01 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp only [coe_euler, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01
  have hnorm00 := congrArg norm h00
  have hnorm_exp (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
  have hcast (a c : ℝ) : ((a : ℂ) + c) / 2 = (((a + c) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hcos_pos.le,
    Real.norm_of_nonneg hcos'_pos.le, hcast α γ, hcast α' γ', hnorm_exp, hnorm_exp, mul_one,
    mul_one] at hnorm00
  have hβ_eq : β = β' := by
    linarith [Real.strictAntiOn_cos.injOn ⟨by linarith [hβ.1], by linarith [hβ.2, hpi]⟩
      ⟨by linarith [hβ'.1], by linarith [hβ'.2, hpi]⟩ hnorm00]
  subst β'
  have hcircle (t : ℝ) : (Circle.exp t : ℂ) = Complex.exp (Complex.I * ((t : ℝ) : ℂ)) := by
    rw [Circle.coe_exp, mul_comm Complex.I]
  have hpA : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) := Circle.coe_injective <| by
    rw [hcircle, hcircle]; push_cast
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hcos_pos.ne') h00
  have hpB : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) := Circle.coe_injective <| by
    rw [hcircle, hcircle]; push_cast
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hsin_pos.ne') h01
  have hα_eq : α = α' := Circle.exp_injOn_Ico (by simp) hα hα' (by
    rw [← show (α + γ) / 2 + (α - γ) / 2 = α by ring, Circle.exp_add, hpA, hpB,
      ← Circle.exp_add, show (α' + γ') / 2 + (α' - γ') / 2 = α' by ring])
  subst α'
  have hγ_half : γ / 2 ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have hγ'_half : γ' / 2 ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [hγ'.1], by linarith [hγ'.2]⟩
  have hδ := Circle.exp_injOn_Ico (by rw [sub_neg_eq_add, two_mul]) hγ_half hγ'_half
    (by simp only [add_div, Circle.exp_add, mul_right_inj] at hpA; exact hpA)
  have hγ_eq : γ = γ' := by linarith
  subst hγ_eq; rfl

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
    simp [rotationZ_def, rotationY_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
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
