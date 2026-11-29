/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Euler coordinates on `SU(2)`

The **Euler element** of the angles `(α, β, γ)` is

`euler α β γ = g_α b_β g_γ`, `g_α = diag(e^{iα/2}, e^{-iα/2})`,
`b_β = [[cos(β/2), sin(β/2)], [-sin(β/2), cos(β/2)]]`,

the spin-one-half value of Edmonds's operator `exp(iαJ_z) exp(iβJ_y) exp(iγJ_z)` (Edmonds
(4.1.9) and (4.1.13)). The torus factors are `TauCeti.SU2.torusExp (α/2)`.

## Main definitions

* `TauCeti.SU2.ofPair a b h`: the element `[[a, b], [-conj b, conj a]]` for `|a|² + |b|² = 1`.
* `TauCeti.SU2.eulerMiddle β`: the middle factor `b_β`.
* `TauCeti.SU2.euler α β γ`: the Euler element.
* `TauCeti.SU2.eulerBox`: the box `0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π`.

## Main results

* `TauCeti.SU2.coe_euler`: the four entries of `euler α β γ`.
* `TauCeti.SU2.exists_euler_eq`: every element of `SU(2)` is `euler α β γ` with `0 ≤ α < 2π`,
  `0 ≤ β ≤ π`, `-2π ≤ γ < 2π`.
* `TauCeti.SU2.bijOn_euler`: on `eulerBox` the Euler map is a bijection onto the elements whose
  top row has two nonzero entries.

One angle ranges over an interval of length `4π`, since `euler α β (γ + 2π) = -euler α β γ`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton, 1957, §1.3 and §4.1.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  §6.1.1.

The definitions and the proofs of `exists_euler_eq` and `bijOn_euler` are ported from lean-SFVK,
`SFVK/SU2/Basic/Coordinates.lean`, `SFVK/SU2/Coordinates.lean` and
`SFVKMathlib/Analysis/Complex/EulerPhases.lean`.
-/

public section

open Complex Matrix Set
open scoped ComplexConjugate Real

namespace TauCeti.SU2

/-! ### The Euler factors -/

/-- The element `[[a, b], [-conj b, conj a]]` of `SU(2)` defined by a pair with
`|a|² + |b|² = 1`. -/
@[expose]
def ofPair (a b : ℂ) (h : normSq a + normSq b = 1) : SU2 :=
  ⟨!![a, b; -conj b, conj a], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hc : a * conj a + b * conj b = 1 := by
      rw [mul_conj, mul_conj, ← ofReal_add, h, ofReal_one]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hc] <;>
        simp_all [mul_comm, add_comm]
    · simp [Matrix.det_fin_two_of]
      linear_combination hc⟩

/-- The entries of `ofPair a b h`. -/
@[simp]
theorem coe_ofPair (a b : ℂ) (h : normSq a + normSq b = 1) :
    (ofPair a b h : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; -conj b, conj a] :=
  (rfl)

/-- Edmonds's middle Euler factor `exp(iβJ_y)` at spin one half (Edmonds (4.1.13)):
`[[cos(β/2), sin(β/2)], [-sin(β/2), cos(β/2)]]`. -/
@[expose]
noncomputable def eulerMiddle (β : ℝ) : SU2 :=
  ofPair (Real.cos (β / 2)) (Real.sin (β / 2)) (by
    rw [normSq_ofReal, normSq_ofReal]
    nlinarith [Real.cos_sq_add_sin_sq (β / 2)])

/-- The entries of the middle Euler factor. -/
@[simp]
theorem coe_eulerMiddle (β : ℝ) :
    (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (β / 2) : ℂ), (Real.sin (β / 2) : ℂ);
        -(Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)] := by
  simp only [eulerMiddle, coe_ofPair, Complex.conj_ofReal]

/-- **The Euler element** of Edmonds's angles `(α, β, γ)`, the spin-one-half value of
`exp(iαJ_z) exp(iβJ_y) exp(iγJ_z)`. -/
noncomputable def euler (α β γ : ℝ) : SU2 :=
  torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)

/-- The Euler element as the product of its three factors. -/
theorem euler_def (α β γ : ℝ) :
    euler α β γ = torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2) :=
  (rfl)

/-- The parameter box `0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π`. -/
noncomputable def eulerBox : Set (ℝ × ℝ × ℝ) :=
  Ico 0 (2 * π) ×ˢ Ioo 0 π ×ˢ Ico (-(2 * π)) (2 * π)

/-- Membership in the Euler box, coordinate by coordinate. -/
theorem mem_eulerBox {p : ℝ × ℝ × ℝ} :
    p ∈ eulerBox ↔ p.1 ∈ Ico 0 (2 * π) ∧ p.2.1 ∈ Ioo 0 π ∧
      p.2.2 ∈ Ico (-(2 * π)) (2 * π) :=
  Iff.rfl

/-- **The Euler matrix.** The entries of `euler α β γ`. -/
theorem coe_euler (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Real.cos (β / 2) * exp (I * ((α + γ) / 2)), Real.sin (β / 2) * exp (I * ((α - γ) / 2));
        -(Real.sin (β / 2) * exp (-(I * ((α - γ) / 2)))),
          Real.cos (β / 2) * exp (-(I * ((α + γ) / 2)))] := by
  rw [euler_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_torusExp, coe_torusExp,
    coe_eulerMiddle]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] <;>
    rw [mul_right_comm, ← Complex.exp_add] <;> push_cast <;> ring_nf

/-! ### Covering and bijectivity -/

/-- The lower row of an element of `SU(2)` is determined by its top row. -/
private theorem coe_eq_of_topRow (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1;
        -conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1), conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)] := by
  have h := Matrix.specialUnitaryGroup.star_eq_adjugate g
  rw [Matrix.adjugate_fin_two] at h
  have ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    simpa using (congrFun (congrFun h 0) 0).symm
  have hb : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
    neg_eq_iff_eq_neg.mp (by simpa using (congrFun (congrFun h 1) 0).symm)
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

/-- An element of `SU(2)` is determined by its top row. -/
private theorem eq_of_topRow_eq {g h : SU2}
    (ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (hb : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1) : g = h := by
  apply Subtype.ext
  rw [coe_eq_of_topRow g, coe_eq_of_topRow h]
  simp only [ha, hb]

/-- The two top entries of an element of `SU(2)` have squared norms summing to one. -/
private theorem norm_topRow_sq_add (g : SU2) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  conv_lhs at hd => rw [coe_eq_of_topRow g]
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj,
    normSq_eq_norm_sq, normSq_eq_norm_sq] at hd
  exact_mod_cast hd

/-- The top-left entry of `euler α β γ` through `Circle.exp`. -/
private theorem euler_topLeft (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (Real.cos (β / 2) : ℂ) * (Circle.exp ((α + γ) / 2) : ℂ) := by
  rw [coe_euler, Circle.coe_exp]
  simp [mul_comm I]

/-- The top-right entry of `euler α β γ` through `Circle.exp`. -/
private theorem euler_topRight (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (Real.sin (β / 2) : ℂ) * (Circle.exp ((α - γ) / 2) : ℂ) := by
  rw [coe_euler, Circle.coe_exp]
  simp [mul_comm I]

/-- Every pair of phases is attained by a half-sum and a half-difference of angles
`α ∈ [0, 2π)`, `γ ∈ [-2π, 2π)`. -/
private theorem exists_circleExp_add_half_and_sub_half (z w : Circle) :
    ∃ α ∈ Ico 0 (2 * π), ∃ γ ∈ Ico (-(2 * π)) (2 * π),
      Circle.exp ((α + γ) / 2) = z ∧ Circle.exp ((α - γ) / 2) = w := by
  have hexp (l : ℝ) (u : Circle) : ∃ x ∈ Ico l (l + 2 * π), Circle.exp x = u := by
    obtain ⟨x, hx, heq⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (arg u) l
    exact ⟨x, hx, heq.symm.trans (Circle.exp_arg u)⟩
  obtain ⟨α, hα, hzw⟩ := hexp 0 (z * w)
  obtain ⟨v, hv, hvz⟩ := hexp (-π) (z / Circle.exp (α / 2))
  refine ⟨α, by simpa only [zero_add] using hα, 2 * v, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [hv.1]
  · linarith [hv.2]
  · rw [show (α + 2 * v) / 2 = α / 2 + v by ring, Circle.exp_add, hvz]
    simp
  · rw [show (α - 2 * v) / 2 = α - (α / 2 + v) by ring, Circle.exp_sub, Circle.exp_add, hvz, hzw]
    simp

/-- On `[0, 2π) × [-2π, 2π)` the half-sum and half-difference phases determine both angles. -/
private theorem injOn_circleExp_add_half_sub_half :
    InjOn (fun p : ℝ × ℝ ↦ (Circle.exp ((p.1 + p.2) / 2), Circle.exp ((p.1 - p.2) / 2)))
      (Ico 0 (2 * π) ×ˢ Ico (-(2 * π)) (2 * π)) := by
  rintro ⟨α, γ⟩ h ⟨α', γ'⟩ h' heq
  have hadd : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) := congrArg Prod.fst heq
  have hsub : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) := congrArg Prod.snd heq
  have hα : α = α' := by
    apply Circle.exp_injOn_Ico (by linarith : 2 * π - 0 ≤ 2 * π) h.1 h'.1
    calc
      Circle.exp α = Circle.exp ((α + γ) / 2) * Circle.exp ((α - γ) / 2) := by
        rw [← Circle.exp_add]; congr 1; ring
      _ = Circle.exp α' := by rw [hadd, hsub, ← Circle.exp_add]; congr 1; ring
  subst α'
  have hγ : γ / 2 = γ' / 2 := by
    apply Circle.exp_injOn_Ico (by linarith : π - (-π) ≤ 2 * π)
    · exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    · exact ⟨by linarith [h'.2.1], by linarith [h'.2.2]⟩
    rw [add_div, add_div, Circle.exp_add, Circle.exp_add, mul_right_inj] at hadd
    exact hadd
  exact Prod.ext rfl (by linarith)

/-- **Euler angles cover SU(2).** Every element is `euler α β γ` with `0 ≤ α < 2π`, `0 ≤ β ≤ π`,
`-2π ≤ γ < 2π`. -/
theorem exists_euler_eq (g : SU2) :
    ∃ α β γ, α ∈ Ico 0 (2 * π) ∧ β ∈ Icc 0 π ∧ γ ∈ Ico (-(2 * π)) (2 * π) ∧
      euler α β γ = g := by
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := norm_topRow_sq_add g
  set β := 2 * Real.arccos ‖a‖
  have hβ : β ∈ Icc 0 π := ⟨by linarith [Real.arccos_nonneg ‖a‖],
    by linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg a)]⟩
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by ring]
    exact Real.cos_arccos (by linarith [norm_nonneg a]) (by nlinarith [sq_nonneg ‖b‖])
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := β / 2)
      (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
    have hsinSq : Real.sin (β / 2) ^ 2 = ‖b‖ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (β / 2), congrArg (· ^ 2) hcos]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsinSq).elim id fun _ ↦ by linarith [norm_nonneg b]
  obtain ⟨α, hα, γ, hγ, ha, hb⟩ :=
    exists_circleExp_add_half_and_sub_half (Circle.exp (arg a)) (Circle.exp (arg b))
  refine ⟨α, β, γ, hα, hβ, hγ, eq_of_topRow_eq ?_ ?_⟩
  · rw [euler_topLeft, hcos, ha, Circle.coe_exp, norm_mul_exp_arg_mul_I]
  · rw [euler_topRight, hsin, hb, Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- **Euler angles are a bijection on the generic set.** On `eulerBox` the parametrization is a
bijection onto the elements whose first row has two nonzero entries. -/
theorem bijOn_euler :
    BijOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerBox
      {g : SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0} := by
  have hcos {β : ℝ} (hβ : β ∈ Ioo 0 π) : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  have hsin {β : ℝ} (hβ : β ∈ Ioo 0 π) : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, β, γ⟩ hp
    have hβ := (mem_eulerBox.mp hp).2.1
    simp only [mem_ofPred_eq, euler_topLeft, euler_topRight, mul_ne_zero_iff,
      Complex.ofReal_ne_zero]
    exact ⟨⟨(hcos hβ).ne', Circle.coe_ne_zero _⟩, (hsin hβ).ne', Circle.coe_ne_zero _⟩
  · rintro ⟨α, β, γ⟩ hp ⟨α', β', γ'⟩ hp' heq
    obtain ⟨hα, hβ, hγ⟩ := mem_eulerBox.mp hp
    obtain ⟨hα', hβ', hγ'⟩ := mem_eulerBox.mp hp'
    have ha := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
    have hb := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) heq
    simp only [euler_topLeft, euler_topRight] at ha hb
    have hmid : β = β' := by
      have hn := congrArg norm ha
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hcos hβ), abs_of_pos (hcos hβ')] at hn
      have hh := Real.strictAntiOn_cos.injOn (x₁ := β / 2) (x₂ := β' / 2)
        ⟨by linarith [hβ.1], by linarith [hβ.2, Real.pi_pos]⟩
        ⟨by linarith [hβ'.1], by linarith [hβ'.2, Real.pi_pos]⟩ hn
      linarith
    subst β'
    have hpA : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hcos hβ).ne') ha)
    have hpB : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hsin hβ).ne') hb)
    have hangles := injOn_circleExp_add_half_sub_half (x₁ := (α, γ)) ⟨hα, hγ⟩
      (x₂ := (α', γ')) ⟨hα', hγ'⟩ (Prod.ext hpA hpB)
    exact congrArg (fun p : ℝ × ℝ ↦ (p.1, β, p.2)) hangles
  · intro g hg
    obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := exists_euler_eq g
    have hb : β ∈ Ioo 0 π := by
      constructor
      · refine lt_of_le_of_ne hβ.1 fun heq ↦ ?_
        subst β
        exact hg (by simp [euler_topRight])
      · refine lt_of_le_of_ne hβ.2 fun heq ↦ ?_
        subst β
        exact hg (by simp [euler_topLeft, Real.cos_pi_div_two])
    exact ⟨(α, β, γ), mem_eulerBox.mpr ⟨hα, hb, hγ⟩, rfl⟩

end TauCeti.SU2
