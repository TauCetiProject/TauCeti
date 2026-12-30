/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Euler.Haar
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic

/-!
# Orthogonality of Wigner's small `d` functions

For fixed magnetic quantum numbers `m'` and `m`, the functions `d^j_{m'm}` of different spins `j`
are orthogonal on `[0, π]` for the weight `sin β`, and the square norm of `d^j_{m'm}` is
`2 / (2j + 1)` when `|m'| ≤ j` and `|m| ≤ j` (otherwise `d^j_{m'm}` is zero). This is Schur
orthogonality of the matrix elements `D^j_{m'm}` of `SU(2)` in Euler angles: for equal `m'` and
equal `m` the phases in the outer angles cancel.

In the indices of `TauCeti.SU2.wignerSmallD d i k` the spin is `j = d / 2` and the magnetic quantum
numbers are `m' = i - d / 2` and `m = k - d / 2`, so the bounds on `m'` and `m` read `i ≤ d` and
`k ≤ d`.

## Main results

* `TauCeti.SU2.integral_wignerSmallD_mul_wignerSmallD`: for `i ≤ d` and `k ≤ d`,
  `∫₀^π d^j_{m'm} d^{j'}_{m'm} sin β dβ = 2 / (2j + 1)` for `j = j'`, and `0` for `j ≠ j'`; the
  indices `i'`, `k'` of the second function need no bound.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.6.1), p. 62.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.10.1, pp. 364–365.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984,
  (8.3.7)–(8.3.8), p. 292.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real

namespace TauCeti.SU2

/-- In Euler angles the product `D^j_{m'm} conj D^{j'}_{n'n}` has no phase when `m' = n'` and
`m = n`: it is the product of the two small `d` functions. -/
theorem matrixElement_euler_mul_conj_matrixElement_euler {d d' : ℕ} {i k : Fin (d + 1)}
    {i' k' : Fin (d' + 1)} (hi : magneticWeight d i = magneticWeight d' i')
    (hk : magneticWeight d k = magneticWeight d' k') (α β γ : ℝ) :
    matrixElement d i k (euler α β γ) * conj (matrixElement d' i' k' (euler α β γ)) =
      (wignerSmallD d i k β * wignerSmallD d' i' k' β : ℝ) := by
  have hphase (x y : ℝ) : exp (I * (x * y)) * conj (exp (I * (x * y))) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, mul_comm I, ← ofReal_mul, norm_exp_ofReal_mul_I]
    simp
  rw [matrixElement_euler, matrixElement_euler, ← hi, ← hk, map_mul, map_mul, conj_ofReal,
    ofReal_mul]
  linear_combination (wignerSmallD d i k β * wignerSmallD d' i' k' β : ℂ) *
    (exp (I * (magneticWeight d k * γ)) * conj (exp (I * (magneticWeight d k * γ))) *
      hphase (magneticWeight d i) α + hphase (magneticWeight d k) γ)

/-- **Orthogonality of `d^j_{m'm}` for fixed `(m', m)`.** Let the indices of the first function be
admissible, `i ≤ d` and `k ≤ d`. If the two functions have the same magnetic quantum numbers,
`2 i - d = 2 i' - d'` and `2 k - d = 2 k' - d'`, then
`∫₀^π d^j_{m'm}(β) d^{j'}_{m'm}(β) sin β dβ` is `2 / (2j + 1) = 2 / (d + 1)` for equal spins and `0`
for different spins. The indices `i'`, `k'` of the second function are not bounded: if one exceeds
`d'`, that function is zero and the spins differ. -/
theorem integral_wignerSmallD_mul_wignerSmallD {d d' i k i' k' : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (hm : 2 * (i : ℤ) - d = 2 * i' - d') (hn : 2 * (k : ℤ) - d = 2 * k' - d') :
    ∫ β in (0 : ℝ)..π, wignerSmallD d i k β * wignerSmallD d' i' k' β * Real.sin β =
      if d = d' then 2 / ((d : ℝ) + 1) else 0 := by
  -- If an index exceeds `d'`, the second function vanishes and the spins differ.
  by_cases h' : i' ≤ d' ∧ k' ≤ d'
  swap
  · rw [ite_eq_right (by omega)]
    have h0 (β : ℝ) : wignerSmallD d' i' k' β = 0 := by rw [wignerSmallD_def, ite_eq_right h']
    simp [h0]
  have hweight {p p' : ℕ} (h : 2 * (p : ℤ) - d = 2 * p' - d') :
      magneticWeight d p = magneticWeight d' p' := by
    have h2 : 2 * (p : ℝ) - d = 2 * p' - d' := by exact_mod_cast h
    rw [magneticWeight_def, magneticWeight_def]
    linear_combination h2 / 2
  have hschur := integral_matrixElement_mul_conj d d' ⟨i, by omega⟩ ⟨k, by omega⟩
    ⟨i', by omega⟩ ⟨k', by omega⟩
  rw [haarProb_eq_map_eulerMeasure, integral_map continuous_euler.aemeasurable
    (haarProb_eq_map_eulerMeasure ▸
      (integrable_matrixElement_mul_conj d d' _ _ _ _ (haarProb SU2)).aestronglyMeasurable)]
    at hschur
  simp_rw [matrixElement_euler_mul_conj_matrixElement_euler (d := d) (d' := d')
    (i := ⟨i, by omega⟩) (k := ⟨k, by omega⟩) (i' := ⟨i', by omega⟩) (k' := ⟨k', by omega⟩)
    (hweight hm) (hweight hn)] at hschur
  -- The integrals over the outer angles contribute `2π` and `4π`.
  have hprod := integral_eulerMeasure_mul_mul (fun _ ↦ 1)
    (fun β ↦ (wignerSmallD d i k β * wignerSmallD d' i' k' β : ℝ)) (fun _ ↦ 1)
  simp only [one_mul, mul_one] at hprod
  rw [hprod, setIntegral_const, setIntegral_const, Real.volume_real_Ico_of_le (by positivity),
    Real.volume_real_Ico_of_le (by linarith [Real.pi_pos])] at hschur
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [ofReal_mul] at hschur ⊢
  have hcond : (d = d' ∧ i = i' ∧ k = k') ↔ d = d' := ⟨And.left, fun h ↦ by omega⟩
  simp only [hcond, real_smul, mul_one] at hschur
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  calc
    _ = 2 * (if d = d' then ((d + 1 : ℕ) : ℂ)⁻¹ else 0) := by
      rw [← hschur]
      push_cast
      field_simp
      ring
    _ = _ := by split_ifs <;> simp [div_eq_mul_inv]

end TauCeti.SU2
