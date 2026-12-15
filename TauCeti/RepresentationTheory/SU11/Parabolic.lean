/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.RepresentationTheory.SU11.Euler

/-!
# The parabolic subgroup of `SU(1,1)`

The elements `SU11.parabolic s = [[1 + is/2, s/2], [s/2, 1 - is/2]]`, `s : ℝ`, form a
one-parameter subgroup of `SU(1,1)`: the image, under the Cayley isomorphism
`SL(2, ℝ) ≃ SU(1,1)`, of the unipotent upper triangular subgroup. Together with the rotations and
the boosts of `TauCeti.SU11.rotation` and `TauCeti.SU11.boost` it represents the three kinds of
one-parameter subgroups of `SU(1,1)`: elliptic, hyperbolic and parabolic.

## Main definitions

* `TauCeti.SU11.parabolic s`: the parabolic element with parameter `s`.

## Main results

* `TauCeti.SU11.entryA_parabolic`, `TauCeti.SU11.entryB_parabolic`: its entries `1 + is/2` and
  `s/2`.
* `TauCeti.SU11.parabolic_zero`, `TauCeti.SU11.parabolic_add`, `TauCeti.SU11.parabolic_neg`:
  `parabolic` is a homomorphism from `ℝ`, continuous by `TauCeti.SU11.continuous_parabolic`.
* `TauCeti.SU11.parabolic_eq_euler`: in Euler coordinates,
  `parabolic s = g(β, 2 arsinh (s/2), β)` with `β = arctan (s/2)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §7.7.1, pp. 434–435.
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, (5.156)–(5.158),
  p. 226.

The definition and the proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/SU11/Basic/BoostMatrixElements.lean`
(`parabolic`, `parabolic_zero`, `parabolic_add`) and `SFVK/SU11/MatrixElements.lean`
(`parabolic_eq_euler`).
-/

public section

open Real

namespace TauCeti.SU11

/-- The parabolic element `[[1 + is/2, s/2], [s/2, 1 - is/2]]` of `SU(1,1)`. -/
noncomputable def parabolic (s : ℝ) : SU11 :=
  ofPair (1 + ((s / 2 : ℝ) : ℂ) * Complex.I) ((s / 2 : ℝ) : ℂ) (by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
    ring)

/-- The upper-left entry of the parabolic element is `1 + is/2`. -/
@[simp]
theorem entryA_parabolic (s : ℝ) :
    (parabolic s).entryA = 1 + ((s / 2 : ℝ) : ℂ) * Complex.I := by
  simp [parabolic]

/-- The upper-right entry of the parabolic element is `s/2`. -/
@[simp]
theorem entryB_parabolic (s : ℝ) : (parabolic s).entryB = ((s / 2 : ℝ) : ℂ) := by
  simp [parabolic]

/-- The parabolic element with parameter `0` is the identity. -/
@[simp]
theorem parabolic_zero : parabolic 0 = 1 := by ext <;> simp

/-- **The parabolic subgroup**: the parameters of the parabolic elements add under
multiplication. -/
theorem parabolic_add (s s' : ℝ) : parabolic (s + s') = parabolic s * parabolic s' := by
  ext
  · simp only [entryA_mul, entryA_parabolic, entryB_parabolic, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    linear_combination (-(s : ℂ) * s' / 4) * Complex.I_sq
  · simp only [entryB_mul, entryA_parabolic, entryB_parabolic, Complex.star_def, map_add, map_one,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

/-- The parabolic element depends continuously on its parameter. -/
@[fun_prop]
theorem continuous_parabolic : Continuous parabolic := by
  rw [continuous_iff_entryA_entryB]
  constructor
  · simp only [entryA_parabolic]
    fun_prop
  · simp only [entryB_parabolic]
    fun_prop

/-- The parabolic element with parameter `-s` is the inverse of the one with parameter `s`. -/
theorem parabolic_neg (s : ℝ) : parabolic (-s) = (parabolic s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← parabolic_add, neg_add_cancel, parabolic_zero])

/-- **The parabolic subgroup in Euler angles** (Vilenkin and Klimyk, §7.7.1):
`parabolic s = g(β, 2 arsinh (s/2), β)` with `β = arctan (s/2)`; the entries are
`1 + is/2 = cosh (t/2) e ^ (iβ)` and `s/2 = sinh (t/2)` for `t = 2 arsinh (s/2)`. -/
theorem parabolic_eq_euler (s : ℝ) :
    parabolic s = euler (arctan (s / 2)) (2 * arsinh (s / 2)) (arctan (s / 2)) := by
  have hr : √(1 + (s / 2) ^ 2) ≠ 0 := (sqrt_pos_of_pos (by positivity)).ne'
  ext
  · rw [entryA_parabolic, entryA_euler, mul_div_cancel_left₀ _ two_ne_zero, cosh_arsinh]
    simp only [add_self_div_two, Circle.coe_exp, Complex.exp_ofReal_mul_I, cos_arctan, sin_arctan,
      Complex.ofReal_div, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hr]
  · simp [entryB_euler]

end TauCeti.SU11
