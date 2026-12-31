/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU11.ImaginaryAngle
public import TauCeti.RepresentationTheory.SU11.MatrixElement.Basic
public import TauCeti.RepresentationTheory.SU11.Parabolic

/-!
# Matrix elements of the principal series at `boostY` and at parabolic elements

The matrix elements `D_{m'm}` of the principal series of `SU(1,1)` in the Fourier basis are, in
Euler angles, `D_{m'm}(euler α t γ) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`
(`TauCeti.SU11.principalSeries_matrixElement_euler_eq`), with the weights `m' = n' - e/2` and
`m = n - e/2` for the Fourier indices `n'`, `n` and the parity `e`. Two further one-parameter
subgroups have explicit Euler angles, and their matrix elements follow.

* The hyperbolic elements `boostY t = euler (π/2) t (-π/2)`, the boosts along the second axis:
  `D_{m'm}(boostY t) = i^{m' - m} 𝔓^τ_{m'm}(cosh t)`, where `m' - m = n' - n` is an integer.
* The parabolic elements `parabolic s = [[1 + is/2, s/2], [s/2, 1 - is/2]]`, with Euler angles
  `(β, 2 arsinh (s/2), β)` for `β = arctan (s/2)`:
  `D_{m'm}(parabolic s) = e^{i(m' + m) arctan (s/2)} 𝔓^τ_{m'm}(cosh (2 arsinh (s/2)))`, where
  `cosh (2 arsinh (s/2)) = 1 + s²/2` (`Real.cosh_two_mul_arsinh`).

Both identities hold for every complex degree `τ`.

## Main results

* `TauCeti.SU11.principalSeries_matrixElement_boostY`: the matrix elements at `boostY t`.
* `TauCeti.SU11.principalSeries_matrixElement_parabolic`: the matrix elements at `parabolic s`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §7.7.1, pp. 434–435.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, (5.156)–(5.158), p. 226.

The parabolic formula is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`principalSeries_matrixElement_parabolic`).
-/

public section

open Complex ContRepresentation
open scoped Real

namespace TauCeti.SU11

/-- The period `2π` of the Fourier basis is positive. -/
local instance oneParameterTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The boosts along the second axis.** In the Fourier basis of the principal series,
`D_{m'm}(boostY t) = i^{m' - m} 𝔓^τ_{m'm}(cosh t)` with `m' = n' - e/2` and `m = n - e/2`, so that
`m' - m = n' - n`. -/
theorem principalSeries_matrixElement_boostY (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t : ℝ) :
    matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (boostY t) =
      I ^ (n' - n) * boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) t := by
  have hI : I ^ (n' - n) = exp ((n' - n : ℤ) * (π / 2 * I)) := by
    rw [exp_intCast_mul, exp_pi_div_two_mul_I]
  rw [boostY_eq_euler, principalSeries_matrixElement_euler_eq, hI]
  congr 2
  push_cast
  ring

/-- **The parabolic subgroup.** In the Fourier basis of the principal series,
`D_{m'm}(parabolic s) = e^{i(m' + m) arctan (s/2)} 𝔓^τ_{m'm}(cosh (2 arsinh (s/2)))` with
`m' = n' - e/2` and `m = n - e/2`. -/
theorem principalSeries_matrixElement_parabolic (τ : ℂ) (e : Fin 2) (n' n : ℤ) (s : ℝ) :
    matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (parabolic s) =
      exp ((((n' - (e : ℕ) / 2 + (n - (e : ℕ) / 2) : ℝ) * Real.arctan (s / 2) : ℝ) : ℂ) * I) *
        boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) (2 * Real.arsinh (s / 2)) := by
  rw [parabolic_eq_euler, principalSeries_matrixElement_euler_eq, add_mul]

end TauCeti.SU11
