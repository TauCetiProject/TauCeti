/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Normed.Algebra.RealField

/-!
# The real field norm of a normed field

Let `𝕜` be a normed field which is a normed algebra over `ℝ`, such as `ℝ`, `ℂ` or the completion of
a number field at an infinite place. For `z` in `𝕜`, the field norm `Algebra.norm ℝ z` has absolute
value `‖z‖ ^ finrank ℝ 𝕜`. By the Gelfand–Mazur theorem `𝕜` is isometrically isomorphic to `ℝ` or
`ℂ`, and for `ℂ` this is Mathlib's `Algebra.norm_complex_apply`.

Its purpose is to move determinant estimates between `𝕜` and `ℝ`. By
`LinearMap.det_restrictScalars`, the real determinant of a `𝕜`-linear map, viewed as an
`ℝ`-linear map, is the field norm of its `𝕜`-determinant. This identity turns that field norm into
a power of the norm of `𝕜`, so real determinant bounds (for instance in terms of operator norms)
give the corresponding bounds over `𝕜`.

## Main results

* `TauCeti.abs_algebraNorm_eq_norm_pow`: `|Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜`.
-/

public section

open Module

namespace TauCeti

/-- The real field norm of `z` in a normed field `𝕜` over `ℝ` has absolute value
`‖z‖ ^ finrank ℝ 𝕜`. -/
theorem abs_algebraNorm_eq_norm_pow {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (z : 𝕜) :
    |Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜 := by
  obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := NormedAlgebra.Real.nonempty_algEquiv_or 𝕜
  · rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_self, MonoidHom.id_apply, e.abs_apply_of_real,
      e.toLinearEquiv.finrank_eq, finrank_self, pow_one]
  · rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_complex_apply, e.toLinearEquiv.finrank_eq,
      Complex.finrank_real_complex, Complex.normSq_eq_norm_sq, e.norm_apply_of_complex, abs_sq]

end TauCeti
