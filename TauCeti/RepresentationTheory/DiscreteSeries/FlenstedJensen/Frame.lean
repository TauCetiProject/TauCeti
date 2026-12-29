/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution

/-!
# Flensted-Jensen's function read in a frame

Let `ε : ι → ℤˣ` be signs and `A` a Hermitian matrix carried to the sign form `diag(ε)` by an
invertible change of frame `x`, that is `xᴴ A x = diag(ε)`. Then
`Matrix.unitaryGroupOf.frameEquiv` identifies `U(A)` with `U(ε)` through `g ↦ x⁻¹ g x`. For a
doubled Harish-Chandra parameter `l = 2λ`, the **function in the frame**
`TauCeti.DiscreteSeries.flenstedJensenInFrame` is Flensted-Jensen's function `c_λ`
(`TauCeti.DiscreteSeries.flenstedJensen`) pulled back along this frame:

`c_λ^x(g) = c_λ(x⁻¹ g x)`, `g ∈ U(A)`.

This is the form of the discrete series coefficient of the unitary group of a Hermitian form given
in an arbitrary frame, rather than in the standard sign form `diag(ε)`; the coefficient of `U(A)` is
read through the frame `x`.

Because the change of frame is a conjugation `g ↦ x⁻¹ g x`, the Cayley density is invariant under
simultaneous congruence of the form and Cayley coordinates (`S ↦ xᴴ S x`), and the coordinate
Jacobian `(|det diag(ε)| / |det A|) ^ n` is `1` whenever `|det A| = 1` (in particular when `A` is a
Hermitian involution); thus `Matrix.unitaryGroupOf.measurePreserving_frameEquiv_compactDualMeasure`
carries the compact-dual measure of `U(A)` to that of `U(ε)`, and the integral of `c_λ^x` against
the compact-dual measure of `U(A)` equals the integral of `c_λ` against that of `U(ε)`
(`TauCeti.DiscreteSeries.integral_flenstedJensenInFrame`).

## Main definitions

* `TauCeti.DiscreteSeries.flenstedJensenInFrame ε l hx g`: `c_λ(x⁻¹ g x)` for `g ∈ U(A)`.

## Main results

* `TauCeti.DiscreteSeries.flenstedJensenInFrame_def`: `c_λ^x(g)` as the pullback of `c_λ` along
  `Matrix.unitaryGroupOf.frameEquiv`.
* `TauCeti.DiscreteSeries.flenstedJensenInFrame_apply`: `c_λ^x(g) = c_λ(x⁻¹ g x)`.
* `TauCeti.DiscreteSeries.flenstedJensenInFrame_one`: `c_λ^x(1) = 1`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensenInFrame`: `c_λ^x` is continuous on `U(A)`.
* `TauCeti.DiscreteSeries.integral_flenstedJensenInFrame`: for `‖A.det‖ = 1`, the integral of
  `c_λ^x` against the compact-dual measure of `U(A)` is the integral of `c_λ` against that of
  `U(ε)`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the function in a frame and its continuity follow
  `New.HCParam.dsCoeffInFrame` and `New.continuous_dsCoeffInFrame`, and the integral identity
  follows `New.integral_comp_frameEquiv`, in `src/Lib/Weil/Periods/Grading.lean`; there the frame
  is bundled as a `New.DiscreteSeries.SignFrame` typeclass.
-/

public section

open MeasureTheory Matrix TauCeti.Fock

namespace TauCeti.DiscreteSeries

section Def

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (l : ι → ℤ)
  {A : Matrix ι ι ℂ} {x : GL ι ℂ} (hx : star (x : Matrix ι ι ℂ) * A * x = signMatrix ε)

/-- **Flensted-Jensen's function read in a frame** `c_λ^x(g) = c_λ(x⁻¹ g x)`, for a Hermitian
matrix `A` carried to the sign form by `xᴴ A x = diag(ε)`, so that
`Matrix.unitaryGroupOf.frameEquiv hx` identifies `U(A)` with `U(ε)` through `g ↦ x⁻¹ g x`. -/
noncomputable def flenstedJensenInFrame (g : unitaryGroupOf A) : ℂ :=
  flenstedJensen ε l ((unitaryGroupOf.frameEquiv hx g : GL ι ℂ) : Matrix ι ι ℂ)

/-- The defining formula of `flenstedJensenInFrame` as the pullback of `flenstedJensen` along
`Matrix.unitaryGroupOf.frameEquiv`. -/
theorem flenstedJensenInFrame_def (g : unitaryGroupOf A) :
    flenstedJensenInFrame ε l hx g =
      flenstedJensen ε l ((unitaryGroupOf.frameEquiv hx g : GL ι ℂ) : Matrix ι ι ℂ) :=
  (rfl)

/-- `c_λ^x(g) = c_λ(x⁻¹ g x)`. -/
theorem flenstedJensenInFrame_apply (g : unitaryGroupOf A) :
    flenstedJensenInFrame ε l hx g =
      flenstedJensen ε l (((x⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * ((g : GL ι ℂ) : Matrix ι ι ℂ) *
        ((x : GL ι ℂ) : Matrix ι ι ℂ)) := by
  rw [flenstedJensenInFrame_def, unitaryGroupOf.coe_frameEquiv]
  simp [Units.val_mul]

/-- `c_λ^x(1) = 1`: the frame identification is a group homomorphism, so it fixes the identity, and
`c_λ(1) = 1`. -/
@[simp]
theorem flenstedJensenInFrame_one : flenstedJensenInFrame ε l hx 1 = 1 := by
  rw [flenstedJensenInFrame_def, map_one]; simp

/-- Flensted-Jensen's function read in a frame is continuous on `U(A)`: the frame identification
`g ↦ x⁻¹ g x` is the transport of the Cayley chart, which is continuous into `U(ε)`, where `c_λ` is
continuous. -/
@[fun_prop]
theorem continuous_flenstedJensenInFrame : Continuous (flenstedJensenInFrame ε l hx) := by
  have hb : star (x : Matrix ι ι ℂ) * ((1 : ℝ) • A) * x = signMatrix ε := by rwa [one_smul]
  have hab : x⁻¹ * x ∈ unitaryGroupOf (signMatrix ε) := by rw [inv_mul_cancel]; exact one_mem _
  have hφ : Continuous (unitaryGroupOf.frameEquiv hx) := by
    change Continuous (unitaryGroupOf.frameEquiv hx).toEquiv
    rw [← unitaryGroupOf.transport_eq_frameEquiv hb hab hx]
    exact unitaryGroupOf.continuous_transport one_ne_zero hb hab
  exact (continuous_flenstedJensen ε l).comp hφ

end Def

section Integral

variable {n : ℕ} (ε : Fin n → ℤˣ) (l : Fin n → ℤ) {A : Matrix (Fin n) (Fin n) ℂ} {x : GL (Fin n) ℂ}
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]
  [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]

/-- **The function-in-frame integral equals the coefficient integral.** For a matrix `A` with
`‖A.det‖ = 1` carried to the sign form by `xᴴ A x = diag(ε)`, the integral of Flensted-Jensen's
function read in the frame against the compact-dual measure of `U(A)` is the integral of `c_λ`
against the compact-dual measure of `U(ε)`. -/
theorem integral_flenstedJensenInFrame
    (hx : star (x : Matrix (Fin n) (Fin n) ℂ) * A * x = signMatrix ε) (hdet : ‖A.det‖ = 1) :
    ∫ g : unitaryGroupOf A, flenstedJensenInFrame ε l hx g ∂unitaryGroupOf.compactDualMeasure A =
      ∫ g : unitaryGroup ε, flenstedJensen ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ∂unitaryGroupOf.compactDualMeasure (signMatrix ε) := by
  have hA : A.IsHermitian := isHermitian_iff_isSelfAdjoint.2 <|
    (x.isUnit.isSelfAdjoint_conjugate_iff').1 <| by
      rw [hx]; exact isHermitian_iff_isSelfAdjoint.1 conjTranspose_signMatrix
  have hmp := unitaryGroupOf.measurePreserving_frameEquiv_compactDualMeasure hA hx
    (hdet.trans (norm_det_eq_one_of_mul_self_eq_one signMatrix_mul_signMatrix).symm)
  simp_rw [flenstedJensenInFrame_def]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (continuous_flenstedJensen ε l).aestronglyMeasurable]

end Integral

end TauCeti.DiscreteSeries
