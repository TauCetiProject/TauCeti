/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Transport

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

Because the change of frame is a conjugation `g ↦ x⁻¹ g x` and the compact-dual measure
`Matrix.unitaryGroupOf.compactDualMeasure` is a Haar measure built from the signature-independent
Cayley density, the frame identification preserves it when `A` is a Hermitian involution; so the
integral of `c_λ^x` against the compact-dual measure of `U(A)` is the integral of `c_λ` against that
of `U(ε)` (`TauCeti.DiscreteSeries.integral_flenstedJensenInFrame`).

## Main definitions

* `TauCeti.DiscreteSeries.flenstedJensenInFrame ε l hx g`: `c_λ(x⁻¹ g x)` for `g ∈ U(A)`.

## Main results

* `TauCeti.DiscreteSeries.flenstedJensenInFrame_apply`: `c_λ^x(g) = c_λ(x⁻¹ g x)`.
* `TauCeti.DiscreteSeries.flenstedJensenInFrame_one`: `c_λ^x(1) = 1`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensenInFrame`: `c_λ^x` is continuous on `U(A)`.
* `TauCeti.DiscreteSeries.measurePreserving_frameEquiv_compactDualMeasure`: for a Hermitian
  involution `A`, the frame identification carries the compact-dual measure of `U(A)` to that of
  `U(ε)`.
* `TauCeti.DiscreteSeries.integral_flenstedJensenInFrame`: for a Hermitian involution `A`, the
  integral of `c_λ^x` against the compact-dual measure of `U(A)` is the integral of `c_λ` against
  that of `U(ε)`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the function in a frame and its continuity follow
  `New.HCParam.dsCoeffInFrame` and `New.continuous_dsCoeffInFrame`, and the integral identity
  follows `New.DiscreteSeries.measurePreserving_frameEquiv` and `New.integral_comp_frameEquiv`, in
  `src/Lib/Weil/Periods/Grading.lean`; there the frame is bundled as a
  `New.DiscreteSeries.SignFrame` typeclass.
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

/-- The frame identification `g ↦ x⁻¹ g x` is the transport of the Cayley chart with factors `x⁻¹`
and `x`. This repackages `Matrix.unitaryGroupOf.transport`, whose continuity and measure transport
are already available, as `Matrix.unitaryGroupOf.frameEquiv`. -/
private theorem exists_transport_eq_frameEquiv :
    ∃ (hb : star (x : Matrix ι ι ℂ) * ((1 : ℝ) • A) * x = signMatrix ε)
      (hab : (x⁻¹ * x : GL ι ℂ) ∈ unitaryGroupOf (signMatrix ε)),
      ⇑(unitaryGroupOf.transport one_ne_zero hb hab) = unitaryGroupOf.frameEquiv hx :=
  ⟨by rwa [one_smul], by rw [inv_mul_cancel]; exact one_mem _,
    funext fun g ↦ Subtype.ext (Units.ext (by
      rw [unitaryGroupOf.coe_transport_apply, unitaryGroupOf.coe_frameEquiv]
      simp [Units.val_mul]))⟩

/-- `c_λ^x(g) = c_λ(x⁻¹ g x)`. -/
theorem flenstedJensenInFrame_apply (g : unitaryGroupOf A) :
    flenstedJensenInFrame ε l hx g =
      flenstedJensen ε l (((x⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * ((g : GL ι ℂ) : Matrix ι ι ℂ) *
        ((x : GL ι ℂ) : Matrix ι ι ℂ)) := by
  rw [flenstedJensenInFrame, unitaryGroupOf.coe_frameEquiv]
  simp [Units.val_mul]

/-- `c_λ^x(1) = 1`: the frame identification is a group homomorphism, so it fixes the identity, and
`c_λ(1) = 1`. -/
@[simp]
theorem flenstedJensenInFrame_one : flenstedJensenInFrame ε l hx 1 = 1 := by
  rw [flenstedJensenInFrame, map_one]; simp

/-- Flensted-Jensen's function read in a frame is continuous on `U(A)`: the frame identification
`g ↦ x⁻¹ g x` is the transport of the Cayley chart, which is continuous into `U(ε)`, where `c_λ` is
continuous. -/
@[fun_prop]
theorem continuous_flenstedJensenInFrame : Continuous (flenstedJensenInFrame ε l hx) := by
  obtain ⟨hb, hab, hfun⟩ := exists_transport_eq_frameEquiv ε hx
  have hφ : Continuous fun g : unitaryGroupOf A ↦
      (unitaryGroupOf.frameEquiv hx g : unitaryGroup ε) := by
    rw [← hfun]; exact unitaryGroupOf.continuous_transport one_ne_zero hb hab
  exact (continuous_flenstedJensen ε l).comp hφ

end Def

section Integral

variable {n : ℕ} (ε : Fin n → ℤˣ) (l : Fin n → ℤ) {A : Matrix (Fin n) (Fin n) ℂ} {x : GL (Fin n) ℂ}
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]
  [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]

/-- The frame identification `g ↦ x⁻¹ g x` carries the compact-dual measure of `U(A)` to that of
`U(ε)`, for a Hermitian involution `A`: it is the transport `g ↦ x⁻¹ g x` of the Cayley measure,
which is measure preserving, and the compact-dual measure is a fixed scalar multiple of it. -/
theorem measurePreserving_frameEquiv_compactDualMeasure (hA : A.IsHermitian) (hAA : A * A = 1)
    (hx : star (x : Matrix (Fin n) (Fin n) ℂ) * A * x = signMatrix ε) :
    MeasurePreserving (unitaryGroupOf.frameEquiv hx)
      (unitaryGroupOf.compactDualMeasure A) (unitaryGroupOf.compactDualMeasure (signMatrix ε)) := by
  obtain ⟨hb, hab, hfun⟩ := exists_transport_eq_frameEquiv ε hx
  have hmp := unitaryGroupOf.measurePreserving_transport_of_mul_self_eq_one
    (μ := skewHermitianLebesgue n) hA hAA signMatrix_mul_signMatrix one_ne_zero hb hab
  rw [unitaryGroupOf.compactDualMeasure_def, unitaryGroupOf.compactDualMeasure_def, ← hfun]
  exact hmp.smul_measure _

/-- **The function-in-frame integral equals the coefficient integral.** For a Hermitian involution
`A` carried to the sign form by `xᴴ A x = diag(ε)`, the integral of Flensted-Jensen's function read
in the frame against the compact-dual measure of `U(A)` is the integral of `c_λ` against the
compact-dual measure of `U(ε)`. -/
theorem integral_flenstedJensenInFrame (hA : A.IsHermitian) (hAA : A * A = 1)
    (hx : star (x : Matrix (Fin n) (Fin n) ℂ) * A * x = signMatrix ε) :
    ∫ g : unitaryGroupOf A, flenstedJensenInFrame ε l hx g ∂unitaryGroupOf.compactDualMeasure A =
      ∫ g : unitaryGroup ε, flenstedJensen ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ∂unitaryGroupOf.compactDualMeasure (signMatrix ε) := by
  have hmp := measurePreserving_frameEquiv_compactDualMeasure ε hA hAA hx
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (continuous_flenstedJensen ε l).aestronglyMeasurable]
  rfl

end Integral

end TauCeti.DiscreteSeries
