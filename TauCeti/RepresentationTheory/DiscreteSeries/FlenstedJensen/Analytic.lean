/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.Normed
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting

/-!
# Flensted-Jensen's function is analytic along analytic families in the unitary group

Let `ε : ι → ℤˣ` be signs, `U(ε)` the unitary group of the hermitian form of `diag(ε)` and `l` a
doubled Harish-Chandra parameter. Flensted-Jensen's function `c_λ`
(`TauCeti.DiscreteSeries.flenstedJensen`) is complex analytic, as a function of a matrix, at every
point of `U(ε)` (`TauCeti.DiscreteSeries.analyticAt_flenstedJensen_coe`). Hence it is analytic along
families of matrices with analytic entries, at the parameters where the matrix preserves the form,
and `c_λ` and the kernel `e_λ = deg_λ · conj c_λ` are continuous on `U(ε)`. No gap of `l` is needed.

## Main results

* `TauCeti.DiscreteSeries.analyticAt_flenstedJensen_comp`: if the entries of `f` are complex
  analytic at `x` and `f x` preserves the form of `diag(ε)`, then `y ↦ c_λ(f y)` is complex analytic
  at `x`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensen`: `c_λ` is continuous on `U(ε)`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensenKernel`: `e_λ` is continuous on `U(ε)`.

## Provenance

`analyticAt_flenstedJensen_comp` corresponds to `New.HCParam.analyticAt_dsCoeff` in
`src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of the shorter formal proof of the
Riemann hypothesis for Dirichlet `L`-functions, <https://github.com/lsernau/grh-lean> (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix TauCeti.Fock
open scoped ComplexConjugate
-- Analyticity in a matrix needs a norm: `analyticAt_flenstedJensen` is stated for this one.
open scoped Matrix.Norms.Operator

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- **Flensted-Jensen's function is complex analytic along analytic families** at the points of
`U(ε)`, for every doubled parameter `l`: if the entries of `f` are complex analytic at `x` and
`f x` preserves the hermitian form of `diag(ε)`, then `y ↦ c_λ(f y)` is complex analytic at `x`. -/
theorem analyticAt_flenstedJensen_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → Matrix ι ι ℂ} {x : V} (l : ι → ℤ) (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x)
    (hx : star (f x) * signMatrix ε * f x = signMatrix ε) :
    AnalyticAt ℂ (fun y ↦ flenstedJensen ε l (f y)) x := by
  let e : (ι → ι → ℂ) ≃L[ℂ] Matrix ι ι ℂ := ofContinuousLinearEquiv ℂ
  have hfx : AnalyticAt ℂ f x := ((e.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.2 fun a ↦ analyticAt_pi_iff.2 (hf a))).congr
      (.of_forall fun y ↦ congrFun (coe_ofContinuousLinearEquiv ℂ) (f y))
  exact (analyticAt_flenstedJensen (isStrictlyAccretive_inv_compactPart_mul ε (by
    simpa [signMatrix_eq_diagonal, star_eq_conjTranspose] using hx))).comp (f := f) hfx

variable (ε) in
/-- Flensted-Jensen's function `c_λ` is continuous on `U(ε)`. -/
theorem continuous_flenstedJensen (l : ι → ℤ) :
    Continuous fun g : unitaryGroup ε ↦ flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
  continuous_iff_continuousAt.2 fun g ↦
    (analyticAt_flenstedJensen_coe g).continuousAt.comp
      (f := fun g : unitaryGroup ε ↦ ((g : GL ι ℂ) : Matrix ι ι ℂ))
      unitaryGroupOf.continuous_val.continuousAt

/-- The Flensted-Jensen kernel `e_λ = deg_λ · conj c_λ` is continuous on `U(ε)`. -/
theorem continuous_flenstedJensenKernel {n : ℕ} (ε : Fin n → ℤˣ)
    [MeasurableSpace (unitaryGroup ε)] (l : Fin n → ℤ) :
    Continuous fun g : unitaryGroup ε ↦
      flenstedJensenKernel ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [flenstedJensenKernel_apply]
  exact continuous_const.mul (Complex.continuous_conj.comp (continuous_flenstedJensen ε l))

end TauCeti.DiscreteSeries
