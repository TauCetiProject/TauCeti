/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.PrincipalMinorProd

/-!
# Flensted-Jensen's function is analytic on the unitary group

Let `ε : ι → ℤˣ` be signs, `U(ε)` the unitary group of the hermitian form of `diag(ε)` and `l` a
doubled Harish-Chandra parameter. Flensted-Jensen's function `c_λ`
(`TauCeti.DiscreteSeries.flenstedJensen`) is defined on all matrices by an integral over the maximal
compact subgroup of `U(ε)`, whose integrand has the denominator `m_{-(λ+ρ)}(k* a_g⁻¹ g k)`, with
`a_g` the block diagonal part of `g`. For `g ∈ U(ε)` the matrix `a_g⁻¹ g` is strictly accretive
(`Matrix.isStrictlyAccretive_inv_compactPart_mul`), so the denominator does not vanish, and `c_λ` is
complex analytic, as a function of a matrix, at every point of `U(ε)`. In particular `c_λ` and the
kernel `e_λ = deg_λ · conj c_λ` are continuous on `U(ε)`. No gap of `l` is needed.

## Main results

* `TauCeti.DiscreteSeries.analyticAt_flenstedJensen`: if the entries of `f` are complex analytic at
  `x` and `f x` preserves the form of `diag(ε)`, then `y ↦ c_λ(f y)` is complex analytic at `x`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensen`: `c_λ` is continuous on `U(ε)`.
* `TauCeti.DiscreteSeries.continuous_flenstedJensenKernel`: `e_λ` is continuous on `U(ε)`.

## Provenance

`analyticAt_flenstedJensen` corresponds to `New.HCParam.analyticAt_dsCoeff` in
`src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of the shorter formal proof of the
Riemann hypothesis for Dirichlet `L`-functions, <https://github.com/lsernau/grh-lean> (Apache 2.0,
Copyright 2026 Anthropic, PBC); the proof here goes through `TauCeti.analyticAt_integral_smul`.
-/

public section

open MeasureTheory Matrix TauCeti.Fock Set
open scoped ComplexConjugate
-- Analyticity in a matrix needs a norm: the proofs use the largest norm of an entry.
open scoped Matrix.Norms.Elementwise

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- The quotient `(g, u, v) ↦ m_Λ(a_g u) / m_{-(λ+ρ)}(v a_g⁻¹ g u)`, whose value at `(g, k, k*)` is
the factor depending on `g` in the integrand of Flensted-Jensen's function, is jointly complex
analytic at `(g, k, k*)` for `g ∈ U(ε)` and `k` in the maximal compact subgroup. -/
private theorem analyticAt_integrandQuotient (l : ι → ℤ) {g : Matrix ι ι ℂ}
    (hg : gᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * g = diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (k : maxCompact ε) :
    AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      (compactPart ε p.1 * p.2.1).principalMinorProd (lowestKType ε l) /
        (p.2.2 * ((compactPart ε p.1)⁻¹ * p.1) * p.2.1).principalMinorProd (-paramAddRho l))
      (g, ((k : GL ι ℂ) : Matrix ι ι ℂ), star ((k : GL ι ℂ) : Matrix ι ι ℂ)) := by
  set x : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ :=
    (g, ((k : GL ι ℂ) : Matrix ι ι ℂ), star ((k : GL ι ℂ) : Matrix ι ι ℂ))
  have hdet : ((k : GL ι ℂ) : Matrix ι ι ℂ).det ≠ 0 := GeneralLinearGroup.det_ne_zero _
  have ha : (compactPart ε g).det ≠ 0 := det_compactPart_ne_zero hg
  have hacc := (isStrictlyAccretive_inv_compactPart_mul ε hg).conjTranspose_mul_mul_of_isUnit
    (k : GL ι ℂ).isUnit
  have h₁ (i j : ι) : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      p.1 i j) x := analyticAt_fst.matrix_apply i j
  have h₂ (i j : ι) : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      p.2.1 i j) x := (analyticAt_fst.comp analyticAt_snd).matrix_apply i j
  have h₃ (i j : ι) : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      p.2.2 i j) x := (analyticAt_snd.comp analyticAt_snd).matrix_apply i j
  have hc (i j : ι) : AnalyticAt ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      compactPart ε p.1 i j) x := by
    simp only [compactPart_apply]
    split_ifs
    · exact h₁ i j
    · exact analyticAt_const
  refine (analyticAt_principalMinorProd (AnalyticAt.matrix_mul_apply hc h₂) ?_ _).div
    (analyticAt_principalMinorProd (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_mul_apply h₃
      (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_inv_apply hc ha) h₁)) h₂) ?_ _) ?_
  · rw [det_mul]
    exact mul_ne_zero ha hdet
  · exact hacc.det_ne_zero
  · exact hacc.principalMinorProd_ne_zero _

/-- The analyticity of `analyticAt_flenstedJensen` in the matrix itself. -/
private theorem analyticAt_flenstedJensen_matrix (l : ι → ℤ) {g : Matrix ι ι ℂ}
    (hg : star g * signMatrix ε * g = signMatrix ε) : AnalyticAt ℂ (flenstedJensen ε l) g := by
  rw [signMatrix_eq_diagonal, star_eq_conjTranspose] at hg
  -- The integrand is the weight `conj m_Λ(k)` times the quotient of `analyticAt_integrandQuotient`
  -- evaluated at `(u, v) = (k, k*)`.
  have hval : Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hφ : Continuous fun k : maxCompact ε ↦
      (((k : GL ι ℂ) : Matrix ι ι ℂ), star ((k : GL ι ℂ) : Matrix ι ι ℂ)) := hval.prodMk hval.star
  have hint : Integrable (fun k : maxCompact ε ↦
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)))
      (haarProb (maxCompact ε)) :=
    (Complex.continuous_conj.comp
      (continuous_principalMinorProd_maxCompact ε _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI := analyticAt_integral_smul (isCompact_range hφ) hφ mem_range_self
    (forall_mem_range.2 (analyticAt_integrandQuotient l hg)) hint
  refine (hI.div_const (c := (kTypeNormSq ε (lowestKType ε l) : ℂ))).congr (.of_forall fun q ↦ ?_)
  rw [flenstedJensen_def, flenstedJensenIntegral_def]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun k ↦ ?_))
  simp only [smul_eq_mul]
  ring

/-- **Flensted-Jensen's function is complex analytic at every point of `U(ε)`**, for every doubled
parameter `l`: if the entries of `f` are complex analytic at `x` and `f x` preserves the hermitian
form of `diag(ε)`, then `y ↦ c_λ(f y)` is complex analytic at `x`. -/
theorem analyticAt_flenstedJensen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → Matrix ι ι ℂ} {x : V} (l : ι → ℤ) (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x)
    (hx : star (f x) * signMatrix ε * f x = signMatrix ε) :
    AnalyticAt ℂ (fun y ↦ flenstedJensen ε l (f y)) x :=
  (analyticAt_flenstedJensen_matrix l hx).comp (f := f) (analyticAt_matrix_iff.2 hf)

variable (ε) in
/-- Flensted-Jensen's function `c_λ` is continuous on `U(ε)`. -/
theorem continuous_flenstedJensen (l : ι → ℤ) :
    Continuous fun g : unitaryGroup ε ↦ flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
  continuous_iff_continuousAt.2 fun g ↦
    (analyticAt_flenstedJensen_matrix l (mem_unitaryGroupOf_iff.1 g.property)).continuousAt.comp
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
