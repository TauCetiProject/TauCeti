/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SmallestArgmin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.MeasurableSelection
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Statistics.LinearModel.ResidualVariance

/-!
# Akaike's and Schwarz's information criteria

In the Gaussian regression model `Y = f + σ ξ` on `ℝⁿ`, with `ξ` standard Gaussian and `σ` known,
the log-likelihood of the mean `g` is `ℓ(g; Y) = -(n / 2) log (2 π σ²) - ‖Y - g‖² / (2 σ²)`. Over a
linear model, a subspace `S`, it is maximized by the least-squares fit `P_S Y`. The maximized
log-likelihood is an optimistic estimate of the log-likelihood of the fit at an independent copy
`Y'` of `Y`: its expected excess is the dimension of `S`, whether or not `f ∈ S`.

Akaike's criterion corrects for this optimism. For a finite ordered family of linear models `S j`
it selects the smallest index minimizing `‖Y - P_{S j} Y‖² / σ² + 2 dim S j`, which is
`-2 ℓ(P_{S j} Y; Y) + 2 dim S j` up to a constant. Schwarz's criterion has the factor `log n` in
place of `2`.

At `σ = 0` the quotients by `σ²` are `0` by Lean's convention for division, and the logarithm is
`log 0 = 0`; then `gaussLogLik` is `0` and the two selectors see only the penalties.

## Main definitions

* `TauCeti.gaussLogLik σ g Y`: the Gaussian log-likelihood of the mean `g` at `Y`.
* `TauCeti.aicSelector S σ Y`, `TauCeti.bicSelector S σ Y`: the model selected by Akaike's and by
  Schwarz's criterion, with ties broken towards the smaller index.

## Main results

* `TauCeti.map_add_smul_stdGaussian_eq_withDensity_gaussLogLik`: for `σ ≠ 0`, the law of
  `g + σ ξ` has the density `exp (gaussLogLik σ g ·)`.
* `Submodule.gaussLogLik_le_gaussLogLik_starProjection`: the least-squares fit maximizes the
  log-likelihood over a linear model.
* `Submodule.aic_optimism`: the expected optimism of the maximized log-likelihood is the dimension
  of the model.
* `TauCeti.aicSelector_eq_smallestArgmin_gaussLogLik`,
  `TauCeti.bicSelector_eq_smallestArgmin_gaussLogLik`: the selectors minimize minus twice the
  maximized log-likelihood plus the penalty.
* `TauCeti.measurable_aicSelector`, `TauCeti.measurable_bicSelector`: the selectors are measurable.

## References

* H. Akaike, *Information theory and an extension of the maximum likelihood principle*, Second
  International Symposium on Information Theory, 1973, pp. 267–281.
* G. Schwarz, *Estimating the dimension of a model*, Annals of Statistics 6 (1978), 461–464.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {n : ℕ}

/-! ### The Gaussian log-likelihood -/

/-- The Gaussian log-likelihood `-(n / 2) log (2 π σ²) - ‖Y - g‖² / (2 σ²)` of the mean `g` at the
observation `Y`, with known variance `σ²`. At `σ = 0` it is `0`. -/
noncomputable def gaussLogLik (σ : ℝ) (g Y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(n / 2 : ℝ) * log (2 * π * σ ^ 2) - ‖Y - g‖ ^ 2 / (2 * σ ^ 2)

/-- Unfolding `gaussLogLik`. -/
theorem gaussLogLik_def (σ : ℝ) (g Y : EuclideanSpace ℝ (Fin n)) :
    gaussLogLik σ g Y = -(n / 2 : ℝ) * log (2 * π * σ ^ 2) - ‖Y - g‖ ^ 2 / (2 * σ ^ 2) := (rfl)

/-- The log-likelihood of the mean at an observation equal to it. -/
@[simp]
theorem gaussLogLik_self (σ : ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    gaussLogLik σ Y Y = -(n / 2 : ℝ) * log (2 * π * σ ^ 2) := by
  simp [gaussLogLik_def]

/-- The log-likelihood is larger for a mean closer to the observation. -/
theorem gaussLogLik_le_gaussLogLik (σ : ℝ) {g g' Y : EuclideanSpace ℝ (Fin n)}
    (h : ‖Y - g'‖ ≤ ‖Y - g‖) : gaussLogLik σ g Y ≤ gaussLogLik σ g' Y := by
  simp only [gaussLogLik_def]
  gcongr

/-- For `σ ≠ 0`, the law `N(g, σ² I)` of `g + σ ξ`, with `ξ` standard Gaussian, has the density
`exp (gaussLogLik σ g Y)` at `Y`. -/
theorem map_add_smul_stdGaussian_eq_withDensity_gaussLogLik {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin n)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun ξ ↦ g + σ • ξ) =
      volume.withDensity fun Y ↦ ENNReal.ofReal (exp (gaussLogLik σ g Y)) := by
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g + σ • ξ) = (· + g) ∘ (σ • ·) := by
    ext1 ξ
    exact add_comm _ _
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    Probability.map_smul_stdGaussian_eq_withDensity_norm _ hσ, Measure.map_add_right_withDensity]
  congr 1
  ext1 Y
  rw [finrank_euclideanSpace_fin, rpow_def_of_pos (by positivity), ← exp_add, gaussLogLik_def]
  congr 2
  ring

end TauCeti

/-! ### Linear models -/

namespace Submodule

open TauCeti

variable {n : ℕ}

/-- **The least-squares fit maximizes the Gaussian log-likelihood** over a linear model `S`. -/
theorem gaussLogLik_le_gaussLogLik_starProjection (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ) {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ S) (Y : EuclideanSpace ℝ (Fin n)) :
    gaussLogLik σ g Y ≤ gaussLogLik σ (S.starProjection Y) Y := by
  refine gaussLogLik_le_gaussLogLik σ ?_
  rw [S.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨g, hg⟩ : S)

/-- **Akaike's optimism identity.** Let `Y = f + σ ξ` and `Y' = f + σ ξ'` with `ξ` and `ξ'`
independent standard Gaussian vectors and `σ ≠ 0`. The log-likelihood of the least-squares fit
`P_S Y` at the observation `Y` itself exceeds its log-likelihood at the independent copy `Y'` by
the dimension of `S` in expectation. The mean `f` need not lie in `S`. -/
theorem aic_optimism (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ q, (gaussLogLik σ (S.starProjection (f + σ • q.1)) (f + σ • q.1) -
        gaussLogLik σ (S.starProjection (f + σ • q.1)) (f + σ • q.2))
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      Module.finrank ℝ S := by
  have hres := ((HasLaw.id (μ := stdGaussian _)).isCenteredWithCovariance_smul_stdGaussian
    σ).integral_norm_sub_starProjection_sq S f
  simp only [Pi.smul_apply, id_eq] at hres
  simp only [gaussLogLik_def, sub_sub_sub_cancel_left, ← sub_div]
  rw [integral_div, integral_sub (S.integrable_norm_sub_starProjection_sq_stdGaussian_prod f σ)
      ((S.integrable_norm_sub_starProjection_sq_stdGaussian f σ).comp_fst _),
    S.integral_norm_sub_starProjection_sq_stdGaussian_prod,
    integral_fun_fst fun ξ ↦ ‖f + σ • ξ - S.starProjection (f + σ • ξ)‖ ^ 2,
    hres, probReal_univ, one_smul]
  field

end Submodule

namespace TauCeti

variable {n : ℕ}

/-! ### The selectors -/

section Selectors

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **Akaike's selector**: the smallest index minimizing `‖Y - P_{S j} Y‖² / σ² + 2 dim S j` over
a finite ordered family of linear models `S j`. -/
noncomputable def aicSelector (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) : ι :=
  smallestArgmin fun j ↦ ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + 2 * Module.finrank ℝ (S j)

/-- **Schwarz's selector**: the smallest index minimizing
`‖Y - P_{S j} Y‖² / σ² + (dim S j) log n` over a finite ordered family of linear models `S j` of
`ℝⁿ`. -/
noncomputable def bicSelector (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) : ι :=
  smallestArgmin fun j ↦
    ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + Module.finrank ℝ (S j) * log n

/-- Unfolding `aicSelector`. -/
theorem aicSelector_def (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) :
    aicSelector S σ Y = smallestArgmin fun j ↦
      ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + 2 * Module.finrank ℝ (S j) := (rfl)

/-- Unfolding `bicSelector`. -/
theorem bicSelector_def (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) :
    bicSelector S σ Y = smallestArgmin fun j ↦
      ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + Module.finrank ℝ (S j) * log n := (rfl)

/-- For any penalty, minimizing the scaled residual plus the penalty is the same as minimizing
minus twice the maximized log-likelihood plus the penalty. -/
private theorem smallestArgmin_residual_add_eq (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ) (Y : EuclideanSpace ℝ (Fin n)) (p : ι → ℝ) :
    smallestArgmin (fun j ↦ ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + p j) =
      smallestArgmin fun j ↦ -2 * gaussLogLik σ ((S j).starProjection Y) Y + p j := by
  have h (j : ι) : -2 * gaussLogLik σ ((S j).starProjection Y) Y + p j =
      ‖Y - (S j).starProjection Y‖ ^ 2 / σ ^ 2 + p j + n * log (2 * π * σ ^ 2) := by
    rw [gaussLogLik_def, mul_comm 2 (σ ^ 2), ← div_div]
    ring
  refine smallestArgmin_congr fun i j ↦ ?_
  rw [h, h, add_le_add_iff_right]

/-- Akaike's selector is the smallest index minimizing minus twice the maximized log-likelihood
plus twice the dimension of the model. -/
theorem aicSelector_eq_smallestArgmin_gaussLogLik
    (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    aicSelector S σ Y = smallestArgmin fun j ↦
      -2 * gaussLogLik σ ((S j).starProjection Y) Y + 2 * Module.finrank ℝ (S j) :=
  smallestArgmin_residual_add_eq S σ Y _

/-- Schwarz's selector is the smallest index minimizing minus twice the maximized log-likelihood
plus `log n` times the dimension of the model. -/
theorem bicSelector_eq_smallestArgmin_gaussLogLik
    (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    bicSelector S σ Y = smallestArgmin fun j ↦
      -2 * gaussLogLik σ ((S j).starProjection Y) Y + Module.finrank ℝ (S j) * log n :=
  smallestArgmin_residual_add_eq S σ Y _

/-- Akaike's selector is a measurable function of the observation. -/
@[fun_prop]
theorem measurable_aicSelector [MeasurableSpace ι]
    (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ) : Measurable (aicSelector S σ) :=
  measurable_smallestArgmin fun _ _ ↦ measurableSet_le (by fun_prop) (by fun_prop)

/-- Schwarz's selector is a measurable function of the observation. -/
@[fun_prop]
theorem measurable_bicSelector [MeasurableSpace ι]
    (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (σ : ℝ) : Measurable (bicSelector S σ) :=
  measurable_smallestArgmin fun _ _ ↦ measurableSet_le (by fun_prop) (by fun_prop)

end Selectors

end TauCeti
