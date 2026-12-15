/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The efficient influence function of a Euclidean parameter

In a semiparametric model the law depends on a Euclidean parameter `θ ∈ ℝᵏ` and on a nuisance
part. Along a path that moves the parameter in direction `a`, the score is
`∑ j, a j • ℓ j + g`, with `ℓ = (ℓ₁, …, ℓₖ)` the scores for `θ` and `g` in the nuisance tangent
space spanned by a set `N`. The efficient scores `ℓ_eff j = efficientScore P N (ℓ j)` are the
residuals of the `ℓ j` after projection onto the nuisance tangent space, and their Gram matrix is
the efficient information matrix `I_eff = efficientInformationMatrix P N ℓ`.

If `I_eff` is positive definite, then the parameter is pathwise differentiable along such a
family of paths, with derivative `h ↦ I_eff⁻¹ (⟪ℓ_eff j, h⟫)_j`. If moreover the scores `ℓ j`
and the nuisance scores lie in the tangent space of the family, then the efficient influence
function is `I_eff⁻¹ ℓ_eff` and the efficient covariance is `I_eff⁻¹`. With no nuisance scores
this is the parametric efficient influence function `I⁻¹ ℓ`.

The parameter values along the paths are only required to have the right derivative `a` at `0`,
which covers the straight lines `t ↦ θ + t a`.

## Main results

* `TauCeti.hasPathwiseDerivative_semiparametric`: the parameter is pathwise differentiable, with
  an explicit derivative.
* `TauCeti.efficientInfluence_semiparametric`: the efficient influence function is
  `I_eff⁻¹ ℓ_eff`.
* `TauCeti.efficientCovariance_semiparametric`: the efficient covariance is `I_eff⁻¹`.
* `TauCeti.efficientInfluence_parametric`: with no nuisance scores, the efficient influence
  function is `I⁻¹ ℓ`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 25.25,
  p. 369.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {X ι κ : Type*} [MeasurableSpace X] {𝓜 : Set (Measure X)} {P ν : Measure X}
  [SigmaFinite ν] {F : PathFamily 𝓜 P ν ι} [Fintype κ] [DecidableEq κ]
  {N : Set (Lp ℝ 2 P)} {ℓ : κ → Lp ℝ 2 P} {value : ι → ℝ → EuclideanSpace ℝ κ}
  {dir : ι → EuclideanSpace ℝ κ}

/-- The combination `∑ l, I_eff⁻¹ j l • ℓ_eff l` recovers the `j`-th coefficient of a score
`∑ i, a i • ℓ i + g` with `g` in the nuisance tangent space. -/
private theorem inner_sum_inv_smul_efficientScore
    (hI : (P.efficientInformationMatrix N ℓ).PosDef) (a : κ → ℝ) {g : Lp ℝ 2 P}
    (hg : g ∈ P.tangentSpace N) (j : κ) :
    ⟪∑ l, (P.efficientInformationMatrix N ℓ)⁻¹ j l • P.efficientScore N (ℓ l),
      ∑ i, a i • ℓ i + g⟫_ℝ = a j := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit
  simp_rw [sum_inner, real_inner_smul_left,
    Measure.inner_efficientScore_sum_smul_add N ℓ a hg, ← Matrix.mulVec_apply_eq_sum]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Along paths whose parameter values move in direction `dir i` and whose scores are
`∑ j, dir i j • ℓ j` plus an element of the nuisance tangent space, the parameter is pathwise
differentiable when the efficient information matrix `I_eff` is positive definite. The
derivative sends `h` to `I_eff⁻¹ (⟪ℓ_eff l, h⟫)_l`, where `ℓ_eff l` is the efficient score of
`ℓ l`. -/
theorem hasPathwiseDerivative_semiparametric
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hscore : ∀ i, F.score i - ∑ j, dir i j • ℓ j ∈ P.tangentSpace N)
    (hI : (P.efficientInformationMatrix N ℓ).PosDef) :
    ∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ, HasPathwiseDerivative F value ψ' ∧
      ∀ h j, ψ' h j = ∑ l, (P.efficientInformationMatrix N ℓ)⁻¹ j l *
        ⟪P.efficientScore N (ℓ l), h⟫_ℝ := by
  let φ : κ → Lp ℝ 2 P := fun j ↦
    ∑ l, (P.efficientInformationMatrix N ℓ)⁻¹ j l • P.efficientScore N (ℓ l)
  let ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ :=
    (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun j ↦ innerSL ℝ (φ j)
  have hψ' (h : Lp ℝ 2 P) (j : κ) : ψ' h j = ⟪φ j, h⟫_ℝ := by simp [ψ']
  refine ⟨ψ', hasPathwiseDerivative_iff.mpr fun i ↦ ?_, fun h j ↦ ?_⟩
  · convert hvalue i using 1
    ext j
    have hs := inner_sum_inv_smul_efficientScore hI (dir i) (hscore i) j
    rwa [add_sub_cancel, ← hψ'] at hs
  · rw [hψ']
    simp [φ, sum_inner, real_inner_smul_left]

/-- In the setting of `TauCeti.hasPathwiseDerivative_semiparametric`, if moreover the scores
`ℓ j` and the nuisance scores lie in the tangent space of the family, then the efficient influence
function of every pathwise derivative is `I_eff⁻¹ ℓ_eff`: its `j`-th coordinate is
`∑ l, I_eff⁻¹ j l • ℓ_eff l`. -/
theorem efficientInfluence_semiparametric {ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ}
    (hψ : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hscore : ∀ i, F.score i - ∑ j, dir i j • ℓ j ∈ P.tangentSpace N)
    (htan : P.tangentSpace (range ℓ ∪ N) ≤ F.tangentSpace)
    (hI : (P.efficientInformationMatrix N ℓ).PosDef) :
    efficientInfluence F ψ' = fun j ↦
      ∑ l, (P.efficientInformationMatrix N ℓ)⁻¹ j l • P.efficientScore N (ℓ l) := by
  refine (IsInfluenceFunction.eq_efficientInfluence ?_ fun j ↦ ?_).symm
  · refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
    have hd : ψ' (F.score i) = dir i :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hψ.hasDerivWithinAt i) (hvalue i)
    have hs := inner_sum_inv_smul_efficientScore hI (dir i) (hscore i) j
    rw [add_sub_cancel] at hs
    rw [hd, hs]
  · refine sum_mem fun l _ ↦ Submodule.smul_mem _ _ (htan ?_)
    exact Measure.efficientScore_mem_tangentSpace_union N (mem_range_self l)

/-- In the setting of `TauCeti.efficientInfluence_semiparametric`, the efficient covariance is the
inverse `I_eff⁻¹` of the efficient information matrix. -/
theorem efficientCovariance_semiparametric {ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ}
    (hψ : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hscore : ∀ i, F.score i - ∑ j, dir i j • ℓ j ∈ P.tangentSpace N)
    (htan : P.tangentSpace (range ℓ ∪ N) ≤ F.tangentSpace)
    (hI : (P.efficientInformationMatrix N ℓ).PosDef) :
    efficientCovariance F ψ' = (P.efficientInformationMatrix N ℓ)⁻¹ := by
  ext i j
  rw [efficientCovariance_apply, efficientInfluence_semiparametric hψ hvalue hscore htan hI]
  -- Each efficient score is a score `∑ m, a m • ℓ m + g` with `a = Pi.single l 1` and `g` in
  -- the nuisance tangent space, so it pairs with `I_eff⁻¹ ℓ_eff` coordinatewise as a Kronecker
  -- delta.
  have hδ (m : κ) : ⟪∑ l, (P.efficientInformationMatrix N ℓ)⁻¹ i l • P.efficientScore N (ℓ l),
      P.efficientScore N (ℓ m)⟫_ℝ = (Pi.single m 1 : κ → ℝ) i := by
    have hl : P.efficientScore N (ℓ m) = ∑ l, (Pi.single m 1 : κ → ℝ) l • ℓ l +
        -(P.tangentSpace N).toSubmodule.starProjection (ℓ m) := by
      simp [Measure.efficientScore_eq_sub_starProjection, Pi.single_apply, sub_eq_add_neg]
    rw [hl]
    exact inner_sum_inv_smul_efficientScore hI _ ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp
      (Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _))) i
  simp_rw [inner_sum, real_inner_smul_right, hδ]
  simp [Pi.single_apply, ← hI.inv.isHermitian.apply i j]

/-- With no nuisance scores, along paths with scores `∑ j, dir i j • ℓ j` whose tangent space
contains every `ℓ j`, and with positive definite information matrix `I`, the efficient influence
function of every pathwise derivative is the parametric `I⁻¹ ℓ`. -/
theorem efficientInfluence_parametric {ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ}
    (hψ : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j)
    (htan : P.tangentSpace (range ℓ) ≤ F.tangentSpace)
    (hI : (P.informationMatrix ℓ).PosDef) :
    efficientInfluence F ψ' = fun j ↦ ∑ l, (P.informationMatrix ℓ)⁻¹ j l • ℓ l := by
  rw [← Measure.efficientInformationMatrix_empty] at hI ⊢
  rw [efficientInfluence_semiparametric (N := ∅) hψ hvalue (by simp [hscore])
    (by rwa [union_empty]) hI]
  simp

end TauCeti
