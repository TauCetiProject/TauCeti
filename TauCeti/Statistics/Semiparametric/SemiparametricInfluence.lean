/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.Gram.Distance

/-!
# The efficient influence function of a semiparametric model

In a semiparametric model the laws are indexed by a finite-dimensional parameter of interest `θ`
and a nuisance parameter. Let `ℓ j` be the ordinary scores for the coordinates of `θ`, and let `N`
be a set of nuisance scores. A path that moves `θ` with velocity `a` has a score of the form
`∑ j, a j • ℓ j + g` with `g` in the nuisance tangent space. Write `J` for the efficient
information matrix `MeasureTheory.Measure.efficientInformationMatrix P N ℓ` and `s j` for the
efficient score `MeasureTheory.Measure.efficientScore P N (ℓ j)`.

If `J` is positive definite, then the functions `∑ l, J⁻¹ j l • s l` recover the velocity `a` from
the score: they are orthogonal to the nuisance tangent space and biorthogonal to the family `ℓ`.
So they form an influence function for `θ`. If moreover the efficient scores lie in the tangent
space of the paths, they form the efficient influence function, whose covariance matrix is `J⁻¹`.
That last condition holds when the tangent space contains the scores `ℓ j` and the set `N`.

The results do not require the index set of the parameter to be nonempty, nor the paths to exhaust
the directions `a`. The parameter enters only through its values along the paths, of which only the
right derivative at zero is used.

## Main results

* `MeasureTheory.Measure.inner_sum_inv_smul_efficientScore`: the inner product of
  `∑ l, J⁻¹ j l • s l` and `∑ l, a l • ℓ l + g` is `a j`.
* `TauCeti.HasPathwiseDerivative.isInfluenceFunction_sum_inv_smul_efficientScore`:
  `J⁻¹ s` is an influence function for every pathwise derivative of the parameter.
* `TauCeti.HasPathwiseDerivative.efficientInfluence_eq_sum_inv_smul_efficientScore` and
  `TauCeti.HasPathwiseDerivative.efficientCovariance_eq_inv_efficientInformationMatrix`:
  the efficient influence function is `J⁻¹ s`, and the efficient covariance matrix is `J⁻¹`.
* `TauCeti.exists_hasPathwiseDerivative_semiparametric`: the parameter is pathwise differentiable,
  with an explicit derivative.
* `TauCeti.efficientInfluence_semiparametric`: the last statements combined, when the tangent space
  of the paths contains the scores `ℓ j` and the nuisance scores.
* `TauCeti.HasPathwiseDerivative.efficientInfluence_parametric`: with no nuisance scores, the
  efficient influence function is the parametric `I⁻¹ ℓ`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.4,
  Lemma 25.25, p. 369.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace MeasureTheory.Measure

variable {X κ : Type*} [MeasurableSpace X] {P : Measure X} [Fintype κ] [DecidableEq κ]
  {N : Set (Lp ℝ 2 P)} {ℓ : κ → Lp ℝ 2 P}

/-- If the efficient information matrix `J` is positive definite, then the inner product of
`∑ l, J⁻¹ j l • s l`, where `s l` is the efficient score of `ℓ l`, with a score
`∑ l, a l • ℓ l + g` is the coefficient `a j`, for every `g` in the nuisance tangent space. -/
theorem inner_sum_inv_smul_efficientScore (hI : (efficientInformationMatrix P N ℓ).PosDef)
    (a : κ → ℝ) {g : Lp ℝ 2 P} (hg : g ∈ tangentSpace P N) (j : κ) :
    ⟪∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l),
      ∑ l, a l • ℓ l + g⟫_ℝ = a j := by
  have hsymm (l : κ) : (efficientInformationMatrix P N ℓ)⁻¹ j l =
      (efficientInformationMatrix P N ℓ)⁻¹ l j :=
    hI.isHermitian.inv.isSymm.apply l j
  have horth : ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l) ∈
      (tangentSpace P N).toSubmoduleᗮ :=
    sum_mem fun l _ ↦ Submodule.smul_mem _ _ (efficientScore_mem_orthogonal N (ℓ l))
  -- Against a vector orthogonal to the nuisance tangent space, `ℓ l` may be replaced by `s l`.
  have hℓ (l : κ) :
      ⟪∑ m, (efficientInformationMatrix P N ℓ)⁻¹ j m • efficientScore P N (ℓ m), ℓ l⟫_ℝ =
        if l = j then 1 else 0 := by
    rw [← Submodule.starProjection_eq_self_iff.mpr horth,
      Submodule.inner_starProjection_left_eq_right, ← efficientScore_def]
    simp_rw [hsymm, efficientInformationMatrix_def]
    exact ((posDef_efficientInformationMatrix_iff N ℓ).mp hI).sum_smul_gram_inv_inner j l
  rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hg horth, add_zero, inner_sum]
  simp_rw [real_inner_smul_right, hℓ]
  simp

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X ι κ : Type*} [MeasurableSpace X] {𝓜 : Set (Measure X)} {P ν : Measure X}
  [SigmaFinite ν] {F : PathFamily 𝓜 P ν ι} [Fintype κ] [DecidableEq κ]
  {value : ι → ℝ → EuclideanSpace ℝ κ} {ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ}
  {ℓ : κ → Lp ℝ 2 P} {N : Set (Lp ℝ 2 P)} {dir : ι → EuclideanSpace ℝ κ} {nuis : ι → Lp ℝ 2 P}

/-- Suppose that each path `i` has score `∑ j, dir i j • ℓ j + nuis i`, with `nuis i` in the
nuisance tangent space, and moves the parameter with velocity `dir i` at zero. If the efficient
information matrix `J` is positive definite, then `J⁻¹ s`, with `s` the family of efficient
scores, is an influence function of the parameter. -/
theorem HasPathwiseDerivative.isInfluenceFunction_sum_inv_smul_efficientScore
    (h : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hnuis : ∀ i, nuis i ∈ P.tangentSpace N)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j + nuis i)
    (hI : (efficientInformationMatrix P N ℓ).PosDef) :
    IsInfluenceFunction F ψ'
      fun j ↦ ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l) := by
  refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
  rw [(uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.hasDerivWithinAt i) (hvalue i), hscore i,
    inner_sum_inv_smul_efficientScore hI _ (hnuis i)]

/-- **Efficient influence function of a semiparametric model.** Suppose that each path `i` has
score `∑ j, dir i j • ℓ j + nuis i`, with `nuis i` in the nuisance tangent space, and moves the
parameter with velocity `dir i` at zero. If the efficient information matrix `J` is positive
definite and the efficient scores `s l` lie in the tangent space of the paths, then the efficient
influence function of the parameter is `J⁻¹ s`. -/
theorem HasPathwiseDerivative.efficientInfluence_eq_sum_inv_smul_efficientScore
    (h : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hnuis : ∀ i, nuis i ∈ P.tangentSpace N)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j + nuis i)
    (hI : (efficientInformationMatrix P N ℓ).PosDef)
    (hmem : ∀ l, efficientScore P N (ℓ l) ∈ F.tangentSpace) :
    efficientInfluence F ψ' =
      fun j ↦ ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l) :=
  ((h.isInfluenceFunction_sum_inv_smul_efficientScore hvalue hnuis hscore
    hI).eq_efficientInfluence fun _ ↦ sum_mem fun l _ ↦
      F.tangentSpace.toSubmodule.smul_mem _ (hmem l)).symm

/-- Under the hypotheses of
`TauCeti.HasPathwiseDerivative.efficientInfluence_eq_sum_inv_smul_efficientScore`, the efficient
covariance matrix of the parameter is the inverse of the efficient information matrix. -/
theorem HasPathwiseDerivative.efficientCovariance_eq_inv_efficientInformationMatrix
    (h : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hnuis : ∀ i, nuis i ∈ P.tangentSpace N)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j + nuis i)
    (hI : (efficientInformationMatrix P N ℓ).PosDef)
    (hmem : ∀ l, efficientScore P N (ℓ l) ∈ F.tangentSpace) :
    efficientCovariance F ψ' = (efficientInformationMatrix P N ℓ)⁻¹ := by
  rw [efficientCovariance_def, h.efficientInfluence_eq_sum_inv_smul_efficientScore hvalue hnuis
    hscore hI hmem, Matrix.gram_sum_smul, ← efficientInformationMatrix_def]
  have hmap : ((efficientInformationMatrix P N ℓ)⁻¹).map (starRingEnd ℝ) =
      (efficientInformationMatrix P N ℓ)⁻¹ := by
    ext; simp
  rw [hI.isHermitian.inv.isSymm.eq, hmap,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit), one_mul]

/-- Suppose that each path `i` has score `∑ j, dir i j • ℓ j + nuis i`, with `nuis i` in the
nuisance tangent space, and moves the parameter with velocity `dir i` at zero. If the efficient
information matrix `J` is positive definite, then the parameter is pathwise differentiable, with the
derivative sending `h` to `J⁻¹ (⟪s l, h⟫)_l`, where `s l` is the efficient score of `ℓ l`. -/
theorem exists_hasPathwiseDerivative_semiparametric
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hnuis : ∀ i, nuis i ∈ P.tangentSpace N)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j + nuis i)
    (hI : (efficientInformationMatrix P N ℓ).PosDef) :
    ∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ, HasPathwiseDerivative F value ψ' ∧
      ∀ h j, ψ' h j = ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l *
        ⟪efficientScore P N (ℓ l), h⟫_ℝ := by
  let φ : κ → Lp ℝ 2 P := fun j ↦
    ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l)
  have hφ (i : ι) (j : κ) : ⟪φ j, F.score i⟫_ℝ = dir i j := by
    rw [hscore i]
    exact inner_sum_inv_smul_efficientScore hI (dir i) (hnuis i) j
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j ↦ innerSL ℝ (φ j), hasPathwiseDerivative_iff.mpr fun i ↦ ?_,
    fun h j ↦ ?_⟩
  · convert hvalue i using 1
    ext j
    simp [hφ]
  · simp [φ]

/-- **Efficient influence function of a semiparametric model** (van der Vaart, Lemma 25.25).
Suppose that each path `i` has score `∑ j, dir i j • ℓ j + nuis i`, with `nuis i` in the nuisance
tangent space, and moves the parameter with velocity `dir i` at zero. Suppose also that the tangent
space of the paths contains the scores `ℓ j` and the nuisance scores `N`, and that the efficient
information matrix `J` is positive definite. Then the parameter is pathwise differentiable, with
efficient influence function `J⁻¹ s`, where `s` is the family of efficient scores. -/
theorem efficientInfluence_semiparametric (F : PathFamily 𝓜 P ν ι)
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hnuis : ∀ i, nuis i ∈ P.tangentSpace N)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j + nuis i)
    (hT : P.tangentSpace (range ℓ ∪ N) ≤ F.tangentSpace)
    (hI : (efficientInformationMatrix P N ℓ).PosDef) :
    ∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ, HasPathwiseDerivative F value ψ' ∧
      ∀ j, efficientInfluence F ψ' j =
        ∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l) := by
  obtain ⟨hℓ, hN⟩ := union_subset_iff.mp (tangentSpace_le_iff.mp hT)
  obtain ⟨ψ', h, -⟩ := exists_hasPathwiseDerivative_semiparametric hvalue hnuis hscore hI
  exact ⟨ψ', h, congr_fun (h.efficientInfluence_eq_sum_inv_smul_efficientScore hvalue hnuis hscore
    hI fun l ↦ efficientScore_mem hN (hℓ (mem_range_self l)))⟩

/-- **Parametric efficient influence function.** With no nuisance scores, suppose that each path `i`
has score `∑ j, dir i j • ℓ j` and moves the parameter with velocity `dir i` at zero. If the
tangent space of the paths contains the scores `ℓ j` and the information matrix `I` is positive
definite, then the efficient influence function of every pathwise derivative is `I⁻¹ ℓ`. -/
theorem HasPathwiseDerivative.efficientInfluence_parametric (h : HasPathwiseDerivative F value ψ')
    (hvalue : ∀ i, HasDerivWithinAt (value i) (dir i) (Ici 0) 0)
    (hscore : ∀ i, F.score i = ∑ j, dir i j • ℓ j) (hmem : ∀ l, ℓ l ∈ F.tangentSpace)
    (hI : (informationMatrix P ℓ).PosDef) :
    efficientInfluence F ψ' = fun j ↦ ∑ l, (informationMatrix P ℓ)⁻¹ j l • ℓ l := by
  rw [← efficientInformationMatrix_empty] at hI ⊢
  rw [h.efficientInfluence_eq_sum_inv_smul_efficientScore (N := ∅) (nuis := 0) hvalue
    (fun _ ↦ zero_mem _) (by simpa using hscore) hI (by simpa using hmem)]
  simp

end TauCeti
