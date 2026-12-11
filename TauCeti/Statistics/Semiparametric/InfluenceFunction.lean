/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.Semiparametric.ModelPaths
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Pathwise derivatives and efficient influence functions

For a family of paths through `P`, a pathwise derivative reads the right derivative of a
parameter along each path as a continuous linear function of that path's score. An influence
function represents that linear function by inner products on the tangent space.

The efficient influence function, or canonical gradient, is the unique such representer in the
tangent space. It depends only on the parameter values along the paths, by
`HasPathwiseDerivative.efficientInfluence_eq`. Projecting any influence function onto the tangent
space recovers it. The discarded component is orthogonal to the tangent space, which gives the
Pythagorean identity for squared norms and the Loewner lower bound on second-moment matrices.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  in particular the canonical gradient on p. 363 and Lemma 25.19 on p. 365.
-/

public section

noncomputable section

open MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] {𝓜 : Set (Measure X)} {P ν : Measure X}
  [SigmaFinite ν] {F : PathFamily 𝓜 P ν ι}

section PathwiseDerivative

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  {value : ι → ℝ → E} {ψ' : Lp ℝ 2 P →L[ℝ] E}

/-- The parameter values `value i t` have right derivative at zero along each path, given by
applying `ψ'` to that path's score. For a parameter on probability laws these values come from
evaluating the parameter at `F.path i t`. -/
def HasPathwiseDerivative (F : PathFamily 𝓜 P ν ι) (value : ι → ℝ → E)
    (ψ' : Lp ℝ 2 P →L[ℝ] E) : Prop :=
  ∀ i, HasDerivWithinAt (value i) (ψ' (F.score i)) (Ici 0) 0

theorem hasPathwiseDerivative_iff :
    HasPathwiseDerivative F value ψ' ↔
      ∀ i, HasDerivWithinAt (value i) (ψ' (F.score i)) (Ici 0) 0 :=
  (Iff.rfl)

/-- The right derivative of the parameter along a specified path. -/
theorem HasPathwiseDerivative.hasDerivWithinAt (h : HasPathwiseDerivative F value ψ') (i : ι) :
    HasDerivWithinAt (value i) (ψ' (F.score i)) (Ici 0) 0 :=
  hasPathwiseDerivative_iff.mp h i

end PathwiseDerivative

variable {κ : Type*} {ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ} {φ : κ → Lp ℝ 2 P}

/-- An influence function represents the coordinates of the derivative by inner products
against the path scores. Its coordinates may have components orthogonal to the tangent space. -/
def IsInfluenceFunction (F : PathFamily 𝓜 P ν ι) (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ)
    (φ : κ → Lp ℝ 2 P) : Prop :=
  ∀ i j, ψ' (F.score i) j = ⟪φ j, F.score i⟫_ℝ

theorem isInfluenceFunction_iff :
    IsInfluenceFunction F ψ' φ ↔ ∀ i j, ψ' (F.score i) j = ⟪φ j, F.score i⟫_ℝ :=
  (Iff.rfl)

/-- The canonical gradient is the Riesz representer of each coordinate of the derivative,
projected onto the tangent space. -/
def efficientInfluence (F : PathFamily 𝓜 P ν ι) (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ)
    (j : κ) : Lp ℝ 2 P :=
  F.tangentSpace.toSubmodule.starProjection
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm ((EuclideanSpace.proj j).comp ψ'))

theorem efficientInfluence_def (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) (j : κ) :
    efficientInfluence F ψ' j = F.tangentSpace.toSubmodule.starProjection
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm ((EuclideanSpace.proj j).comp ψ')) :=
  (rfl)

/-- The canonical gradient belongs to the tangent space coordinatewise. -/
@[simp]
theorem efficientInfluence_mem (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) (j : κ) :
    efficientInfluence F ψ' j ∈ F.tangentSpace := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, efficientInfluence_def]
  exact starProjection_apply_mem _ _

/-- The canonical gradient represents the derivative in every tangent direction. -/
theorem inner_efficientInfluence_of_mem {g : Lp ℝ 2 P} (hg : g ∈ F.tangentSpace) (j : κ) :
    ⟪efficientInfluence F ψ' j, g⟫_ℝ = ψ' g j := by
  rw [efficientInfluence_def, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr hg),
    InnerProductSpace.toDual_symm_apply]
  rfl

/-- The canonical gradient is an influence function. -/
theorem isInfluenceFunction_efficientInfluence (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    IsInfluenceFunction F ψ' (efficientInfluence F ψ') :=
  isInfluenceFunction_iff.mpr fun i j ↦ (inner_efficientInfluence_of_mem
    (F.score_mem_tangentSpace i) j).symm

/-- An influence function is characterized by its tangent-space projections. -/
theorem isInfluenceFunction_iff_starProjection :
    IsInfluenceFunction F ψ' φ ↔
      ∀ j, F.tangentSpace.toSubmodule.starProjection (φ j) = efficientInfluence F ψ' j := by
  constructor
  · intro hφ j
    apply eq_starProjection_of_mem_orthogonal
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (efficientInfluence_mem F ψ' j))
    rw [F.tangentSpace_def, Measure.mem_orthogonal_tangentSpace_iff]
    rintro g ⟨i, rfl⟩
    rw [real_inner_comm, inner_sub_left,
      ← isInfluenceFunction_iff.mp hφ i j,
      ← isInfluenceFunction_iff.mp (isInfluenceFunction_efficientInfluence F ψ') i j, sub_self]
  · intro hφ
    refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
    have hi := F.score_mem_tangentSpace i
    rw [← inner_efficientInfluence_of_mem hi j, ← hφ j, inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr hi)]

/-- Every influence function represents the derivative on the entire tangent space. -/
theorem IsInfluenceFunction.apply_eq_inner (hφ : IsInfluenceFunction F ψ' φ)
    {g : Lp ℝ 2 P} (hg : g ∈ F.tangentSpace) (j : κ) :
    ψ' g j = ⟪φ j, g⟫_ℝ := by
  rw [← inner_efficientInfluence_of_mem hg j, ← isInfluenceFunction_iff_starProjection.mp hφ j,
    inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr hg)]

/-- An influence function taking values in the tangent space is the canonical gradient. -/
theorem IsInfluenceFunction.eq_efficientInfluence (hφ : IsInfluenceFunction F ψ' φ)
    (hmem : ∀ j, φ j ∈ F.tangentSpace) : φ = efficientInfluence F ψ' := by
  funext j
  have hj := (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (hmem j)
  simpa only [starProjection_eq_self_iff.mpr hj] using
    isInfluenceFunction_iff_starProjection.mp hφ j

/-- Two pathwise derivatives of the same parameter values have the same canonical gradient. -/
theorem HasPathwiseDerivative.efficientInfluence_eq [ContinuousSMul ℝ (EuclideanSpace ℝ κ)]
    {value : ι → ℝ → EuclideanSpace ℝ κ}
    {ψ₂' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ} (h₁ : HasPathwiseDerivative F value ψ')
    (h₂ : HasPathwiseDerivative F value ψ₂') :
    efficientInfluence F ψ' = efficientInfluence F ψ₂' := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)
  have : T2Space (EuclideanSpace ℝ κ) := e.toHomeomorph.isEmbedding.t2Space
  have : ContinuousAdd (EuclideanSpace ℝ κ) :=
    e.toHomeomorph.isInducing.continuousAdd e.toLinearEquiv.toAddEquiv
  refine IsInfluenceFunction.eq_efficientInfluence ?_ (efficientInfluence_mem F ψ')
  refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
  have hscore : ψ₂' (F.score i) = ψ' (F.score i) :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h₂.hasDerivWithinAt i) (h₁.hasDerivWithinAt i)
  rw [hscore]
  exact isInfluenceFunction_iff.mp (isInfluenceFunction_efficientInfluence F ψ') i j

/-- The squared norm of any influence function coordinate decomposes into the squared norm
of the canonical gradient coordinate and that of the orthogonal residual. -/
theorem norm_sq_eq_efficientInfluence_add (hφ : IsInfluenceFunction F ψ' φ) (j : κ) :
    ‖φ j‖ ^ 2 = ‖efficientInfluence F ψ' j‖ ^ 2 + ‖φ j - efficientInfluence F ψ' j‖ ^ 2 := by
  rw [← isInfluenceFunction_iff_starProjection.mp hφ j]
  simpa only [starProjection_orthogonal_val] using
    norm_sq_eq_add_norm_sq_starProjection (φ j) F.tangentSpace.toSubmodule

/-- The efficient covariance matrix is the Gram matrix of the canonical gradient. The gradient
has mean zero since it belongs to the tangent space of probability paths. -/
def efficientCovariance (F : PathFamily 𝓜 P ν ι) (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    Matrix κ κ ℝ :=
  Matrix.gram ℝ (efficientInfluence F ψ')

theorem efficientCovariance_def (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    efficientCovariance F ψ' = Matrix.gram ℝ (efficientInfluence F ψ') :=
  (rfl)

/-- Each covariance entry is the inner product of two coordinates of the canonical gradient. -/
@[simp]
theorem efficientCovariance_apply (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) (i j : κ) :
    efficientCovariance F ψ' i j = ⟪efficientInfluence F ψ' i, efficientInfluence F ψ' j⟫_ℝ := by
  rw [efficientCovariance_def, Matrix.gram_apply]

/-- The efficient covariance is positive semidefinite, including for redundant coordinates. -/
theorem posSemidef_efficientCovariance (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    (efficientCovariance F ψ').PosSemidef := by
  rw [efficientCovariance_def]
  exact Matrix.posSemidef_gram ℝ _

/-- The second-moment matrix of any influence function dominates the efficient covariance in
the Loewner order. -/
theorem posSemidef_gram_sub_efficientCovariance (hφ : IsInfluenceFunction F ψ' φ) :
    (Matrix.gram ℝ φ - efficientCovariance F ψ').PosSemidef := by
  have hproj := funext (isInfluenceFunction_iff_starProjection.mp hφ)
  have hgram := Matrix.gram_starProjection_orthogonal_sub_of_le
    (bot_le : ⊥ ≤ F.tangentSpace.toSubmodule) φ
  simp only [bot_orthogonal_eq_top, starProjection_top, ContinuousLinearMap.id_apply,
    starProjection_bot, zero_apply, sub_zero] at hgram
  rw [efficientCovariance_def, ← hproj,
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hgram).trans (add_comm _ _))]
  exact Matrix.posSemidef_gram ℝ _

/-- In a nonzero tangent space the squared norm of the scalar canonical gradient is the least
upper bound of the squared derivative per unit squared norm over nonzero tangent directions.
This is the Cramér–Rao ratio for directions realized by one-dimensional submodels. -/
theorem isLUB_cramerRao_efficientInfluence (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hT : ∃ i, F.score i ≠ 0) :
    IsLUB {r | ∃ g ∈ F.tangentSpace.toSubmodule, g ≠ 0 ∧
        r = ⟪efficientInfluence F ψ' 0, g⟫_ℝ ^ 2 / ‖g‖ ^ 2}
      (‖efficientInfluence F ψ' 0‖ ^ 2) := by
  let v := efficientInfluence F ψ' 0
  have hupper : ∀ g : Lp ℝ 2 P, g ≠ 0 → ⟪v, g⟫_ℝ ^ 2 / ‖g‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro g hg
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_pow, ← sq_abs ⟪v, g⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have hmem : ‖v‖ ^ 2 ∈ {r | ∃ g ∈ F.tangentSpace.toSubmodule, g ≠ 0 ∧
      r = ⟪v, g⟫_ℝ ^ 2 / ‖g‖ ^ 2} := by
    by_cases hv : v = 0
    · obtain ⟨i, hi⟩ := hT
      exact ⟨F.score i, (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (F.score_mem_tangentSpace i),
        hi, by simp [hv]⟩
    · refine ⟨v, (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (efficientInfluence_mem F ψ' 0),
        hv, ?_⟩
      rw [real_inner_self_eq_norm_sq, pow_two (‖v‖ ^ 2), mul_div_cancel_right₀ _ (by positivity)]
  exact IsGreatest.isLUB ⟨hmem, fun _ ⟨g, _, hg, hr⟩ ↦ hr ▸ hupper g hg⟩

end TauCeti
