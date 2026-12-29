/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import TauCeti.Statistics.Semiparametric.ModelPaths
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.InnerProductSpace.Projection.Inner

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

## Main results

* `TauCeti.PathFamily.efficientInfluence_eq_of_hasDerivWithinAt` identifies the canonical
  gradient of a scalar parameter from its right derivatives along the paths.
* `MeasureTheory.Measure.efficientInfluence_eq_of_hasDerivWithinAt_tiltPath`: a real functional of
  measures whose right derivative along every bounded tilt in a direction `g` is `∫ φ g dP`, for
  some `φ ∈ L²₀(P)`, is pathwise differentiable along the bounded tilts with canonical gradient
  `φ`.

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

/-- Two pathwise derivatives of the same parameter values agree on each path's score. -/
theorem HasPathwiseDerivative.apply_score_eq [ContinuousAdd E] [T2Space E]
    {ψ₂' : Lp ℝ 2 P →L[ℝ] E} (h₁ : HasPathwiseDerivative F value ψ')
    (h₂ : HasPathwiseDerivative F value ψ₂') (i : ι) :
    ψ' (F.score i) = ψ₂' (F.score i) :=
  (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h₁.hasDerivWithinAt i) (h₂.hasDerivWithinAt i)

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
  rw [efficientInfluence_def, inner_starProjection_left_of_mem hg,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]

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
    apply eq_starProjection_of_mem_orthogonal (efficientInfluence_mem F ψ' j)
    rw [F.tangentSpace_def, Measure.mem_orthogonal_tangentSpace_iff]
    rintro g ⟨i, rfl⟩
    rw [real_inner_comm, inner_sub_left,
      ← isInfluenceFunction_iff.mp hφ i j,
      ← isInfluenceFunction_iff.mp (isInfluenceFunction_efficientInfluence F ψ') i j, sub_self]
  · intro hφ
    refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
    have hi := F.score_mem_tangentSpace i
    rw [← inner_efficientInfluence_of_mem hi j, ← hφ j,
      inner_starProjection_left_of_mem hi]

/-- Every influence function represents the derivative on the entire tangent space. -/
theorem IsInfluenceFunction.apply_eq_inner (hφ : IsInfluenceFunction F ψ' φ)
    {g : Lp ℝ 2 P} (hg : g ∈ F.tangentSpace) (j : κ) :
    ψ' g j = ⟪φ j, g⟫_ℝ := by
  rw [← inner_efficientInfluence_of_mem hg j, ← isInfluenceFunction_iff_starProjection.mp hφ j,
    inner_starProjection_left_of_mem hg]

/-- An influence function taking values in the tangent space is the canonical gradient. -/
theorem IsInfluenceFunction.eq_efficientInfluence (hφ : IsInfluenceFunction F ψ' φ)
    (hmem : ∀ j, φ j ∈ F.tangentSpace) : φ = efficientInfluence F ψ' := by
  funext j
  simpa only [starProjection_eq_self_iff.mpr (hmem j)] using
    isInfluenceFunction_iff_starProjection.mp hφ j

/-- Two pathwise derivatives of the same parameter values have the same canonical gradient. -/
theorem HasPathwiseDerivative.efficientInfluence_eq
    {value : ι → ℝ → EuclideanSpace ℝ κ}
    {ψ₂' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ} (h₁ : HasPathwiseDerivative F value ψ')
    (h₂ : HasPathwiseDerivative F value ψ₂') :
    efficientInfluence F ψ' = efficientInfluence F ψ₂' := by
  refine IsInfluenceFunction.eq_efficientInfluence ?_ (efficientInfluence_mem F ψ')
  refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
  rw [h₂.apply_score_eq h₁ i]
  exact isInfluenceFunction_iff.mp (isInfluenceFunction_efficientInfluence F ψ') i j

/-- If a tangent vector represents the right derivatives of a scalar parameter along all
paths by inner products with the scores, the parameter is pathwise differentiable and this
vector is its canonical gradient. -/
theorem PathFamily.efficientInfluence_eq_of_hasDerivWithinAt (F : PathFamily 𝓜 P ν ι)
    {value : ι → ℝ → ℝ} {φ : Lp ℝ 2 P} (hφmem : φ ∈ F.tangentSpace)
    (h : ∀ i, HasDerivWithinAt (value i) ⟪φ, F.score i⟫_ℝ (Ici 0) 0) :
    (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
      (fun i t ↦ WithLp.toLp 2 fun _ ↦ value i t) ψ') ∧
    ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ value i t) ψ' →
      efficientInfluence F ψ' 0 = φ := by
  -- the embedding `r ↦ (r)` of `ℝ` into `ℝ¹`
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hL r : L r = WithLp.toLp 2 fun _ ↦ r := by simp [L]
  let ψ₀ : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1) := L ∘L innerSL ℝ φ
  have hder : HasPathwiseDerivative F
      (fun i t ↦ WithLp.toLp 2 fun _ ↦ value i t) ψ₀ := by
    refine hasPathwiseDerivative_iff.mpr fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivWithinAt 0 (h i)
  have heff : efficientInfluence F ψ₀ = fun _ ↦ φ :=
    (IsInfluenceFunction.eq_efficientInfluence (isInfluenceFunction_iff.mpr fun _ _ ↦ by
      rw [ContinuousLinearMap.comp_apply, hL, innerSL_apply_apply, PiLp.toLp_apply])
      fun _ ↦ hφmem).symm
  refine ⟨⟨ψ₀, hder⟩, fun ψ' hψ' ↦ ?_⟩
  rw [hψ'.efficientInfluence_eq hder, heff]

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
  P.informationMatrix (efficientInfluence F ψ')

theorem efficientCovariance_def (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    efficientCovariance F ψ' = Matrix.gram ℝ (efficientInfluence F ψ') :=
  Measure.informationMatrix_def _

/-- Each covariance entry is the inner product of two coordinates of the canonical gradient. -/
@[simp]
theorem efficientCovariance_apply (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) (i j : κ) :
    efficientCovariance F ψ' i j = ⟪efficientInfluence F ψ' i, efficientInfluence F ψ' j⟫_ℝ :=
  Measure.informationMatrix_apply _ i j

/-- The efficient covariance is positive semidefinite, including for redundant coordinates. -/
theorem posSemidef_efficientCovariance (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) :
    (efficientCovariance F ψ').PosSemidef :=
  Measure.posSemidef_informationMatrix _

/-- The second-moment matrix of any influence function dominates the efficient covariance in
the Loewner order. -/
theorem posSemidef_gram_sub_efficientCovariance (hφ : IsInfluenceFunction F ψ' φ) :
    (Matrix.gram ℝ φ - efficientCovariance F ψ').PosSemidef := by
  have hproj := funext (isInfluenceFunction_iff_starProjection.mp hφ)
  rw [efficientCovariance_def, ← hproj, F.tangentSpace_def,
    ← Measure.informationMatrix_sub_efficientInformationMatrix_eq_gram P (range F.score) φ,
    ← Measure.informationMatrix_def (P := P) φ, sub_sub_cancel]
  exact Measure.posSemidef_efficientInformationMatrix _ _

/-- In a nonzero tangent space the squared norm of the `j`-th canonical-gradient coordinate is
the least upper bound of the squared coordinate derivative divided by the squared norm over all
nonzero directions in the closed tangent space. When a direction is a path score, this ratio is
the one-dimensional Cramér–Rao bound for that coordinate along the path. -/
theorem isLUB_cramerRao_efficientInfluence (F : PathFamily 𝓜 P ν ι)
    (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ κ) (j : κ) (hT : ∃ i, F.score i ≠ 0) :
    IsLUB {r | ∃ g ∈ F.tangentSpace, g ≠ 0 ∧
        r = ⟪efficientInfluence F ψ' j, g⟫_ℝ ^ 2 / ‖g‖ ^ 2}
      (‖efficientInfluence F ψ' j‖ ^ 2) := by
  let v := efficientInfluence F ψ' j
  have hupper : ∀ g : Lp ℝ 2 P, g ≠ 0 → ⟪v, g⟫_ℝ ^ 2 / ‖g‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro g hg
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_pow, ← sq_abs ⟪v, g⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have hmem : ‖v‖ ^ 2 ∈ {r | ∃ g ∈ F.tangentSpace, g ≠ 0 ∧
      r = ⟪v, g⟫_ℝ ^ 2 / ‖g‖ ^ 2} := by
    by_cases hv : v = 0
    · obtain ⟨i, hi⟩ := hT
      exact ⟨F.score i, F.score_mem_tangentSpace i, hi, by simp [hv]⟩
    · refine ⟨v, efficientInfluence_mem F ψ' j, hv, ?_⟩
      rw [real_inner_self_eq_norm_sq, pow_two (‖v‖ ^ 2), mul_div_cancel_right₀ _ (by positivity)]
  exact IsGreatest.isLUB ⟨hmem, fun _ ⟨g, _, hg, hr⟩ ↦ hr ▸ hupper g hg⟩

end TauCeti

open TauCeti Filter

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Canonical gradients along the bounded tilts.** Let `T` be a real functional of measures
and `φ ∈ L²₀(P)` for a probability measure `P`. Suppose that along every bounded tilt
`dP_t = (1 + t g) dP`, in a bounded measurable direction `g` with `|g| ≤ C` and `∫ g dP = 0`, the
value `T P_t` has right derivative `∫ φ g dP` at `t = 0`. Then the bounded tilts in all such
directions form a path family in the nonparametric model along which `T` is pathwise
differentiable, and the canonical gradient of every pathwise derivative is `φ`. -/
theorem efficientInfluence_eq_of_hasDerivWithinAt_tiltPath (P : Measure X)
    [IsProbabilityMeasure P] (T : Measure X → ℝ) {φ : Lp ℝ 2 P} (hφ : φ ∈ P.meanZeroL2 ℝ)
    (hT : ∀ (g : X → ℝ) (C : ℝ), Measurable g → (∀ x, |g x| ≤ C) → ∫ x, g x ∂P = 0 →
      HasDerivWithinAt (fun t ↦ T (tiltPath P g C t)) (∫ x, φ x * g x ∂P) (Ici 0) 0) :
    ∃ F : PathFamily univ P P
        {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ T (F.path i t)) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ T (F.path i t)) ψ' →
        efficientInfluence F ψ' 0 = φ := by
  let F := PathFamily.nonparametricTilts P
  have hφmem : φ ∈ F.tangentSpace := by
    rw [← ClosedSubmodule.mem_toSubmodule_iff,
      PathFamily.toSubmodule_tangentSpace_nonparametricTilts]
    exact hφ
  refine ⟨F, PathFamily.nonparametricTilts_path P,
    F.efficientInfluence_eq_of_hasDerivWithinAt (value := fun i t ↦ T (F.path i t)) hφmem ?_⟩
  intro i
  have hin : ⟪φ, F.score i⟫_ℝ = ∫ x, φ x * i.val.1 x ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [PathFamily.nonparametricTilts_score P i] with x hx
    rw [hx, Real.inner_apply]
  rw [hin]
  simp_rw [F, PathFamily.nonparametricTilts_path]
  exact hT i.val.1 i.val.2 i.property.1 i.property.2.1 i.property.2.2

end MeasureTheory.Measure
