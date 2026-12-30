/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Projectivization
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Smooth projective complex schemes are Kähler

Let `X` be a smooth scheme over `ℂ`, of relative dimension `m`, and `g : X ⟶ ℙⁿ_ℂ` a morphism over
`Spec ℂ`. The complex points `X(ℂ)` are a complex manifold, and `g` gives a holomorphic map from it
to the manifold `ℙ ℂ (Fin (n + 1) → ℂ)` of lines in `ℂ^{n+1}`
(`TauCeti.SchemePointTopology.toProjectivization`). If `g` is formally unramified, for instance an
immersion, this map has injective differential, so it pulls the Fubini–Study form back to a Kähler
form on `X(ℂ)`. The metric of this form is a Kähler metric. In particular the complex points of a
smooth projective scheme over `ℂ`, which are compact
(`TauCeti.SchemePointTopology.compactSpace_of_isProjectiveOver`), carry a Kähler metric.

## Main definitions

* `TauCeti.SchemePointTopology.fubiniStudyForm`: the pullback of the Fubini–Study form to `X(ℂ)`
  along a morphism `X ⟶ ℙⁿ_ℂ`.
* `TauCeti.SchemePointTopology.fubiniStudyMetric`: its Riemannian metric, for a formally unramified
  morphism.

## Main results

* `TauCeti.SchemePointTopology.isKahler_fubiniStudyForm`: the form is Kähler if the morphism is
  formally unramified.
* `TauCeti.SchemePointTopology.isKahlerMetric_fubiniStudyMetric`: the metric is Kähler.
* `TauCeti.SchemePointTopology.exists_isKahlerMetric_of_isProjectiveOver`: the complex points of a
  smooth projective scheme over `ℂ` carry a Kähler metric.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Example 3.1.9
  and Corollary 3.1.11.
-/

public section

open AlgebraicGeometry Bundle CategoryTheory Manifold

open TauCeti.SymmetricAlgebra

open scoped ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold TauCeti.PointTopology
  TauCeti.SchemePointTopology

namespace TauCeti.SchemePointTopology

variable {m n : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} [SmoothOfRelativeDimension m f]
  (g : X ⟶ Proj (homogeneousSubmodule ℂ (Fin (n + 1) → ℂ))) (hg : g ≫ projToSpec ℂ _ = f)

/-- The map from the complex points of a smooth scheme to the space of lines given by a morphism to
projective space is smooth for the underlying real manifolds. -/
theorem contMDiff_toProjectivization_real :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (toProjectivization g hg) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((contMDiff_toProjectivization (m := m) g hg).of_le le_top).restrictScalars ℝ

/-- The **Fubini–Study form** of a morphism `X ⟶ ℙⁿ_ℂ`: the pullback to the complex points of a
smooth scheme `X` of the Fubini–Study form of projective space. -/
noncomputable def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin m → ℂ) (Points (R := ℂ) f) :=
  SmoothForm.mpullback (toProjectivization g hg) (contMDiff_toProjectivization_real g hg)
    (ComplexProjectiveSpace.projectivizationFubiniStudyForm n)

/-- The Fubini–Study form of `X ⟶ ℙⁿ_ℂ` is the pullback of that of projective space. -/
theorem fubiniStudyForm_def :
    fubiniStudyForm (m := m) g hg = SmoothForm.mpullback (toProjectivization g hg)
      (contMDiff_toProjectivization_real g hg)
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm n) :=
  (rfl)

/-- The Fubini–Study form of `X ⟶ ℙⁿ_ℂ` is that of projective space evaluated on the images of the
tangent vectors. -/
theorem eval₂_fubiniStudyForm (x : Points (R := ℂ) f) (v w : TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :
    (fubiniStudyForm g hg).eval₂ x v w =
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm n).eval₂ (toProjectivization g hg x)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) (toProjectivization g hg) x v)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) (toProjectivization g hg) x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

variable [FormallyUnramified g]

/-- **The Fubini–Study form of a smooth subscheme of projective space is Kähler.** More generally
this holds for every formally unramified morphism `X ⟶ ℙⁿ_ℂ` from a smooth scheme. -/
theorem isKahler_fubiniStudyForm :
    (fubiniStudyForm (m := m) g hg).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (Points (R := ℂ) f)) := by
  refine (ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm n)
    |>.mpullback_ofComplexManifold (contMDiff_toProjectivization_real g hg)
      ((contMDiff_toProjectivization g hg).mdifferentiable (by simp)) fun x ↦ ?_
  have hinj := injective_mfderiv_restrictScalars ℝ
    (injective_mfderiv_toProjectivization (m := m) g hg x)
  rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hinj

/-- The **Fubini–Study metric** of a formally unramified morphism `X ⟶ ℙⁿ_ℂ` from a smooth scheme,
for instance an immersion: the Riemannian metric `ω(v, i w)` of its Fubini–Study form `ω`. -/
noncomputable def fubiniStudyMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : Points (R := ℂ) f ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :=
  (isKahler_fubiniStudyForm g hg).compatible.metric

/-- The Fubini–Study metric is `ω(v, i w)` for the Fubini–Study form `ω`. -/
@[simp]
theorem fubiniStudyMetric_inner (x : Points (R := ℂ) f) (v w : TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :
    (fubiniStudyMetric g hg).inner x v w = (fubiniStudyForm g hg).eval₂ x v
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (Points (R := ℂ) f) x w) :=
  (isKahler_fubiniStudyForm g hg).compatible.metric_inner x v w

/-- **The Fubini–Study metric of a smooth subscheme of projective space is Kähler.** -/
theorem isKahlerMetric_fubiniStudyMetric : IsKahlerMetric (fubiniStudyMetric (m := m) g hg) :=
  isKahlerMetric_iff_exists_isKahler.2
    ⟨_, isKahler_fubiniStudyForm g hg, fubiniStudyMetric_inner g hg⟩

/-- **Smooth projective complex schemes are Kähler.** The complex manifold of complex points of a
smooth projective scheme over `ℂ` carries a Kähler metric. It is compact by
`TauCeti.SchemePointTopology.compactSpace_of_isProjectiveOver`. -/
theorem exists_isKahlerMetric_of_isProjectiveOver (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] [SmoothOfRelativeDimension m (X ↘ Spec (.of ℂ))] :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : Points (R := ℂ) (X ↘ Spec (.of ℂ)) ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x),
      IsKahlerMetric g := by
  obtain ⟨n, j, _, _⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (R := ℂ) (X := X)
  exact ⟨_, isKahlerMetric_fubiniStudyMetric j (by rw [← over_eq_projToSpec, comp_over])⟩

end TauCeti.SchemePointTopology
