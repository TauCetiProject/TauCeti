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
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Projectivization
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Smooth projective complex schemes are Kähler

Let `X` be a smooth scheme over `ℂ`, of relative dimension `m`, and `g : X ⟶ ℙⁿ_ℂ` a morphism over
`Spec ℂ`. The complex points `X(ℂ)` are a complex manifold, and `g` gives a holomorphic map from it
to the manifold `ℙ ℂ (Fin (n + 1) → ℂ)` of lines in `ℂ^{n+1}`
(`AlgebraicGeometry.Scheme.Hom.toProjectivization`). If `g` is formally unramified, for instance an
immersion, this map has injective differential, so it pulls the Fubini–Study form back to a Kähler
form on `X(ℂ)`. The metric of this form is a Kähler metric. In particular the complex points of a
projective scheme over `ℂ` that is smooth of a fixed relative dimension, which are compact
(`TauCeti.SchemePointTopology.compactSpace_of_isProjectiveOver`), carry a Kähler metric.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fubiniStudyForm`: the pullback of the Fubini–Study form to `X(ℂ)`
  along a morphism `X ⟶ ℙⁿ_ℂ`.
* `AlgebraicGeometry.Scheme.Hom.fubiniStudyMetric`: its Riemannian metric, for a formally unramified
  morphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mpullback_fubiniStudyForm`: the form is natural in `X`.
* `AlgebraicGeometry.Scheme.Hom.isKahler_fubiniStudyForm`: the form is Kähler if the morphism is
  formally unramified.
* `AlgebraicGeometry.Scheme.Hom.isKahlerMetric_fubiniStudyMetric`: the metric is Kähler.
* `AlgebraicGeometry.Scheme.Hom.fundamentalForm_fubiniStudyMetric`: its fundamental form is the
  Fubini–Study form.
* `AlgebraicGeometry.Scheme.exists_isKahlerMetric_of_isProjectiveOver`: the complex points of a
  projective scheme over `ℂ`, smooth of a fixed relative dimension, carry a Kähler metric.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Example 3.1.9
  and Corollary 3.1.11.
* The construction of the form and the proof that it is Kähler follow those of the Kähler form of
  the Grassmannian, `Equiv.pluckerKahlerForm` and `Equiv.isKahler_pluckerKahlerForm`, in
  `TauCeti/Geometry/Manifold/Grassmannian/Kahler.lean`.
-/

public section

open AlgebraicGeometry Bundle CategoryTheory Manifold

open TauCeti.SymmetricAlgebra

open scoped ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold TauCeti.PointTopology
  TauCeti.SchemePointTopology

namespace TauCeti.SchemePointTopology

variable {m n : ℕ} {X : Scheme.{0}} (g : X ⟶ Proj (homogeneousSubmodule ℂ (Fin (n + 1) → ℂ)))
  {f : X ⟶ Spec (.of ℂ)} (hg : g ≫ projToSpec ℂ _ = f) [SmoothOfRelativeDimension m f]

/-- The **Fubini–Study form** of a morphism `X ⟶ ℙⁿ_ℂ`: the pullback to the complex points of a
scheme `X`, smooth of relative dimension `m`, of the Fubini–Study form of projective space. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.fubiniStudyForm :
    SmoothTwoForm 𝓘(ℝ, Fin m → ℂ) (Points (R := ℂ) f) :=
  SmoothForm.mpullback (g.toProjectivization hg)
    ((g.contMDiff_toProjectivization_restrictScalars hg ℝ).of_le le_top)
    (ComplexProjectiveSpace.projectivizationFubiniStudyForm n)

/-- The Fubini–Study form of `X ⟶ ℙⁿ_ℂ` is the pullback of that of projective space. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.fubiniStudyForm_def :
    g.fubiniStudyForm (m := m) hg = SmoothForm.mpullback (g.toProjectivization hg)
      ((g.contMDiff_toProjectivization_restrictScalars hg ℝ).of_le le_top)
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm n) :=
  (rfl)

/-- The Fubini–Study form of `X ⟶ ℙⁿ_ℂ` is that of projective space evaluated on the images of the
tangent vectors. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.eval₂_fubiniStudyForm (x : Points (R := ℂ) f)
    (v w : TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :
    (g.fubiniStudyForm hg).eval₂ x v w =
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm n).eval₂ (g.toProjectivization hg x)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) (g.toProjectivization hg) x v)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) (g.toProjectivization hg) x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

/-- The Fubini–Study form is natural in the scheme: its pullback along the map of points of a
morphism `h : X' ⟶ X` of schemes smooth of relative dimensions `m'` and `m` is the Fubini–Study form
of the composite `h ≫ g`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.mpullback_fubiniStudyForm {m' : ℕ} {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of ℂ)} [SmoothOfRelativeDimension m' f'] (h : X' ⟶ X) (hh : h ≫ f = f') :
    SmoothForm.mpullback (map (R := ℂ) h hh)
        ((h.contMDiff_pointsMap_restrictScalars (m := m') (n := m) hh ℝ).of_le le_top)
        (g.fubiniStudyForm hg) =
      (h ≫ g).fubiniStudyForm (by rw [Category.assoc, hg, hh]) := by
  have hcomp : g.toProjectivization hg ∘ map (R := ℂ) h hh =
      (h ≫ g).toProjectivization (by rw [Category.assoc, hg, hh]) :=
    funext (g.toProjectivization_map hg h hh)
  simp only [Scheme.Hom.fubiniStudyForm_def, SmoothForm.mpullback_mpullback, hcomp]

variable [FormallyUnramified g]

/-- **The Fubini–Study form of a smooth subscheme of projective space is Kähler.** More generally
this holds for every formally unramified morphism `X ⟶ ℙⁿ_ℂ` from a scheme smooth of relative
dimension `m`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isKahler_fubiniStudyForm :
    (g.fubiniStudyForm (m := m) hg).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (Points (R := ℂ) f)) := by
  refine (ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm n)
    |>.mpullback_ofComplexManifold
      ((g.contMDiff_toProjectivization_restrictScalars hg ℝ).of_le le_top)
      ((g.contMDiff_toProjectivization hg).mdifferentiable (by simp)) fun x ↦ ?_
  have hinj := injective_mfderiv_restrictScalars ℝ
    (g.injective_mfderiv_toProjectivization (m := m) hg x)
  rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hinj

/-- The **Fubini–Study metric** of a formally unramified morphism `X ⟶ ℙⁿ_ℂ`, for instance an
immersion, from a scheme smooth of relative dimension `m`: the Riemannian metric `ω(v, i w)` of its
Fubini–Study form `ω`. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Hom.fubiniStudyMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : Points (R := ℂ) f ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :=
  (g.isKahler_fubiniStudyForm hg).compatible.metric

/-- The Fubini–Study metric of `X ⟶ ℙⁿ_ℂ` is the metric of the compatible pair formed by its
Fubini–Study form and the complex structure of `X(ℂ)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.fubiniStudyMetric_def :
    g.fubiniStudyMetric (m := m) hg = (g.isKahler_fubiniStudyForm hg).compatible.metric :=
  (rfl)

/-- The Fubini–Study metric is `ω(v, i w)` for the Fubini–Study form `ω`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.fubiniStudyMetric_inner (x : Points (R := ℂ) f)
    (v w : TangentSpace 𝓘(ℝ, Fin m → ℂ) x) :
    (g.fubiniStudyMetric hg).inner x v w = (g.fubiniStudyForm hg).eval₂ x v
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (Points (R := ℂ) f) x w) :=
  (g.isKahler_fubiniStudyForm hg).compatible.metric_inner x v w

/-- **The Fubini–Study metric of a smooth subscheme of projective space is Kähler.** -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isKahlerMetric_fubiniStudyMetric :
    IsKahlerMetric (g.fubiniStudyMetric (m := m) hg) :=
  isKahlerMetric_iff_exists_isKahler.2
    ⟨_, g.isKahler_fubiniStudyForm hg, g.fubiniStudyMetric_inner hg⟩

/-- The fundamental form of the Fubini–Study metric is the Fubini–Study form. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.fundamentalForm_fubiniStudyMetric :
    (g.fubiniStudyMetric (m := m) hg).fundamentalForm
        (g.isKahlerMetric_fubiniStudyMetric hg).inner_I_smul = g.fubiniStudyForm hg :=
  ContMDiffRiemannianMetric.fundamentalForm_eq_of_inner_eq _ _ (g.fubiniStudyMetric_inner hg)

/-- **Smooth projective complex schemes are Kähler.** The complex manifold of complex points of a
projective scheme over `ℂ`, smooth of relative dimension `m`, carries a Kähler metric. It is compact
by `TauCeti.SchemePointTopology.compactSpace_of_isProjectiveOver`. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_isKahlerMetric_of_isProjectiveOver
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [SmoothOfRelativeDimension m (X ↘ Spec (.of ℂ))] :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun x : Points (R := ℂ) (X ↘ Spec (.of ℂ)) ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) x),
      IsKahlerMetric g := by
  obtain ⟨n, j, _, _⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (R := ℂ) (X := X)
  exact ⟨_, j.isKahlerMetric_fubiniStudyMetric (by rw [← over_eq_projToSpec, comp_over])⟩

end TauCeti.SchemePointTopology
