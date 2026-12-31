/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Projectivization
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.ProjectiveMap
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Smooth

/-!
# The manifold of points of projective space and the projectivization

Let `K` be a complete nontrivially normed field, such as `ℂ`. The `K`-points of the scheme
`ℙⁿ_K = Proj (Sym_K K^{n+1})` are an analytic manifold because the scheme is smooth
(`TauCeti.SchemePointTopology.instChartedSpacePoints`), and the space `ℙ K (Fin (n + 1) → K)` of
lines in `K^{n+1}` is one with its standard affine charts (`Projectivization.instChartedSpace`).
This file proves that the bijection `TauCeti.SchemePointTopology.projectivizationEquivPoints` given
by homogeneous coordinates is an analytic diffeomorphism, over `ℂ` a biholomorphism. Its inverse,
followed by the inverse of `TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`, is a
biholomorphism of `ℙⁿ_ℂ(ℂ)` with `ℂℙⁿ` as a quotient of the sphere.

The map from lines to points is analytic because homogeneous polynomials are analytic functions of
the coordinate vector. Its inverse is analytic because, on the points of the standard chart
`D₊(X_k)`, it is given by the regular functions `X_j / X_k`.

Consequently a morphism `g : X ⟶ ℙⁿ_K` from a scheme smooth of relative dimension `m` over `K`, for
a fixed `m`, gives an analytic map `X(K) → ℙ K (Fin (n + 1) → K)`,
`AlgebraicGeometry.Scheme.Hom.toProjectivization`. If `g` is formally unramified, for instance an
immersion, this map has injective differential. If `g` is an immersion and `K` has characteristic
zero it is an analytic embedding, and its image, if `X(K)` is nonempty, is an analytic submanifold
of projective space, a complex submanifold over `ℂ`. If `g` is a closed immersion the image is
closed (`AlgebraicGeometry.Scheme.Hom.isClosedEmbedding_toProjectivization`).

## Main definitions

* `TauCeti.SchemePointTopology.projectivizationDiffeomorphPoints`: the analytic diffeomorphism of
  `ℙ K (Fin (n + 1) → K)` with the `K`-points of `ℙⁿ_K`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.contMDiff_toProjectivization`,
  `AlgebraicGeometry.Scheme.Hom.contMDiff_toProjectivization_real`: the map to projective space of a
  morphism from a scheme smooth of relative dimension `m` is analytic, and for `K = ℂ` also for the
  underlying real manifolds.
* `AlgebraicGeometry.Scheme.Hom.injective_mfderiv_toProjectivization`: that of a formally unramified
  morphism from such a scheme has injective differential.
* `AlgebraicGeometry.Scheme.Hom.isSmoothEmbedding_toProjectivization`: that of an immersion of such
  a scheme is, in characteristic zero, an analytic embedding.
* `AlgebraicGeometry.Scheme.Hom.isMAnalyticSubmanifold_range_toProjectivization`: in characteristic
  zero the points of a subscheme of projective space smooth of relative dimension `m`, if there are
  any, are an analytic submanifold.

## References

* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §§1–3.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Manifold

open TauCeti.SymmetricAlgebra

open scoped ContDiff LinearAlgebra.Projectivization TauCeti.PointTopology
  TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

section Diffeomorph

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

/-- The map from lines in `K^{n+1}` to `K`-points of `ℙⁿ_K` is analytic. -/
theorem contMDiff_projectivizationEquivPoints :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω (projectivizationEquivPoints K (Fin (n + 1))) := by
  intro x
  obtain ⟨F, hF, hFx⟩ := Projectivization.exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_id (I := 𝓘(K, Fin n → K)) (n := ω) (x := x))
  rw [contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm]
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hF
  refine hF.analyticAt.isAnalyticFamilyAt_of_eventually_eq_projPoint ?_
  have hc := continuousAt_extChartAt_symm (I := 𝓘(K, Fin n → K)) x
  rw [ContinuousAt, extChartAt_to_inv] at hc
  filter_upwards [hc.eventually hFx] with z ⟨hz, h⟩
  exact ⟨hz, (congrArg _ h).trans (projectivizationEquivPoints_mk _ hz)⟩

/-- The map from `K`-points of `ℙⁿ_K` to lines in `K^{n+1}` is analytic. -/
theorem contMDiff_projectivizationEquivPoints_symm :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (projectivizationEquivPoints K (Fin (n + 1))).symm := by
  intro x
  obtain ⟨v, hv, k, hk, rfl⟩ := exists_projPoint_eq x
  let A := Away (homogeneousSubmodule K (Fin (n + 1) → K)) (projCoord K k)
  let i := Proj.awayι (homogeneousSubmodule K (Fin (n + 1) → K)) (projCoord K k) (projCoord_mem k)
    one_pos
  have hi : i ≫ projToSpec K (Fin (n + 1) → K) = Spec.algebraMap K A :=
    awayι_projCoord_projToSpec k
  have : SmoothOfRelativeDimension n (Spec.algebraMap K A) := by
    have h : SmoothOfRelativeDimension (0 + n) (i ≫ projToSpec K (Fin (n + 1) → K)) :=
      inferInstance
    rwa [zero_add, hi] at h
  -- the chart `D₊(X_k)` is a local diffeomorphism on points
  have hloc := isLocalDiffeomorph_map_of_etale (K := K) (n := n) i hi
  rw [projPoint_eq_chartPoint (hk.trans_ne one_ne_zero),
    chartPoint_eq_map_comp_homEquivAlgHom_symm, Function.comp_apply,
    ← (hloc _).contMDiffAt_comp_iff le_rfl]
  -- and there the inverse is given by the homogeneous coordinates `X_j / X_k`
  refine Projectivization.contMDiffAt_of_eventually_eq_mk (contMDiffAt_pi_module_iff.2 fun j ↦
    (contMDiff_homEquivAlgHom_apply (Away.mk _ (projCoord_mem k) 1 (projCoord K j)
      (by simpa using projCoord_mem j))).contMDiffAt) (.of_forall fun y ↦ ?_)
  obtain ⟨b, rfl⟩ := Spec.homEquivAlgHom.symm.surjective y
  have h := projectivizationEquivPoints_symm_chartPoint k b
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm] at h
  simpa only [Equiv.apply_symm_apply, Function.comp_apply] using
    ⟨b.fun_apply_awayMk_projCoord_ne_zero, h⟩

variable (K n) in
/-- **The points of projective space are the projectivization.** Over a complete nontrivially normed
field `K`, homogeneous coordinates are an analytic diffeomorphism of the manifold
`ℙ K (Fin (n + 1) → K)` of lines in `K^{n+1}` with the manifold of `K`-points of the scheme
`ℙⁿ_K = Proj (Sym_K K^{n+1})`. For `K = ℂ` it is a biholomorphism. -/
noncomputable def projectivizationDiffeomorphPoints :
    ℙ K (Fin (n + 1) → K) ≃ₘ^ω⟮𝓘(K, Fin n → K), 𝓘(K, Fin n → K)⟯
      Points (R := K) (projToSpec K (Fin (n + 1) → K)) where
  toEquiv := projectivizationEquivPoints K (Fin (n + 1))
  contMDiff_toFun := contMDiff_projectivizationEquivPoints
  contMDiff_invFun := contMDiff_projectivizationEquivPoints_symm

/-- The bijection underlying `projectivizationDiffeomorphPoints` is
`projectivizationEquivPoints`. -/
@[simp]
theorem toEquiv_projectivizationDiffeomorphPoints :
    (projectivizationDiffeomorphPoints K n).toEquiv =
      projectivizationEquivPoints K (Fin (n + 1)) :=
  (rfl)

/-- The diffeomorphism `projectivizationDiffeomorphPoints` is the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationDiffeomorphPoints :
    ⇑(projectivizationDiffeomorphPoints K n) = projectivizationEquivPoints K (Fin (n + 1)) :=
  (rfl)

/-- The inverse of `projectivizationDiffeomorphPoints` is the inverse of the bijection
`projectivizationEquivPoints`. -/
@[simp]
theorem coe_projectivizationDiffeomorphPoints_symm :
    ⇑(projectivizationDiffeomorphPoints K n).symm =
      (projectivizationEquivPoints K (Fin (n + 1))).symm :=
  (rfl)

/-- The homeomorphism underlying `projectivizationDiffeomorphPoints` is
`projectivizationHomeomorphPoints`. -/
@[simp]
theorem toHomeomorph_projectivizationDiffeomorphPoints :
    (projectivizationDiffeomorphPoints K n).toHomeomorph =
      projectivizationHomeomorphPoints K (Fin (n + 1)) :=
  Homeomorph.ext fun _ ↦ by simp

end Diffeomorph

/-! ### Morphisms to projective space -/

section ToProjectivization

section Complete

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {m n : ℕ} {X : Scheme.{u}}
  (g : X ⟶ Proj (homogeneousSubmodule K (Fin (n + 1) → K))) {f : X ⟶ Spec (.of K)}
  (hg : g ≫ projToSpec K _ = f) [SmoothOfRelativeDimension m f]

/-- The map to the space of lines given by a morphism to projective space from a scheme smooth of
relative dimension `m` is analytic. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.contMDiff_toProjectivization :
    ContMDiff 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (g.toProjectivization hg) := by
  rw [g.toProjectivization_def]
  exact contMDiff_projectivizationEquivPoints_symm.comp (contMDiff_map g hg)

/-- A formally unramified morphism to projective space, for instance an immersion, from a scheme
smooth of relative dimension `m` gives a map to the space of lines with injective derivative at
every point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.injective_mfderiv_toProjectivization
    [FormallyUnramified g] (x : Points (R := K) f) :
    Function.Injective (mfderiv 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) (g.toProjectivization hg) x) := by
  rw [g.toProjectivization_def, ← coe_projectivizationDiffeomorphPoints_symm]
  exact ((projectivizationDiffeomorphPoints K n).symm.mfderiv_diffeomorph_comp_injective_iff
    (by simp)).2 (g.injective_mfderiv_pointsMap hg x)

end Complete

section CharZero

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {m n : ℕ}
  {X : Scheme.{u}} (g : X ⟶ Proj (homogeneousSubmodule K (Fin (n + 1) → K)))
  {f : X ⟶ Spec (.of K)} (hg : g ≫ projToSpec K _ = f) [SmoothOfRelativeDimension m f]
  [IsImmersion g]

/-- **Smooth subschemes of projective space are analytically embedded.** In characteristic zero, an
immersion into `ℙⁿ_K` of a scheme smooth of relative dimension `m` gives an analytic embedding of
its manifold of points in the space of lines in `K^{n+1}`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isSmoothEmbedding_toProjectivization :
    Manifold.IsSmoothEmbedding 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (g.toProjectivization hg) := by
  rw [g.toProjectivization_def, ← coe_projectivizationDiffeomorphPoints_symm]
  exact isSmoothEmbedding_diffeomorph_comp (g.isSmoothEmbedding_pointsMap hg)
    (projectivizationDiffeomorphPoints K n).symm

/-- **The points of a smooth subscheme are a submanifold of projective space.** In characteristic
zero, let `X` be smooth of relative dimension `m`. The image of `X(K)`, if nonempty, under an
immersion `X ⟶ ℙⁿ_K` is an `m`-dimensional analytic submanifold of the space of lines in `K^{n+1}`.
For a closed immersion it is closed, by
`AlgebraicGeometry.Scheme.Hom.isClosedEmbedding_toProjectivization`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isMAnalyticSubmanifold_range_toProjectivization
    [Nonempty (Points (R := K) f)] :
    IsMAnalyticSubmanifold 𝓘(K, Fin n → K) (.refl K _) m (Set.range (g.toProjectivization hg)) :=
  (g.isSmoothEmbedding_toProjectivization hg).isMAnalyticSubmanifold_range (.refl K _) _

end CharZero

section Real

variable {m n : ℕ} {X : Scheme.{0}} (g : X ⟶ Proj (homogeneousSubmodule ℂ (Fin (n + 1) → ℂ)))
  {f : X ⟶ Spec (.of ℂ)} (hg : g ≫ projToSpec ℂ _ = f) [SmoothOfRelativeDimension m f]

/-- The map to the space of lines given by a morphism to projective space from a scheme smooth of
relative dimension `m` over `ℂ` is, on complex points, real analytic, hence smooth, for the
underlying real manifolds. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.contMDiff_toProjectivization_real :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ω (g.toProjectivization hg) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (g.contMDiff_toProjectivization (m := m) hg).restrictScalars ℝ

end Real

end ToProjectivization

end TauCeti.SchemePointTopology
