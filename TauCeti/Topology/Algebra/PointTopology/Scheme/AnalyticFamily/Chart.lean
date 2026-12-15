/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.RingTheory.DualNumber
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# Analytic charts on smooth schemes

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `X` a scheme smooth of relative
dimension `n` over `Spec K`, with its `K`-points in the point topology. Every `K`-point `x` lies in
the source of a chart given by `n` regular functions on an affine open neighbourhood of `x`: a
homeomorphism from an open neighbourhood of `x` onto an open subset of `Kⁿ`, whose inverse is an
analytic family of points (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`). On that affine open
the sections form a standard smooth `K`-algebra of relative dimension `n`, and the chart is given by
the variables of a submersive presentation that lie outside the Jacobian minor
(`Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_pi`). Over `ℂ` this is a
holomorphic chart of the complex points of `X`, read without an analytic space: along a family `γ`
analytic at `w` the chart is analytic, and its derivative at `w` vanishes in the directions in
which `γ` is constant to first order.

Let now `X` be smooth of relative dimension one. A regular function `t` on
an open `U` has *nonzero differential* at a `K`-point `x` in `U` if some tangent vector at `x`,
that is a point `y` with values in the dual numbers `K[ε]` reducing to `x` modulo `ε`, has nonzero
`ε`-part at `t`.

* Such a function is an analytic coordinate at `x`: its values form a chart of the `K`-points, a
  homeomorphism from an open neighbourhood of `x` onto an open subset of `K`, whose inverse is an
  analytic family of points (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`). In particular every
  regular function near `x` is analytic in the coordinate `t`.
* Every point has such a function, because smoothness gives a nonvanishing partial derivative.
  This holds in every positive relative dimension, and over every local ring `K`.

Over `ℂ` this says that the algebraic uniformizers are holomorphic coordinates on the complex
points of `X`. On an affine open neighbourhood of `x` the sections form a standard smooth
`K`-algebra of relative dimension one, and the chart is the analytic implicit function theorem for
its submersive presentation
(`Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply`).

Charts of this kind make the points an analytic manifold. For any atlas on the `𝕜`-points of a
scheme whose charts are values of regular functions and whose inverses are analytic families of
points, the transition maps are analytic: the value of a regular function along an analytic family
of points is analytic. For the same reason analytic families of points are differentiable maps
into the charted space, holomorphic over `ℂ`.

## Main results

* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_pi_isAnalyticFamilyAt`: on a scheme
  smooth of relative dimension `n`, every point lies in the source of a chart to `Kⁿ` given by `n`
  regular functions, whose inverse is an analytic family.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`: a regular function with
  nonzero differential at `x` is an analytic coordinate at `x`.
* `TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero`: on a scheme smooth of positive
  relative dimension over a local ring, every point has a regular function with nonzero
  differential there.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`: every point lies
  in the source of a chart given by a regular function, whose inverse is an analytic family.
* `TauCeti.SchemePointTopology.isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt`: an atlas of
  charts given by regular functions, with analytic families as inverses, is analytic.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mdifferentiableAt`: for such charts, an analytic
  family of points is differentiable as a map into the charted space.

## References

* Compare `New.exists_holomorphic_chart` (`Lib/Shimura/Uniformisation/LieExponential`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for holomorphic charts of the complex points of
  a smooth scheme given by the variables of a submersive presentation.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TrivSqZeroExt

open scoped DualNumber TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

section IsLocalRing

variable {K : Type u} [CommRing K] [IsLocalRing K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- **Smoothness gives a nonvanishing differential.** On a scheme smooth of positive relative
dimension over `Spec K`, for a local ring `K`, every `K`-point `x` has a regular function `t` on an
open neighbourhood with nonzero differential at `x`: some point `y` with values in the dual numbers
`K[ε]`, reducing to `x` modulo `ε`, has nonzero `ε`-part at `t`. -/
theorem exists_sectionValue_snd_ne_zero {n : ℕ} [SmoothOfRelativeDimension n f] (hn : n ≠ 0)
    (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Γ(X, U)) (y : Points (R := K[ε]) f), x.val (closedPoint K) ∈ U ∧
      mapAlgHom (fstHom K K K) y = x ∧ (y.val.sectionValue t).snd ≠ 0 := by
  obtain ⟨W, hW, hxW, -, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension f n
      (U := ⊤) trivial
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension n K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  obtain ⟨a, rfl⟩ : x ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rwa [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec]
  obtain ⟨t, b, rfl, hbt⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_snd_ne_zero hn a
  refine ⟨W, t, chartPoint f (.of K Γ(X, W)) hW.fromSpec hi b, hxW,
    mapAlgHom_chartPoint f _ _ hi _ b, ?_⟩
  rwa [chartPoint_val, Scheme.Hom.sectionValue_specMap_comp_fromSpec]

end IsLocalRing

section RelativeDimension

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)}

/-- **Analytic charts on a smooth scheme.** On a scheme smooth of relative dimension `n` over
`Spec K`, every `K`-point `x` lies in the source of a chart given by `n` regular functions `t i` on
an open neighbourhood `U` of the underlying point of `x`: a homeomorphism `z ↦ (t i (z))ᵢ` from an
open neighbourhood of `x` onto an open subset of `Kⁿ`, whose inverse is an analytic family of
points at every point of the target. Along every family `γ` analytic at `w` with `γ w` in the
source, the chart `e ∘ γ` is then analytic at `w`
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_comp_of_eventuallyEq`), and its
derivative at `w` vanishes in the directions in which `γ` is constant to first order
(`TauCeti.SchemePointTopology.IsFirstOrderConstAt.fderiv_comp_apply_eq_zero`). -/
theorem exists_openPartialHomeomorph_pi_isAnalyticFamilyAt {n : ℕ} [SmoothOfRelativeDimension n f]
    (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Fin n → Γ(X, U))
      (e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)),
      x.val (closedPoint K) ∈ U ∧ x ∈ e.source ∧
        (∀ z ∈ e.source, ∀ i, e z i = z.val.sectionValue (t i)) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨W, hW, hxW, -, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension f n
      (U := ⊤) (x := x.val (closedPoint K)) trivial
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension n K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  obtain ⟨a, rfl⟩ : x ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rwa [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec]
  obtain ⟨e, t, hae, he, han⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_pi (n := n) a
  -- transport the chart of the affine points of `W` along the open embedding into `X(K)`
  have hc := isOpenEmbedding_chartPoint (R := K) f (.of K Γ(X, W)) hW.fromSpec hi
  refine ⟨W, t, e.lift_openEmbedding hc, hxW, ?_, fun z hz i ↦ ?_, fun w hw ↦ ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact Set.mem_image_of_mem _ hae
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hz
    obtain ⟨b, -, rfl⟩ := hz
    -- the restriction of `t i` from `W` to itself is `t i`
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, he, sectionValue_chartPoint f hW le_rfl hi]
    simp
  · rw [OpenPartialHomeomorph.lift_openEmbedding_target] at hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_symm, chartPoint_eq_map_comp_homEquivAlgHom_symm]
    exact (isAnalyticFamilyAt_homEquivAlgHom_symm_iff.mpr (han w hw)).map hW.fromSpec hi

end RelativeDimension

section Manifold

open scoped ContDiff Manifold

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} [ChartedSpace 𝕜 (Points (R := 𝕜) f)]

/-- **Charts by regular functions with analytic inverses form an analytic atlas.** Suppose every
chart `e` of an atlas on the `𝕜`-points of `X` is, on its source, the value `z ↦ s(z)` of a regular
function `s` on an open `U` containing the underlying points of the source, and its inverse is an
analytic family of points at every point of its target. Then the transition maps are analytic, so
the `𝕜`-points form an analytic manifold: along the analytic inverse of one chart, the values of
the regular function giving another chart are analytic. -/
theorem isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    (han : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w) :
    IsManifold 𝓘(𝕜) ω (Points (R := 𝕜) f) := by
  refine isManifold_of_contDiffOn 𝓘(𝕜) ω _ fun e e' he he' ↦ ?_
  obtain ⟨U, s, hes⟩ := hs e' he'
  simp only [mfld_simps]
  refine AnalyticOnNhd.contDiffOn ?_ (e.symm.trans e').open_source.uniqueDiffOn
  intro w hw
  -- near `w`, the transition map is the value of `s` along the analytic inverse of `e`
  refine (isAnalyticFamilyAt_iff.mp (han e he w hw.left) U (hes _ hw.right).left s).congr ?_
  filter_upwards [(e.symm.trans e').open_source.mem_nhds hw] with w' hw'
  exact ((hes _ hw'.right).right).symm

/-- **Analytic families of points are differentiable maps.** For an atlas on the `𝕜`-points of `X`
whose charts are, on their sources, values of regular functions on opens containing the underlying
points of the sources, a family of points parametrised by a normed space and analytic at `w` is
differentiable at `w` as a map into the charted space; over `ℂ` it is holomorphic. -/
theorem IsAnalyticFamilyAt.mdifferentiableAt
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {φ : E → Points (R := 𝕜) f} {w : E}
    (hφ : IsAnalyticFamilyAt φ w) : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜) φ w := by
  obtain ⟨U, s, hes⟩ := hs _ (chart_mem_atlas 𝕜 (φ w))
  rw [mdifferentiableAt_iff_target, mdifferentiableAt_iff_differentiableAt]
  -- near `w`, the chart at `φ w` along `φ` is the value of a regular function along `φ`
  refine ⟨hφ.continuousAt, (isAnalyticFamilyAt_iff.mp hφ U
    (hes _ (mem_chart_source 𝕜 (φ w))).left s).differentiableAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [hφ.continuousAt.preimage_mem_nhds
    ((chartAt 𝕜 (φ w)).open_source.mem_nhds (mem_chart_source 𝕜 (φ w)))] with w' hw'
  exact (hes _ hw').right

end Manifold

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 f]

/-- **An algebraic uniformizer is an analytic coordinate.** Let `X` be smooth of relative
dimension one over `Spec K`, and `t` a regular function on an open `U` with nonzero differential
at a `K`-point `x`: some point `y` with values in the dual numbers `K[ε]`, reducing to `x` modulo
`ε`, has nonzero `ε`-part at `t`. Then `z ↦ t(z)` is a chart at `x`, a homeomorphism from an open
neighbourhood of `x` onto an open subset of `K`, and its inverse is an analytic family of points at
every point of the target: every regular function is analytic in the coordinate `t`. The point `x`
lies in `U`, since at a point outside `U` the value of `t` is `0`. -/
theorem exists_openPartialHomeomorph_sectionValue {x : Points (R := K) f} {U : X.Opens}
    {t : Γ(X, U)} (ht : ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      (y.val.sectionValue t).snd ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) K, x ∈ e.source ∧
      (∀ z ∈ e.source, e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨y, rfl, hyt⟩ := ht
  -- on underlying points, `x` is `Spec K → Spec K[ε]`, `ε ↦ 0`, followed by `y`
  have hy₀ := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)) y.val
    (closedPoint K)
  -- `y` factors through `U`, since the value of `t` at `y` is not the junk value `0`, so `x` does
  have hyU : y.val ⁻¹ᵁ U = ⊤ := by
    by_contra h
    rw [Scheme.Hom.sectionValue_of_preimage_ne_top _ h] at hyt
    exact hyt (snd_zero (R := K) (M := K))
  have hx : (mapAlgHom (fstHom K K K) y).val (closedPoint K) ∈ U := by
    rw [mapAlgHom_val, hy₀, ← Scheme.Hom.mem_preimage, hyU]
    trivial
  obtain ⟨W, hW, hxW, hWU, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension f 1 hx
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  -- the tangent vector `y` is the affine chart point of an algebra homomorphism `b`, since the
  -- spectrum of `K[ε]` is one point, which `y` sends into `W`
  have : Subsingleton (Spec (.of K[ε])) := Ring.KrullDimLE.subsingleton_primeSpectrum K[ε]
  obtain ⟨b, rfl⟩ : y ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rw [mapAlgHom_val, hy₀] at hxW
    rwa [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec,
      Subsingleton.elim (closedPoint K[ε])
        (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom) (closedPoint K))]
  rw [sectionValue_chartPoint f hW hWU hi] at hyt
  rw [mapAlgHom_chartPoint]
  obtain ⟨e, hxe, he, han⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply ⟨b, rfl, hyt⟩
  -- transport the chart of the affine points of `W` along the open embedding into `X(K)`
  have hc := isOpenEmbedding_chartPoint (R := K) f (.of K Γ(X, W)) hW.fromSpec hi
  refine ⟨e.lift_openEmbedding hc, ?_, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact Set.mem_image_of_mem _ hxe
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hz
    obtain ⟨a, -, rfl⟩ := hz
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, he, sectionValue_chartPoint f hW hWU hi]
  · rw [OpenPartialHomeomorph.lift_openEmbedding_target] at hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_symm, chartPoint_eq_map_comp_homEquivAlgHom_symm]
    exact (isAnalyticFamilyAt_homEquivAlgHom_symm_iff.mpr (han w hw)).map hW.fromSpec hi

/-- **Analytic charts on a smooth curve.** On a scheme smooth of relative dimension one over
`Spec K`, every `K`-point `x` lies in the source of a chart given by a regular function `t` on an
open neighbourhood `U` of the underlying point of `x`: a homeomorphism `z ↦ t(z)` from an open
neighbourhood of `x` onto an open subset of `K`, whose inverse is an analytic family of points at
every point of the target. -/
theorem exists_openPartialHomeomorph_isAnalyticFamilyAt (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Γ(X, U)) (e : OpenPartialHomeomorph (Points (R := K) f) K),
      x.val (closedPoint K) ∈ U ∧ x ∈ e.source ∧ (∀ z ∈ e.source, e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨U, t, y, hU, hy, hyt⟩ := exists_sectionValue_snd_ne_zero one_ne_zero x
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_sectionValue ⟨y, hy, hyt⟩
  exact ⟨U, t, e, hU, he⟩

end TauCeti.SchemePointTopology
