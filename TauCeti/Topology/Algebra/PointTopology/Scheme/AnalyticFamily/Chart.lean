/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DualNumber
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# Analytic charts on schemes smooth of relative dimension one

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `X` a scheme smooth of relative
dimension one over `Spec K`, with its `K`-points in the point topology. A regular function `t` on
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

## Main results

* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`: a regular function with
  nonzero differential at `x` is an analytic coordinate at `x`.
* `TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero`: on a scheme smooth of positive
  relative dimension over a local ring, every point has a regular function with nonzero
  differential there.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`: every point lies
  in the source of a chart given by a regular function, whose inverse is an analytic family.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TrivSqZeroExt

open scoped DualNumber TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

/-- The spectrum of the dual numbers has a single point: every prime ideal contains the
square-zero maximal ideal. -/
private theorem eq_closedPoint_dualNumber {K : Type u} [Field K] (p : Spec (.of K[ε])) :
    p = closedPoint K[ε] := by
  refine PrimeSpectrum.ext (le_antisymm (le_maximalIdeal p.isPrime.ne_top) fun a ha ↦ ?_)
  have h0 : a.fst = 0 := by
    by_contra h
    exact (mem_maximalIdeal a).mp ha (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))
  have ha2 : a ^ 2 = 0 := by ext <;> simp [sq, h0]
  exact p.isPrime.mem_of_pow_mem 2 (ha2 ▸ p.asIdeal.zero_mem)

section CommRing

variable {K : Type u} [CommRing K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- Changing the coefficient algebra of an affine chart point composes its algebra homomorphism
with the change of coefficients. -/
private theorem mapAlgHom_chartPoint {A : CommAlgCat.{u} K} {i : Spec (.of A) ⟶ X}
    (hi : i ≫ f = Spec.algebraMap K A) {R R' : Type u} [CommRing R] [Algebra K R] [CommRing R']
    [Algebra K R'] (ψ : R →ₐ[K] R') (a : A →ₐ[K] R) :
    mapAlgHom ψ (chartPoint f A i hi a) = chartPoint f A i hi (ψ.comp a) :=
  Subtype.ext <| by
    simp only [mapAlgHom_val, chartPoint_val, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- At the affine chart point of an affine open `W` given by an algebra homomorphism `a`, a regular
function `t` on an open `U ⊇ W` takes the value of `a` at the restriction of `t` to `W`. -/
private theorem sectionValue_chartPoint {W U : X.Opens} (hW : IsAffineOpen W) (hWU : W ≤ U)
    [Algebra K Γ(X, W)] (hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)))
    {R : Type u} [CommRing R] [Algebra K R] (a : Γ(X, W) →ₐ[K] R) (t : Γ(X, U)) :
    (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi a).val.sectionValue t =
      a (X.presheaf.map (homOfLE hWU).op t) := by
  rw [chartPoint_val, ← Scheme.Hom.sectionValue_res _ (homOfLE hWU) (by
      rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self, Scheme.Hom.preimage_top]) t,
    Scheme.Hom.sectionValue_specMap_comp_fromSpec]
  rfl

variable (f) in
/-- Every point of an open `U` has an affine open neighbourhood `W ≤ U` whose sections form a
standard smooth `K`-algebra of relative dimension `n`: shrink a standard smooth chart of `f` to a
basic open inside `U`, a localization away from an element. -/
private theorem exists_isAffineOpen_isStandardSmoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n f] {U : X.Opens} {p : X} (hp : p ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ p ∈ W ∧ W ≤ U ∧
      let := f.sectionsAlgebra W
      Algebra.IsStandardSmoothOfRelativeDimension n K Γ(X, W) := by
  obtain ⟨⟨V, hV⟩, hpV, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top f n p
  obtain ⟨g, hgU, hpg⟩ := hV.exists_basicOpen_le ⟨p, hp⟩ hpV
  refine ⟨X.basicOpen g, hV.basicOpen g, hpg, hgU, ?_⟩
  let := f.sectionsAlgebra (X.basicOpen g)
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hV.isLocalization_basicOpen g
  -- the structure map is `K ≅ Γ(Spec K, ⊤) → Γ(X, V) → Γ(X, D(g))`, standard smooth of relative
  -- dimensions `0`, `n` and `0`
  have h₁ := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm hstd
  have h := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
    n).right Γ(X, X.basicOpen g) g _ h₁
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap, f.algebraMap_sections,
    ← f.appLE_map le_top (homOfLE (X.basicOpen_le g)).op]
  exact h

end CommRing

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
    exists_isAffineOpen_isStandardSmoothOfRelativeDimension f n (U := ⊤) trivial
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension n K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  obtain ⟨a, rfl⟩ : x ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rwa [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec]
  obtain ⟨t, b, rfl, hbt⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_snd_ne_zero hn a
  refine ⟨W, t, chartPoint f (.of K Γ(X, W)) hW.fromSpec hi b, hxW, mapAlgHom_chartPoint hi _ b, ?_⟩
  rwa [chartPoint_val, Scheme.Hom.sectionValue_specMap_comp_fromSpec]

end IsLocalRing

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
  -- `y` factors through `U`, since the value of `t` at `y` is not the junk value `0`, so `x` does
  have hyU : y.val ⁻¹ᵁ U = ⊤ := by
    by_contra h
    rw [Scheme.Hom.sectionValue_of_preimage_ne_top _ h] at hyt
    exact hyt (snd_zero (R := K) (M := K))
  have hx : (mapAlgHom (fstHom K K K) y).val (closedPoint K) ∈ U := by
    rw [mapAlgHom_val]
    -- `Scheme.Hom.comp_apply` holds by definition
    exact (hyU.ge trivial : Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom) (closedPoint K) ∈
      y.val ⁻¹ᵁ U)
  obtain ⟨W, hW, hxW, hWU, hstd⟩ :=
    exists_isAffineOpen_isStandardSmoothOfRelativeDimension f 1 hx
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  -- the tangent vector `y` is the affine chart point of an algebra homomorphism `b`, since the
  -- spectrum of `K[ε]` is one point, which `y` sends into `W`
  obtain ⟨b, rfl⟩ : y ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rw [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec,
      ← eq_closedPoint_dualNumber
        (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom) (closedPoint K))]
    rw [mapAlgHom_val] at hxW
    -- `Scheme.Hom.comp_apply` holds by definition
    exact hxW
  rw [sectionValue_chartPoint hW hWU hi] at hyt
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
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, he, sectionValue_chartPoint hW hWU hi]
  · rw [OpenPartialHomeomorph.lift_openEmbedding_target] at hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_symm, chartPoint_eq_map_comp_homEquivAlgHom_symm]
    exact (isAnalyticFamilyAt_homEquivAlgHom_symm_iff.mpr (han w hw)).map hW.fromSpec hi

/-- **Analytic charts on a smooth curve.** On a scheme smooth of relative dimension one over
`Spec K`, every `K`-point `x` lies in the source of a chart given by a regular function `t`: a
homeomorphism `z ↦ t(z)` from an open neighbourhood of `x` onto an open subset of `K`, whose
inverse is an analytic family of points at every point of the target. -/
theorem exists_openPartialHomeomorph_isAnalyticFamilyAt (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Γ(X, U)) (e : OpenPartialHomeomorph (Points (R := K) f) K),
      x ∈ e.source ∧ (∀ z ∈ e.source, e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨U, t, y, -, hy, hyt⟩ := exists_sectionValue_snd_ne_zero one_ne_zero x
  exact ⟨U, t, exists_openPartialHomeomorph_sectionValue ⟨y, hy, hyt⟩⟩

end TauCeti.SchemePointTopology
