/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality

/-!
# The points of a smooth curve as a one-dimensional analytic manifold

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `X` a scheme over `Spec K`, smooth
of relative dimension one. Near every `K`-point some regular function is an analytic coordinate: its
values form a chart of the point topology whose inverse is an analytic family of points
(`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`). All these charts
together are an atlas on the `K`-points of `X`, and the transition maps are analytic. For `K = ℂ`
this makes the complex points a one-dimensional complex analytic manifold.

A family of points is analytic exactly when it is analytic as a map into this manifold. So a
morphism of smooth curves over `K` is analytic on `K`-points, and an isomorphism is an analytic
diffeomorphism.

The atlas is an instance in the scope `TauCeti.SchemePointTopology`, like the topology on the
points.

## Main definitions

* `TauCeti.SchemePointTopology.chartedSpaceOfSmoothCurve`: the atlas of algebraic uniformizers on
  the `K`-points of a smooth curve.
* `TauCeti.SchemePointTopology.pointsDiffeomorph`: the analytic diffeomorphism of `K`-points given
  by an isomorphism of smooth curves.

## Main results

* `TauCeti.SchemePointTopology.isManifold_of_smoothCurve`: the `K`-points of a smooth curve form an
  analytic manifold.
* `TauCeti.SchemePointTopology.contMDiffAt_iff_isAnalyticFamilyAt_of_smoothCurve`: maps into the
  `K`-points of a smooth curve are analytic exactly when they are analytic families of points.
* `TauCeti.SchemePointTopology.contMDiff_map_of_smoothCurve`: morphisms of smooth curves are
  analytic on `K`-points.

## References

* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981, §1.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

open scoped ContDiff Manifold TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)}

section Atlas

variable [SmoothOfRelativeDimension 1 f]

/-- **The atlas of algebraic uniformizers** on the `K`-points of a scheme smooth of relative
dimension one over `Spec K`. A chart is the value of a regular function, on an open neighbourhood of
the underlying points of its source, whose inverse is an analytic family of points. -/
noncomputable scoped instance chartedSpaceOfSmoothCurve : ChartedSpace K (Points (R := K) f) where
  atlas := {e | (∃ (U : X.Opens) (t : Γ(X, U)),
    ∀ z ∈ e.source, z.val (closedPoint K) ∈ U ∧ e z = z.val.sectionValue t) ∧
      ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w}
  chartAt x := (exists_openPartialHomeomorph_isAnalyticFamilyAt x).choose_spec.choose_spec.choose
  mem_chart_source x :=
    (exists_openPartialHomeomorph_isAnalyticFamilyAt x).choose_spec.choose_spec.choose_spec.left
  chart_mem_atlas x :=
    have h := (exists_openPartialHomeomorph_isAnalyticFamilyAt x).choose_spec.choose_spec
    ⟨⟨_, _, h.choose_spec.right.left⟩, h.choose_spec.right.right⟩

/-- A chart belongs to the atlas of a smooth curve exactly when it is given by a regular function
and its inverse is an analytic family of points. -/
theorem mem_atlas_iff_of_smoothCurve {e : OpenPartialHomeomorph (Points (R := K) f) K} :
    e ∈ atlas K (Points (R := K) f) ↔
      (∃ (U : X.Opens) (t : Γ(X, U)),
        ∀ z ∈ e.source, z.val (closedPoint K) ∈ U ∧ e z = z.val.sectionValue t) ∧
          ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w :=
  Iff.rfl

/-- **The `K`-points of a smooth curve form an analytic manifold** of dimension one, complex
analytic over `ℂ`. -/
scoped instance isManifold_of_smoothCurve : IsManifold 𝓘(K) ω (Points (R := K) f) :=
  isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt
    (fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).left)
    fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).right

/-- **Analytic families of points are the analytic maps** into the `K`-points of a smooth
curve. -/
theorem contMDiffAt_iff_isAnalyticFamilyAt_of_smoothCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] {φ : E → Points (R := K) f} {w : E} :
    ContMDiffAt 𝓘(K, E) 𝓘(K) ω φ w ↔ IsAnalyticFamilyAt φ w :=
  contMDiffAt_iff_isAnalyticFamilyAt_of_eq_sectionValue
    (fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).left)
    fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).right

end Atlas

variable [SmoothOfRelativeDimension 1 f] [SmoothOfRelativeDimension 1 g]

/-- **Morphisms of smooth curves are analytic on points.** A morphism of schemes over `Spec K`
between smooth curves acts on `K`-points by an analytic map; over `ℂ` it is holomorphic. -/
theorem contMDiff_map_of_smoothCurve (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    ContMDiff 𝓘(K) 𝓘(K) ω (map (R := K) φ hφ) :=
  contMDiff_map_of_eq_sectionValue (fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).left)
    (fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).right)
    (fun _ he ↦ (mem_atlas_iff_of_smoothCurve.mp he).left) φ hφ

/-- **Isomorphic smooth curves have diffeomorphic points.** An isomorphism of schemes over `Spec K`
between smooth curves gives an analytic diffeomorphism of `K`-points; over `ℂ` it is a
biholomorphism. -/
noncomputable def pointsDiffeomorph (e : X ≅ Y) (he : e.hom ≫ g = f) :
    Points (R := K) f ≃ₘ^ω⟮𝓘(K), 𝓘(K)⟯ Points (R := K) g where
  toFun := map e.hom he
  invFun := map e.inv (by rw [← he, e.inv_hom_id_assoc])
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := contMDiff_map_of_smoothCurve _ _
  contMDiff_invFun := contMDiff_map_of_smoothCurve _ _

/-- The diffeomorphism of an isomorphism acts on points by composition. -/
@[simp]
theorem coe_pointsDiffeomorph (e : X ≅ Y) (he : e.hom ≫ g = f) :
    ⇑(pointsDiffeomorph (K := K) e he) = map e.hom he :=
  (rfl)

/-- The inverse diffeomorphism of an isomorphism acts on points by composition with the inverse. -/
@[simp]
theorem coe_pointsDiffeomorph_symm (e : X ≅ Y) (he : e.hom ≫ g = f) :
    ⇑(pointsDiffeomorph (K := K) e he).symm = map e.inv (by rw [← he, e.inv_hom_id_assoc]) :=
  (rfl)

end TauCeti.SchemePointTopology
