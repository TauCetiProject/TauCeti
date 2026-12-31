/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Topology.Algebra.PointTopology.Smooth.SeparablePoint

/-!
# Separable points of a smooth scheme are dense

Let `K` be a complete nontrivially normed field, `k` a dense subfield, and `X` a smooth scheme over
`k`. This file shows that the points of `X` with values in the separable closure of `k` in `K` are
dense in `X(K)`. For example, the points of a smooth variety over a number field `k` which are
defined over the elements of a completion `k_v` that are algebraic over `k` are dense in its
`k_v`-points.

The affine case is `TauCeti.PointTopology.dense_setOf_forall_isSeparable_apply`, and every
`K`-point lies in an affine chart.

## Main results

* `TauCeti.SchemePointTopology.denseRange_mapAlgHom_separableClosure`: for `X` smooth over `k`, the
  map from the points over the separable closure of `k` in `K` to the `K`-points has dense range.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §2.2, for the étale
  coordinates of a smooth scheme, from which the affine case is derived.
-/

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {k K : Type u} [Field k] [NontriviallyNormedField K] [CompleteSpace K] [Algebra k K]
  {X : Scheme.{u}}

/-- **Separable points of a smooth scheme are dense.** Let `k` be a dense subfield of a complete
nontrivially normed field `K` and let `X` be smooth over `k`. Then the points of `X` over the
separable closure of `k` in `K` are dense in the `K`-points. -/
theorem denseRange_mapAlgHom_separableClosure (f : X ⟶ Spec (.of k)) [Smooth f]
    (hk : DenseRange (algebraMap k K)) :
    DenseRange (mapAlgHom (f := f) (separableClosure k K).val) := by
  intro x
  obtain ⟨A, i, hi, _, a, rfl⟩ := exists_mem_range_chartPoint f x
  -- the coordinate algebra of the chart is smooth over `k`
  have hs : Smooth (Spec.algebraMap k A) := by
    rw [← hi]
    infer_instance
  have : Algebra.Smooth k A :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 hs)
  refine closure_mono ?_ ((continuous_chartPoint (R := K) f A i hi).range_subset_closure_image_dense
    (PointTopology.dense_setOf_forall_isSeparable_apply A hk) ⟨a, rfl⟩)
  -- a point of the chart with separable values is a point over the separable closure
  rintro _ ⟨y, hy, rfl⟩
  let z : A →ₐ[k] separableClosure k K :=
    y.codRestrict (separableClosure k K).toSubalgebra fun b ↦ mem_separableClosure_iff.2 (hy b)
  have hz : (separableClosure k K).val.comp z = y := AlgHom.ext fun _ ↦ rfl
  exact ⟨chartPoint f A i hi z, by rw [mapAlgHom_chartPoint, hz]⟩

end TauCeti.SchemePointTopology
