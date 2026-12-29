/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Relatively compact sets of points

Let `A` be a `k`-algebra and `R` a proper normed commutative ring, such as `ℝ`, `ℂ` or `ℚ_[p]`.
For the point topology on the `R`-points `A →ₐ[k] R`, a set `S` of points is relatively compact
exactly when every function `a ∈ A` is bounded on `S`. Evaluation embeds the points as a closed
subset of the product `A → R`, and by Tychonoff's theorem a subset of this product whose coordinate
images are bounded lies in a compact product of closed balls. No finiteness condition on `A` is
needed.

The criterion turns compactness questions about groups of points, for instance whether the powers
of a point have compact closure, into estimates on the values of coordinate functions.

## Main declarations

* `IsClosed.isCompact_of_forall_apply_mem`, `IsClosed.isCompact_withConv_of_forall_apply_mem`: over
  a T1 topological ring, a closed set of points is compact if every evaluation maps it into a
  compact set.
* `TauCeti.PointTopology.isCompact_closure_iff_forall_isBounded`: a set of points is relatively
  compact exactly when every evaluation is bounded on it.
* `TauCeti.PointTopology.isCompact_closure_withConv_iff_forall_isBounded`: the same criterion on
  the convolution type carrying the group of points of an affine group scheme.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1 and its proof, pp. 2–3.
-/

public section

open Bornology Topology

namespace TauCeti.PointTopology

section Compact

variable {k A R : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [TopologicalSpace R]
  [IsTopologicalSemiring R] [T1Space R] [Algebra k R]

/-- A closed set `S` of `R`-points of a `k`-algebra `A` is compact if the values on `S` of every
`a ∈ A` lie in a compact set `K a`. No finiteness condition on `A` is needed. -/
theorem _root_.IsClosed.isCompact_of_forall_apply_mem {S : Set (A →ₐ[k] R)} (hS : IsClosed S)
    {K : A → Set R} (hK : ∀ a, IsCompact (K a)) (h : ∀ x ∈ S, ∀ a, x a ∈ K a) : IsCompact S := by
  -- Evaluation embeds the points as a closed subset of `A → R`.
  have he := isClosedEmbedding_eval_generators (k := k) (R := R) (a := (id : A → A)) (by simp)
  exact ((he.isCompact_preimage (isCompact_univ_pi hK))).of_isClosed_subset hS
    fun x hx a _ ↦ h x hx a

/-- A closed set `S` of points in the convolution type `WithConv (A →ₐ[k] R)` is compact if the
values on `S` of every `a ∈ A` lie in a compact set `K a`. -/
theorem _root_.IsClosed.isCompact_withConv_of_forall_apply_mem {S : Set (WithConv (A →ₐ[k] R))}
    (hS : IsClosed S) {K : A → Set R} (hK : ∀ a, IsCompact (K a))
    (h : ∀ x ∈ S, ∀ a, x.ofConv a ∈ K a) : IsCompact S := by
  have he := (isHomeomorph_ofConv (k := k) (A := A) (R := R)).isClosedEmbedding
  exact he.isCompact_iff.mpr ((he.isClosed_iff_image_isClosed.mp hS).isCompact_of_forall_apply_mem
    hK (Set.forall_mem_image.mpr h))

end Compact

variable {k A R : Type*} [CommRing k] [CommRing A] [Algebra k A] [NormedCommRing R]
  [ProperSpace R] [Algebra k R]

/-- Over a proper normed commutative ring `R`, a set `S` of `R`-points of a `k`-algebra `A` has
compact closure in the point topology exactly when every `a ∈ A` takes bounded values
on `S`. -/
theorem isCompact_closure_iff_forall_isBounded {S : Set (A →ₐ[k] R)} :
    IsCompact (closure S) ↔ ∀ a : A, IsBounded ((fun x : A →ₐ[k] R ↦ x a) '' S) := by
  constructor
  · intro hS a
    exact (hS.image (continuous_eval a)).isBounded.subset (Set.image_mono subset_closure)
  · intro hS
    refine isClosed_closure.isCompact_of_forall_apply_mem
      (fun a ↦ (hS a).isCompact_closure) fun x hx a ↦ ?_
    exact map_mem_closure (f := fun y : A →ₐ[k] R ↦ y a) (continuous_eval a) hx
      fun y hy ↦ ⟨y, hy, rfl⟩

/-- Over a proper normed commutative ring `R`, a set `S` of points in the convolution type
`WithConv (A →ₐ[k] R)` of a `k`-algebra `A` has compact closure exactly when every
`a ∈ A` takes bounded values on `S`. -/
theorem isCompact_closure_withConv_iff_forall_isBounded {S : Set (WithConv (A →ₐ[k] R))} :
    IsCompact (closure S) ↔
      ∀ a : A, IsBounded ((fun x : WithConv (A →ₐ[k] R) ↦ x.ofConv a) '' S) := by
  have he := isHomeomorph_ofConv (k := k) (A := A) (R := R)
  rw [he.isClosedEmbedding.isCompact_iff, ← he.isClosedEmbedding.closure_image_eq,
    isCompact_closure_iff_forall_isBounded]
  simp only [← Set.image_comp, Function.comp_def]

end TauCeti.PointTopology
