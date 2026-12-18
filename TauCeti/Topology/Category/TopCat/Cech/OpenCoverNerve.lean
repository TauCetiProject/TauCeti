/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import TauCeti.Topology.Category.TopCat.Cech.Nerve
import Mathlib.Topology.ContinuousMap.Sigma

/-!
# The nerve of a family of open sets

Let `U : ι → Opens X` be a family of open subsets of a topological space `X`. Its nerve
`TauCeti.TopCat.openCoverNerve U` is the simplicial set whose `p`-simplices are the tuples
`a : Fin (p + 1) → ι` of indices, repetitions allowed, whose members `U (a 0), …, U (a p)` have a
common point; faces and degeneracies forget and repeat indices.

A point of the `p`-th term of the Čech nerve of `U` has a tuple of indices, the indices of the
members through which its `p + 1` projections pass
(`TauCeti.TopCat.openCoverNerveTuple`). Taking tuples commutes with the simplicial operators
and is constant along connected families of points.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped Simplicial

universe u

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- The nerve of a family of open sets: its `n`-simplices are the tuples `a : Fin (n + 1) → ι` of
indices whose members have a common point, and a map of simplices acts by precomposition. -/
@[expose] def openCoverNerve : SSet.{u} where
  obj n := {a : Fin (n.unop.len + 1) → ι // (openCoverTupleIntersection U a).Nonempty}
  map f := TypeCat.ofHom fun a ↦
    ⟨a.val ∘ f.unop.toOrderHom, a.property.mono (openCoverTupleIntersection_subset_comp U _ _)⟩

/-- A simplicial operator acts on the tuple of a nerve simplex by precomposition. -/
@[simp]
theorem openCoverNerve_map_coe {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (a : (openCoverNerve U).obj m) :
    Subtype.val ((openCoverNerve U).map f a) = Subtype.val a ∘ f.unop.toOrderHom :=
  rfl

/-- The tuple of indices of a point of the `p`-th term of the Čech nerve of a family of open
sets: the indices of the members through which its `p + 1` projections pass. Their intersection
contains the image of the point in the ambient space. -/
def openCoverNerveTuple {p : ℕ} (x : (openCoverArrow U).cechNerve _⦋p⦌) :
    (openCoverNerve U) _⦋p⦌ :=
  ⟨fun j ↦ (WidePullback.π (fun _ ↦ openCoverMap U) j x).1,
    WidePullback.base (fun _ ↦ openCoverMap U) x, (mem_openCoverTupleIntersection U _ _).2
      fun j ↦ by
        have h := congrArg (fun f ↦ f x) (WidePullback.π_arrow (fun _ ↦ openCoverMap U) j)
        simp only [CategoryTheory.comp_apply, openCoverMap_apply] at h
        exact h ▸ (WidePullback.π (fun _ ↦ openCoverMap U) j x).2.property⟩

/-- The `j`-th index of the tuple of a point of the Čech nerve is the member through which its
`j`-th projection passes. -/
@[simp]
theorem openCoverNerveTuple_coe_apply {p : ℕ} (x : (openCoverArrow U).cechNerve _⦋p⦌)
    (j : Fin (p + 1)) :
    (openCoverNerveTuple U x).val j = (WidePullback.π (fun _ ↦ openCoverMap U) j x).1 :=
  (rfl)

/-- The tuple of a point of the Čech nerve is compatible with the simplicial structure: the
projections of the image of a point under a simplicial operator are projections of the point. -/
-- Not a simp lemma: `Arrow.cechNerve_map` rewrites the simplicial operator on the left first.
theorem openCoverNerveTuple_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (x : (openCoverArrow U).cechNerve _⦋n⦌) :
    openCoverNerveTuple U ((openCoverArrow U).cechNerve.map g.op x) =
      (openCoverNerve U).map g.op (openCoverNerveTuple U x) := by
  apply Subtype.ext
  funext j
  have h : (openCoverArrow U).cechNerve.map g.op ≫ WidePullback.π (fun _ ↦ openCoverMap U) j =
      WidePullback.π (fun _ ↦ openCoverMap U) (g.toOrderHom j) :=
    WidePullback.lift_π _ _ _ _ _
  exact congrArg (fun f ↦ (f x).1) h

/-- A point of a tuple intersection has that tuple in the Čech nerve. -/
-- Not a simp lemma: `Arrow.cechNerve_obj` rewrites the type of the point on the left first, so the
-- left-hand side is not in simp normal form.
theorem openCoverNerveTuple_openCoverCechTupleInclusion {p : ℕ} (a : Fin (p + 1) → ι)
    (y : openCoverTupleIntersection U a) :
    openCoverNerveTuple U (openCoverCechTupleInclusion U a y) = ⟨a, y.val, y.property⟩ := by
  apply Subtype.ext
  funext j
  exact congrArg Sigma.fst (openCoverTupleInclusion_π_apply U a j y)

/-- The tuple of a point of the Čech nerve is constant along a connected family of points. -/
theorem openCoverNerveTuple_apply_eq {p : ℕ} {D : Type*} [TopologicalSpace D]
    [PreconnectedSpace D] (f : C(D, (openCoverArrow U).cechNerve _⦋p⦌)) (x y : D) :
    openCoverNerveTuple U (f x) = openCoverNerveTuple U (f y) := by
  have : ConnectedSpace D := { toNonempty := ⟨x⟩ }
  apply Subtype.ext
  funext j
  obtain ⟨i, g, hg⟩ :=
    ContinuousMap.exists_lift_sigma ((WidePullback.π (fun _ ↦ openCoverMap U) j).hom.comp f)
  exact (congrArg (fun h ↦ (h x).1) hg).trans (congrArg (fun h ↦ (h y).1) hg).symm

end TauCeti.TopCat
