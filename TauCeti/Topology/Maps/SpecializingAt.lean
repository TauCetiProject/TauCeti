/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable

/-!
# Maps specializing at a point

A map `f : X → Y` of topological spaces is *specializing at* a point `x : X`
(`TauCeti.SpecializingAt`) if every specialization of `f x` in `Y` is the image of a specialization
of `x` in `X`. This is the pointwise form of Mathlib's `SpecializingMap`: a map is specializing
exactly when it is specializing at every point
(`TauCeti.specializingMap_iff_forall_specializingAt`). It is the condition in Huber's definition
of universally specializing morphisms of adic spaces (Huber 1996, Definition 1.3.3(i)).

## Main definitions

* `TauCeti.SpecializingAt`: a map specializing at a point.

## Main results

* `TauCeti.specializingAt_iff_closure_singleton_subset`: `f` is specializing at `x` exactly when
  the closure of `{f x}` lies in the image of the closure of `{x}`.
* `TauCeti.specializingMap_iff_forall_specializingAt`: a map is specializing exactly when it is
  specializing at every point.
* `SpecializingMap.specializingAt`: a specializing map is specializing at every point.
* `TauCeti.SpecializingAt.comp`: stability under composition.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.3.
-/

public section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace TauCeti

/-- A map `f : X → Y` is *specializing at* `x : X` if every specialization `y` of `f x` in `Y` is
the image `f x'` of a specialization `x'` of `x` in `X` (Huber 1996, Definition 1.3.3(i)). -/
def SpecializingAt (f : X → Y) (x : X) : Prop :=
  ∀ ⦃y : Y⦄, f x ⤳ y → ∃ x', x ⤳ x' ∧ f x' = y

/-- **Unfolding lemma for `TauCeti.SpecializingAt`**. -/
theorem specializingAt_iff {f : X → Y} {x : X} :
    SpecializingAt f x ↔ ∀ ⦃y : Y⦄, f x ⤳ y → ∃ x', x ⤳ x' ∧ f x' = y :=
  Iff.rfl

/-- If `f` is specializing at `x`, every specialization of `f x` lifts to a specialization of
`x`. -/
theorem SpecializingAt.exists_specializes {f : X → Y} {x : X} (h : SpecializingAt f x) {y : Y}
    (hy : f x ⤳ y) : ∃ x', x ⤳ x' ∧ f x' = y :=
  h hy

/-- `f` is specializing at `x` exactly when the closure of `{f x}` lies in the image of the
closure of `{x}`. -/
theorem specializingAt_iff_closure_singleton_subset {f : X → Y} {x : X} :
    SpecializingAt f x ↔ closure {f x} ⊆ f '' closure {x} := by
  simp only [SpecializingAt, Set.subset_def, ← specializes_iff_mem_closure, Set.mem_image]

/-- **Specializing at every point is specializing**: `f` is a specializing map exactly when it is
specializing at every point of `X`. -/
theorem specializingMap_iff_forall_specializingAt {f : X → Y} :
    SpecializingMap f ↔ ∀ x, SpecializingAt f x := by
  -- `SpecializingMap f` is `Relation.Fibration (flip (· ⤳ ·)) (flip (· ⤳ ·)) f`
  simp only [SpecializingMap, Relation.Fibration, flip, SpecializingAt]

/-- **Composition**: if `f : X → Y` is specializing at `x` and `g : Y → Z` is specializing at
`f x`, then `g ∘ f` is specializing at `x`. -/
theorem SpecializingAt.comp {f : X → Y} {g : Y → Z} {x : X} (hf : SpecializingAt f x)
    (hg : SpecializingAt g (f x)) : SpecializingAt (g ∘ f) x := by
  intro z hz
  obtain ⟨y, hxy, rfl⟩ := hg.exists_specializes hz
  obtain ⟨x', hxx', rfl⟩ := hf.exists_specializes hxy
  exact ⟨x', hxx', rfl⟩

end TauCeti

/-- A specializing map is specializing at every point. -/
theorem SpecializingMap.specializingAt {f : X → Y} (hf : SpecializingMap f) (x : X) :
    TauCeti.SpecializingAt f x :=
  TauCeti.specializingMap_iff_forall_specializingAt.mp hf x
