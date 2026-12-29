/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sets.Closeds

/-!
# Membership in the complement of a closed set

A point lies in the open complement `TopologicalSpace.Closeds.compl s` of a closed set `s` exactly
when it does not lie in `s` (`TopologicalSpace.Closeds.mem_compl`), and taking complements reverses
inclusion (`TopologicalSpace.Closeds.compl_anti`). In a preirreducible space, the complement of a
closed set other than the whole space is dense (`TopologicalSpace.Closeds.dense_compl_of_ne_top`).
-/

public section

namespace TopologicalSpace.Closeds

variable {α : Type*} [TopologicalSpace α]

/-- A point lies in the open complement of a closed set exactly when it does not lie in the closed
set. -/
@[simp]
lemma mem_compl {s : Closeds α} {x : α} : x ∈ s.compl ↔ x ∉ s :=
  Iff.rfl

/-- Taking the open complement of a closed set reverses inclusion. -/
lemma compl_anti : Antitone (compl : Closeds α → Opens α) :=
  fun _ _ h ↦ (complOrderIso α).monotone h

/-- The open complement of the empty closed set is the whole space. -/
@[simp] lemma compl_bot : (⊥ : Closeds α).compl = ⊤ := by
  ext x
  simp

/-- In a preirreducible space, the open complement of a closed set other than the whole space is
dense. -/
lemma dense_compl_of_ne_top [PreirreducibleSpace α] {s : Closeds α} (hs : s ≠ ⊤) :
    Dense (s.compl : Set α) :=
  s.compl.isOpen.dense ((Set.ne_univ_iff_exists_notMem _).1 fun h ↦ hs (Closeds.ext h))

end TopologicalSpace.Closeds
