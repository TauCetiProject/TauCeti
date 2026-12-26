/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Flatness from flat submodules containing finite subsets

A module is flat as soon as each of its finite subsets lies in a flat submodule. In particular a
directed union of flat submodules is flat.

## Main results

* `Module.Flat.of_forall_finset_subset`: a module is flat when each of its finite subsets lies in
  a flat submodule.
* `Module.Flat.of_directed`: a directed union is flat if its flat stages are cofinal.

## References

* The Stacks project, Tag 058C (equational criterion for flatness).
-/

public section

namespace Module.Flat

/-- A module is flat when each of its finite subsets lies in a flat submodule. -/
theorem of_forall_finset_subset {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ s : Finset M, ∃ N : Submodule R M, Module.Flat R N ∧ (s : Set M) ⊆ N) :
    Module.Flat R M := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  obtain ⟨N, hN, hs⟩ := h (Finset.univ.image x)
  let x' (i : Fin l) : N := ⟨x i, hs (by simp)⟩
  have hx' : ∑ i, f i • x' i = 0 := Subtype.ext (by simpa [x'] using hfx)
  obtain ⟨k, a, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx'
  exact ⟨k, a, fun j ↦ y j, fun i ↦ by simpa [x'] using congrArg Subtype.val (h₁ i), h₂⟩

/-- A directed union is flat if each stage lies in a flat stage. The stages need not
be finitely generated and the inclusions need not split. -/
theorem of_directed {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Nonempty ι] (P : ι → Submodule R M) (hp : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤)
    (h : ∀ i, ∃ j, P i ≤ P j ∧ Module.Flat R (P j)) : Module.Flat R M := by
  refine of_forall_finset_subset fun s ↦ ?_
  obtain ⟨i, hi⟩ := (Submodule.fg_span s.finite_toSet).exists_le_of_le_iSup hp (hP ▸ le_top)
  obtain ⟨j, hij, hj⟩ := h i
  exact ⟨P j, hj, Submodule.subset_span.trans (hi.trans hij)⟩

end Module.Flat
