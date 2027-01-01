/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# One-dimensional irreducible unitary representations

Let `π` be an irreducible unitary representation of a group `G` on a complex Hilbert space. By
Schur's lemma `π` is one-dimensional if its operators commute with each other. This holds if `π` has
a nonzero vector that is fixed by a subgroup `N` containing the commutators of `G`: such an `N` is
normal, so the vectors fixed by `N` form a closed invariant subspace, and `N` acts trivially.

## Main results

All in the namespace `ContRepresentation.IsTopologicallyIrreducible`:

* `invariants_restrict_eq_top`: a normal subgroup that fixes a nonzero vector of an irreducible
  representation acts trivially.
* `finrank_eq_one_of_forall_commute`: an irreducible unitary representation whose operators commute
  is one-dimensional.
* `finrank_eq_one_of_mem_invariants_restrict`: an irreducible unitary representation with a nonzero
  vector fixed by a subgroup that contains the commutators is one-dimensional.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §3.1.
-/

public section

open scoped commutatorElement

namespace ContRepresentation.IsTopologicallyIrreducible

/-- A normal subgroup that fixes a nonzero vector of a topologically irreducible representation acts
trivially. -/
theorem invariants_restrict_eq_top {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] {π : ContRepresentation R G V}
    (hirr : π.IsTopologicallyIrreducible) {N : Subgroup G} [N.Normal] {v : V} (hv : v ≠ 0)
    (hvN : v ∈ (π.restrict N.subtype).invariants) : (π.restrict N.subtype).invariants = ⊤ :=
  ((π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 _
    (isClosed_invariants _) (π.apply_mem_invariants_restrict N)).resolve_left
      fun h ↦ hv ((Submodule.mem_bot R).1 (h ▸ hvN))

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V}

/-- **An irreducible unitary representation whose operators commute is one-dimensional.** -/
theorem finrank_eq_one_of_forall_commute (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    (hcomm : ∀ g h, Commute (π g) (π h)) : Module.finrank ℂ V = 1 := by
  have := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine (finrank_eq_one_iff_of_ne_zero (K := ℂ) v hv).2 <|
    ((π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 (Submodule.span ℂ {v})
      (Submodule.isClosed_of_finiteDimensional _) fun g w hw ↦ ?_).resolve_left (by simpa using hv)
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hπ fun h ↦ hcomm h g
  rw [hc]
  exact Submodule.smul_mem _ c hw

/-- **An irreducible unitary representation with a nonzero vector fixed by a subgroup that contains
the commutators is one-dimensional.** -/
theorem finrank_eq_one_of_mem_invariants_restrict (hirr : π.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary) {N : Subgroup G} (hN : commutator G ≤ N) {v : V} (hv : v ≠ 0)
    (hvN : v ∈ (π.restrict N.subtype).invariants) : Module.finrank ℂ V = 1 := by
  have : N.Normal := .of_commutator_le G hN
  have htop := hirr.invariants_restrict_eq_top hv hvN
  refine hirr.finrank_eq_one_of_forall_commute hπ fun g h ↦ ?_
  have hmem : ⁅g, h⁆ ∈ N := hN <|
    Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  ext w
  rw [← map_mul, ← map_mul, show g * h = ⁅g, h⁆ * (h * g) by
    simp [commutatorElement_def, mul_assoc], map_mul, mul_apply_eq_comp]
  exact mem_invariants_restrict.1 (htop ▸ Submodule.mem_top) _ hmem

end ContRepresentation.IsTopologicallyIrreducible
