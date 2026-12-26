/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# Valuative topologies are nonarchimedean

Let `R` be a ring whose topology is the one defined by its valuative relation
(`IsValuativeTopology R`). The open balls `{x | v x < γ}` around `0` are additive subgroups and form
a neighbourhood basis of `0`, so `R` is a nonarchimedean topological ring. Mathlib records this only
for the topology `ValuativeRel.topologicalSpace` that it builds from the relation by hand
(`ValuativeRel.nonarchimedeanRing`); here it is an instance for every topology satisfying
`IsValuativeTopology R`, obtained by transporting Mathlib's instance along
`Valuation.toTopologicalSpace_eq`.

Combined with Mathlib's `NonarchimedeanAddGroup.instTotallySeparated`, this makes every Hausdorff
valuative ring totally separated, hence totally disconnected. A division ring with a valuative
topology is Hausdorff (`IsValuativeTopology.instT2Space`), so in particular a nonarchimedean local
field is a totally disconnected space.

If `R` is a field, the closed balls `{x | v x ≤ v d}` for `d ≠ 0` are open as well and cover `R`,
so every compact subset of `R` lies in one of them.

## Main declarations

* `TauCeti.instNonarchimedeanRingOfIsValuativeTopology`: a ring with a valuative topology is a
  nonarchimedean ring.
* `IsCompact.exists_ne_zero_forall_valuation_le`: a compact subset of a field with a valuative
  topology is bounded.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]

/-- A ring whose topology is defined by its valuative relation is a nonarchimedean ring: every
neighbourhood of `0` contains an open ball `{x | v x < γ}`, which is an open additive subgroup. -/
instance (priority := low) instNonarchimedeanRingOfIsValuativeTopology : NonarchimedeanRing R := by
  rw [(ValuativeRel.valuation R).toTopologicalSpace_eq]
  exact ValuativeRel.nonarchimedeanRing R

end TauCeti

open ValuativeRel in
/-- A compact subset of a field with the topology of a valuation is bounded. -/
theorem IsCompact.exists_ne_zero_forall_valuation_le {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsValuativeTopology E] {C : Set E} (hC : IsCompact C) :
    ∃ d : E, d ≠ 0 ∧ ∀ y ∈ C, valuation E y ≤ valuation E d := by
  have : Nonempty {d : E // d ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let B (d : {d : E // d ≠ 0}) : Set E := {y | valuation E y ≤ valuation E d}
  have hB (d) : IsOpen (B d) := by
    simpa [B, Valuation.restrict_le_iff] using (valuation E).isOpen_closedBall
      (r := (valuation E).restrict d) (by simpa using d.property)
  have hCB : C ⊆ ⋃ d, B d := fun y _ ↦ Set.mem_iUnion.2 <| by
    obtain rfl | hy := eq_or_ne y 0
    · exact ⟨⟨1, one_ne_zero⟩, by simp [B]⟩
    · exact ⟨⟨y, hy⟩, le_refl (valuation E y)⟩
  have hmono {d e : {d : E // d ≠ 0}} (h : valuation E d ≤ valuation E e) : B d ⊆ B e :=
    Set.ofPred_subset_ofPred.2 fun _ hy ↦ hy.trans h
  obtain ⟨d, hd⟩ := hC.elim_directed_cover B hB hCB fun d e ↦
    (le_total (valuation E d) (valuation E e)).elim (fun h ↦ ⟨e, hmono h, subset_rfl⟩)
      fun h ↦ ⟨d, subset_rfl, hmono h⟩
  exact ⟨d, d.property, fun y hy ↦ hd hy⟩
