/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Basic
import TauCeti.Data.Set.Lattice

/-!
# Families of two sets

Two sets `U` and `V` give a family `![U, V]` indexed by `Fin 2`, the form in which a cover by two
sets is passed to results about covers indexed by an arbitrary type. This file shows that the
family consists of open sets when `U` and `V` are open (`IsOpen.vecCons`), and transports
openness of the traces of `U` and `V` in `U ∪ V` to the traces in `⋃ i, ![U, V] i`
(`IsOpen.preimage_subtypeVal_iUnion_pair`).
-/

public section

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- Two open sets form a family `![U, V]` of open sets. -/
theorem IsOpen.vecCons (hU : IsOpen U) (hV : IsOpen V) : ∀ i, IsOpen (![U, V] i) := by
  simp [Fin.forall_fin_two, hU, hV]

/-- If the traces of `U` and `V` in `U ∪ V` are open, then the trace of `![U, V] i` in
`⋃ j, ![U, V] j` is open for every `i : Fin 2`. -/
theorem IsOpen.preimage_subtypeVal_iUnion_pair
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    ∀ i : Fin 2, IsOpen ((↑) ⁻¹' ![U, V] i : Set ↥(⋃ j, ![U, V] j)) := by
  have hcoe : Continuous (fun x : ↥(⋃ j, ![U, V] j) ↦
      (⟨x.val, Set.iUnion_vecCons_pair U V ▸ x.property⟩ : ↥(U ∪ V))) :=
    continuous_subtypeVal.subtype_mk _
  exact Fin.forall_fin_two.2 ⟨hU.preimage hcoe, hV.preimage hcoe⟩
