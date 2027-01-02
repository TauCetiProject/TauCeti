/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.HullKernel

/-!
# The hull–kernel topology induced by a family of inf-prime elements

For a map `g` taking values in the inf-prime elements of a complete lattice, the topology
induced by the lower topology has closed sets precisely the inverse images of principal
upper sets. The closure of a family is determined by the infimum of its image.
-/

public section

namespace Topology.IsInducing

variable {X α : Type*} [TopologicalSpace X] [CompleteLattice α] {g : X → α}

/-- Closed sets in the induced lower topology are inverse images of principal upper sets
when all values of the inducing map are inf-prime. -/
theorem isClosed_iff_of_infPrime (hg : @IsInducing X α _ (lower α) g)
    (hp : ∀ x, InfPrime (g x)) (s : Set X) :
    IsClosed s ↔ ∃ a : α, {x | a ≤ g x} = s := by
  let : TopologicalSpace α := lower α
  have : IsLower α := ⟨rfl⟩
  have hi : IsInducing (Set.rangeFactorization g) :=
    (IsInducing.of_comp_iff IsInducing.subtypeVal).mp hg
  have hp' : ∀ a ∈ Set.range g, InfPrime a := Set.forall_mem_range.mpr hp
  rw [hi.isClosed_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, rfl⟩ := (PrimitiveSpectrum.isClosed_iff hp').mp ht
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨PrimitiveSpectrum.hull _ a, (PrimitiveSpectrum.isClosed_iff hp').mpr ⟨a, rfl⟩, rfl⟩

/-- The closure of a set in the induced lower topology is the hull of its kernel. -/
theorem closure_eq_of_infPrime (hg : @IsInducing X α _ (lower α) g)
    (hp : ∀ x, InfPrime (g x)) (s : Set X) :
    closure s = {x | sInf (g '' s) ≤ g x} := by
  refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ ?_) ?_) fun x hx ↦ ?_
  · exact sInf_le (Set.mem_image_of_mem g hx)
  · exact (hg.isClosed_iff_of_infPrime hp _).mpr ⟨_, rfl⟩
  · obtain ⟨a, ha⟩ := (hg.isClosed_iff_of_infPrime hp _).mp (isClosed_closure (s := s))
    rw [← ha]
    have hle : a ≤ sInf (g '' s) := le_sInf (Set.forall_mem_image.mpr fun y hy ↦
      (Set.ext_iff.mp ha y).mpr (subset_closure hy))
    exact hle.trans hx

end Topology.IsInducing
