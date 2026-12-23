/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Quotient

/-!
# Lifting invariants when the group acts through finitely many operators

Let `f : V → W` be a surjective intertwining map of representations of a group `G` over `k`. If `G`
is finite and its order is invertible in `k`, then every invariant vector of `W` lifts to one of
`V`, the average of an arbitrary preimage (`Rep.invariantsFunctor_map_surjective`). The group itself
need not be finite: it is enough that `G` acts on `V` through a finite set of operators whose
cardinality is invertible in `k`, since the action factors through the quotient of `G` by the
kernel, which is a finite group of that cardinality. This is the form needed for the inertia
subgroup of a local Galois group, which is infinite but often acts through a finite quotient.

## Main results

* `Representation.IntertwiningMap.invariantsMap_surjective_of_isUnit_ncard_range`: the map induced
  on invariants by a surjective intertwining map is surjective, if the number of operators through
  which the group acts on the source is invertible.
-/

public section

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- **Invariants lift when the group acts through finitely many operators.** If `G` acts on `V`
through a finite set of operators whose cardinality is invertible in `k`, then the map `V^G → W^G`
induced by a surjective intertwining map `V → W` is surjective. The hypothesis `h` includes
finiteness unless `k` is the zero ring, as the `Set.ncard` of an infinite set is `0`. -/
theorem invariantsMap_surjective_of_isUnit_ncard_range (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) (h : IsUnit ((Set.range ρ).ncard : k)) :
    Function.Surjective f.invariantsMap := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k W
    exact ⟨0, Subsingleton.elim _ _⟩
  -- The action factors through the finite group `G ⧸ ker ρ`, over which one can average.
  let τ : Representation k (G ⧸ ρ.ker) V := ρ.ofQuotient ρ.ker
  have hτ (g : G) : τ g = ρ g := LinearMap.ext (ρ.ofQuotient_coe_apply ρ.ker g)
  have hinj : Function.Injective τ := (ρ.injective_ofQuotient_iff ρ.ker).2 rfl
  have hrange : Set.range τ = Set.range ρ :=
    (QuotientGroup.mk_surjective.range_comp τ).symm.trans <| congrArg _ (funext hτ)
  have hcard : Nat.card (G ⧸ ρ.ker) = (Set.range ρ).ncard := by
    rw [← hrange, Set.ncard_range_of_injective hinj]
  rw [← hcard] at h
  have : Finite (G ⧸ ρ.ker) := Nat.finite_of_card_ne_zero fun h0 ↦ by simp [h0] at h
  let _ := Fintype.ofFinite (G ⧸ ρ.ker)
  rw [Nat.card_eq_fintype_card] at h
  let _ := h.invertible
  have hx (q : G ⧸ ρ.ker) : f (τ q x) = f x := by
    induction q using QuotientGroup.induction_on with
    | H g => rw [hτ, f.isIntertwining, hy g]
  have havg : f (τ.averageMap x) = f x := by
    rw [averageMap_apply, map_smul, map_sum, Finset.sum_congr rfl fun q _ ↦ hx q, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
  refine ⟨⟨τ.averageMap x, fun g ↦ ?_⟩, Subtype.ext ((f.coe_invariantsMap_apply _).trans havg)⟩
  rw [← hτ]
  exact τ.averageMap_invariant x g

end Representation.IntertwiningMap
