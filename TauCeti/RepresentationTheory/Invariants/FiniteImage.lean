/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.RepresentationTheory.Dual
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

The same averaging identifies the invariant functionals with the functionals on the invariants:
an invariant functional is determined by its restriction to `V^G`, since it does not change under
averaging, and every functional on `V^G` extends through the averaging projection.

## Main results

* `Representation.IntertwiningMap.invariantsMap_surjective_of_isUnit_ncard_range`: the map induced
  on invariants by a surjective intertwining map is surjective, if the number of operators through
  which the group acts on the source is invertible.
* `Representation.dualRestrict_comp_subtype_bijective_of_isUnit_ncard_range`: if the number of
  operators is invertible, restriction to the invariants is a bijection from the invariant
  functionals onto the functionals on the invariants.
-/

public section

namespace Representation

/-- If `G` acts through a finite set of operators whose cardinality is invertible in a nontrivial
ring `k`, then `G ⧸ ker ρ` is a finite group whose order is invertible in `k`, so that one can
average over it. -/
private theorem exists_fintype_invertible_card_quotient_ker {k G V : Type*} [CommRing k]
    [Nontrivial k] [Group G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (h : IsUnit ((Set.range ρ).ncard : k)) :
    ∃ _ : Fintype (G ⧸ ρ.ker), Nonempty (Invertible (Fintype.card (G ⧸ ρ.ker) : k)) := by
  rw [← Subgroup.index_ker_eq_ncard_range, Subgroup.index] at h
  have : Finite (G ⧸ ρ.ker) := Nat.finite_of_card_ne_zero fun h0 ↦ by simp [h0] at h
  let _ := Fintype.ofFinite (G ⧸ ρ.ker)
  rw [Nat.card_eq_fintype_card] at h
  exact ⟨_, ⟨h.invertible⟩⟩

end Representation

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
  obtain ⟨_, ⟨_⟩⟩ := exists_fintype_invertible_card_quotient_ker h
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

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **Invariant functionals are the functionals on the invariants** when `G` acts through a finite
set of operators whose cardinality is invertible in `k`: restricting an invariant functional to
`V^G` is a bijection onto `Module.Dual k V^G`. The action factors through the finite group
`G ⧸ ker ρ`, whose averaging projection onto `V^G` leaves every invariant functional unchanged and
extends every functional on `V^G` to an invariant one. The hypothesis `h` includes finiteness
unless `k` is the zero ring, as the `Set.ncard` of an infinite set is `0`. -/
theorem dualRestrict_comp_subtype_bijective_of_isUnit_ncard_range (ρ : Representation k G V)
    (h : IsUnit ((Set.range ρ).ncard : k)) :
    Function.Bijective (ρ.invariants.dualRestrict ∘ₗ ρ.dual.invariants.subtype) := by
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k ρ.dual.invariants
    have := Module.subsingleton k (Module.Dual k ρ.invariants)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- The action factors through the finite group `G ⧸ ker ρ`, over which one can average.
  let τ : Representation k (G ⧸ ρ.ker) V := ρ.ofQuotient ρ.ker
  have hτ (g : G) : τ g = ρ g := LinearMap.ext (ρ.ofQuotient_coe_apply ρ.ker g)
  obtain ⟨_, ⟨_⟩⟩ := exists_fintype_invertible_card_quotient_ker h
  let e := ρ.dualInvariantsEquivOfProjection (p := τ.averageMap)
    (invariants_ofQuotient ρ ρ.ker ▸ τ.isProj_averageMap)
    (fun g v ↦ by rw [← hτ]; exact LinearMap.congr_fun (τ.averageMap_comp_ρ _) v)
    fun ψ hψ v ↦ by
      refine TauCeti.Representation.apply_averageMap_of_mem_invariants_dual
        (TauCeti.Representation.mem_invariants_dual_iff.2 fun q u ↦ ?_) v
      induction q using QuotientGroup.induction_on with
      | H g => rw [hτ]; exact TauCeti.Representation.apply_of_mem_invariants_dual hψ g u
  have he : ρ.invariants.dualRestrict ∘ₗ ρ.dual.invariants.subtype = e.toLinearMap := by
    ext ψ v
    simp [e, Submodule.dualRestrict_apply]
  rw [he]
  exact e.bijective

end Representation
