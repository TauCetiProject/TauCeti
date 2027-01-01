/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Isobaric.Determinant
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Involution

/-!
# Determinant test for self-dual Arthur sums

For the determinant condition on formal parameters of symplectic and even special
orthogonal groups, dual pairs cancel. Among the remaining blocks only those of odd
Arthur dimension contribute. The second coordinate stores the dimension minus one.

See J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §1.4.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α G : Type*}

/-- For a self-dual sum in which the characters of dual labels multiply to one, the determinant
is the product over self-dual labels in odd Arthur dimensions, with multiplicity. -/
theorem parameterDeterminant_of_selfDual [DecidableEq α] [CommMonoid G]
    (ω : α → G) (d : α → α) {s : Multiset (α × ℕ)}
    (hd : ∀ p ∈ s, d (d p.1) = p.1) (hs : s.map (Prod.map d id) = s)
    (hω : ∀ p ∈ s, ω p.1 * ω (d p.1) = 1) :
    parameterDeterminant ω s =
      (((s.filter fun p => d p.1 = p.1).filter fun p => p.2 % 2 = 0).map fun p => ω p.1).prod := by
  obtain ⟨t, u, ht₀, hu₀, rfl⟩ := (map_eq_self_iff_exists_eq_add_add_map
    (fun p hp => Prod.ext (hd p hp) rfl)).mp hs
  have ht : ∀ p ∈ t, d p.1 = p.1 := fun p hp => congrArg Prod.fst (ht₀ p hp)
  have hu : ∀ p ∈ u, d p.1 ≠ p.1 := fun p hp h => hu₀ p hp (Prod.ext h rfl)
  have htω : ∀ p ∈ t, ω p.1 ^ 2 = 1 := fun p hp => by
    simpa [ht p hp, sq] using hω p (by simp [hp])
  have hv : ∀ p ∈ u + u.map (Prod.map d id), d p.1 ≠ p.1 := by
    intro p hp
    obtain hp | hp := mem_add.mp hp
    · exact hu p hp
    · obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      simpa [hd q (by simp [hq])] using (hu q hq).symm
  have hpair : parameterDeterminant ω (u + u.map (Prod.map d id)) = 1 := by
    rw [parameterDeterminant_add, parameterDeterminant_map, parameterDeterminant_def,
      parameterDeterminant_def, ← prod_map_mul]
    refine (congrArg prod (map_congr rfl fun p hp => ?_)).trans prod_map_one
    rw [Function.comp_apply, ← mul_pow, hω p (by simp [hp]), one_pow]
  rw [Multiset.add_assoc, filter_add_eq_left_of_forall _ ht hv, parameterDeterminant_add, hpair,
    mul_one, parameterDeterminant_of_sq_eq_one ω htω]

end TauCeti.Langlands
