/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Isobaric.Determinant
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

/-- For quadratic central characters, retain one factor per odd-dimensional block. -/
theorem parameterDeterminant_of_sq_eq_one [CommMonoid G] (ω : α → G)
    {s : Multiset (α × ℕ)} (hω : ∀ p ∈ s, ω p.1 ^ 2 = 1) :
    parameterDeterminant ω s =
      ((s.filter fun p => p.2 % 2 = 0).map fun p => ω p.1).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [forall_mem_cons] at hω
    rw [parameterDeterminant_cons, ih hω.2, filter_cons]
    split
    · rw [show p.2 + 1 = 2 * (p.2 / 2) + 1 by omega, pow_succ, pow_mul, hω.1]
      simp
    · rw [show p.2 + 1 = 2 * ((p.2 + 1) / 2) by omega, pow_mul, hω.1]
      simp

/-- For a self-dual sum with inverse characters on dual labels, the determinant
is the product over self-dual labels in odd Arthur dimensions, with multiplicity. -/
theorem parameterDeterminant_of_selfDual [DecidableEq α] [CommGroup G]
    (ω : α → G) (d : α → α) {s : Multiset (α × ℕ)}
    (hd : ∀ p ∈ s, d (d p.1) = p.1) (hs : s.map (Prod.map d id) = s)
    (hω : ∀ p ∈ s, ω (d p.1) = (ω p.1)⁻¹) :
    parameterDeterminant ω s =
      (((s.filter fun p => d p.1 = p.1).filter fun p => p.2 % 2 = 0).map fun p => ω p.1).prod := by
  obtain ⟨t, u, ht₀, hu₀, rfl⟩ := (map_eq_self_iff_exists_eq_add_add_map
    (fun p hp => Prod.ext (hd p hp) rfl)).mp hs
  have ht : ∀ p ∈ t, d p.1 = p.1 := fun p hp => congrArg Prod.fst (ht₀ p hp)
  have hu : ∀ p ∈ u, d p.1 ≠ p.1 := fun p hp h => hu₀ p hp (Prod.ext h rfl)
  have htω : ∀ p ∈ t, ω p.1 ^ 2 = 1 := by
    intro p hp
    have h := hω p (by simp [hp])
    rw [ht p hp] at h
    rw [sq, ← eq_inv_iff_mul_eq_one]
    exact h
  have hv : ∀ p ∈ u.map (Prod.map d id), d p.1 ≠ p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    simp only [Prod.map_fst, hd q (by simp [hq])]
    exact (hu q hq).symm
  rw [parameterDeterminant_add, parameterDeterminant_add, mul_assoc,
    parameterDeterminant_map_eq_inv ω d (MonoidHom.id G) (fun p hp => hω p (by simp [hp])),
    MonoidHom.id_apply, mul_inv_cancel, mul_one, filter_add,
    filter_add (fun p : α × ℕ => d p.1 = p.1),
    filter_eq_self.mpr ht, filter_eq_nil.mpr hu, filter_eq_nil.mpr hv,
    Multiset.add_zero, Multiset.add_zero, parameterDeterminant_of_sq_eq_one ω htω]

end TauCeti.Langlands
