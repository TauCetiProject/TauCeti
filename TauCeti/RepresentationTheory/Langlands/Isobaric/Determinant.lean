/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Isobaric.Twists
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Multiset.Involution

/-!
# Determinants of formal isobaric sums

At a fixed argument, write `ω a` for the central character of a cuspidal label and
`t a` for its half-step twist factor, including the rank of the label. The doubled
exponents in each string sum to zero. Thus the central character of the expansion
depends only on the original characters and the block dimensions. For a self-dual sum with
inverse characters on dual labels, paired blocks cancel and only self-dual blocks of odd
dimension contribute.

See C. P. Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, §2.3, (2.3.1), and J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, §1.4.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α G : Type*}

/-- Each occurrence of a block contributes its central character raised to the
dimension of its Arthur factor. Repeated occurrences encode multiplicity. -/
def parameterDeterminant [CommMonoid G] (ω : α → G) (s : Multiset (α × ℕ)) : G :=
  (s.map fun p => ω p.1 ^ (p.2 + 1)).prod

/-- The determinant as the product of the block contributions. -/
theorem parameterDeterminant_def [CommMonoid G] (ω : α → G) (s : Multiset (α × ℕ)) :
    parameterDeterminant ω s = (s.map fun p => ω p.1 ^ (p.2 + 1)).prod := (rfl)

/-- The empty parameter has trivial determinant. -/
@[simp] theorem parameterDeterminant_zero [CommMonoid G] (ω : α → G) :
    parameterDeterminant ω 0 = 1 := by
  simp [parameterDeterminant]

/-- A simple parameter contributes a single character power. -/
@[simp] theorem parameterDeterminant_singleton [CommMonoid G] (ω : α → G) (p : α × ℕ) :
    parameterDeterminant ω {p} = ω p.1 ^ (p.2 + 1) := by
  simp [parameterDeterminant]

/-- Adjoining one block multiplies the determinant by its character power. -/
@[simp] theorem parameterDeterminant_cons [CommMonoid G] (ω : α → G) (p : α × ℕ)
    (s : Multiset (α × ℕ)) :
    parameterDeterminant ω (p ::ₘ s) = ω p.1 ^ (p.2 + 1) * parameterDeterminant ω s := by
  simp [parameterDeterminant]

/-- The determinant takes formal sums to products. -/
@[simp] theorem parameterDeterminant_add [CommMonoid G] (ω : α → G)
    (s u : Multiset (α × ℕ)) :
    parameterDeterminant ω (s + u) = parameterDeterminant ω s * parameterDeterminant ω u := by
  simp [parameterDeterminant]

/-- Multiplicity raises the determinant to the corresponding power. -/
@[simp] theorem parameterDeterminant_nsmul [CommMonoid G] (ω : α → G) (n : ℕ)
    (s : Multiset (α × ℕ)) :
    parameterDeterminant ω (n • s) = parameterDeterminant ω s ^ n := by
  simp only [parameterDeterminant, Multiset.map_nsmul, prod_nsmul]

/-- Relabelling blocks pulls back the character assignment. -/
@[simp] theorem parameterDeterminant_map [CommMonoid G] {β : Type*} (ω : β → G)
    (d : α → β) (s : Multiset (α × ℕ)) :
    parameterDeterminant ω (s.map (Prod.map d id)) = parameterDeterminant (ω ∘ d) s := by
  simp [parameterDeterminant]

/-- Applying a monoid homomorphism to the determinant transforms each central character. -/
@[simp] theorem map_parameterDeterminant [CommMonoid G] {H F : Type*} [CommMonoid H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) (ω : α → G) (s : Multiset (α × ℕ)) :
    f (parameterDeterminant ω s) = parameterDeterminant (f ∘ ω) s := by
  simp only [parameterDeterminant_def, map_multiset_prod, map_map, Function.comp_def, map_pow]

/-- For quadratic central characters, retain one factor per odd-dimensional block. The second
coordinate is the dimension minus one, so these are the blocks where it is even. -/
theorem parameterDeterminant_of_sq_eq_one [CommMonoid G] (ω : α → G)
    {s : Multiset (α × ℕ)} (hω : ∀ p ∈ s, ω p.1 ^ 2 = 1) :
    parameterDeterminant ω s =
      ((s.filter fun p => p.2 % 2 = 0).map fun p => ω p.1).prod := by
  rw [parameterDeterminant_def, prod_map_filter]
  congr 1
  refine map_congr rfl fun p hp => ?_
  rw [pow_eq_pow_mod _ (hω p hp), ← pow_boole]
  congr 1
  split <;> omega

/-- Evaluate the determinant as a product over all labelled twists. The twist
factor can vary with the label, allowing blocks of different ranks. -/
theorem prod_map_isobaricTwists [CommGroup G] (ω t : α → G) (s : Multiset (α × ℕ)) :
    ((isobaricTwists s).map fun p => ω p.1 * t p.1 ^ p.2).prod =
      parameterDeterminant ω s := by
  rw [isobaricTwists_def, Multiset.map_bind, Multiset.prod_bind, parameterDeterminant_def]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  rw [map_map, Function.comp_def]
  have h : ((twistString p.2).map fun k => t p.1 ^ k).prod = 1 := by
    simpa using Finset.prod_zpow_eq_zpow_sum
      ⟨twistString p.2, nodup_twistString p.2⟩ (t p.1) id
  simp [prod_map_mul, h, pow_succ']

/-- The dual determinant is the inverse of the transformed determinant.
The endomorphism can act by conjugation on character values. -/
theorem parameterDeterminant_map_eq_inv [DivisionCommMonoid G] (ω : α → G) (d : α → α)
    (σ : G →* G) {s : Multiset (α × ℕ)}
    (hω : ∀ p ∈ s, ω (d p.1) = (σ (ω p.1))⁻¹) :
    parameterDeterminant ω (s.map (Prod.map d id)) = (σ (parameterDeterminant ω s))⁻¹ := by
  rw [parameterDeterminant_map, map_parameterDeterminant, parameterDeterminant_def,
    parameterDeterminant_def, ← prod_map_inv]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  simp [hω p hp]

/-- A conjugate self-dual parameter has determinant of norm one. -/
theorem parameterDeterminant_mul_map_eq_one [CommGroup G] (ω : α → G) (d : α → α)
    (σ : G →* G) {s : Multiset (α × ℕ)} (hs : s.map (Prod.map d id) = s)
    (hω : ∀ p ∈ s, ω (d p.1) = (σ (ω p.1))⁻¹) :
    parameterDeterminant ω s * σ (parameterDeterminant ω s) = 1 := by
  have h := parameterDeterminant_map_eq_inv ω d σ hω
  rw [hs] at h
  exact eq_inv_iff_mul_eq_one.mp h

/-- A self-dual sum has quadratic determinant when dual labels carry inverse
characters. Only the labels occurring in the sum need this compatibility. -/
theorem parameterDeterminant_sq_eq_one [CommGroup G] (ω : α → G) (d : α → α)
    {s : Multiset (α × ℕ)} (hs : s.map (Prod.map d id) = s)
    (hω : ∀ p ∈ s, ω (d p.1) = (ω p.1)⁻¹) :
    parameterDeterminant ω s ^ 2 = 1 := by
  rw [sq]
  exact parameterDeterminant_mul_map_eq_one ω d (MonoidHom.id G) hs hω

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
