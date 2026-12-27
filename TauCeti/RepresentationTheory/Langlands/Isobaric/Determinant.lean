/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import TauCeti.RepresentationTheory.Langlands.Isobaric.Twists
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Determinants of formal isobaric sums

At a fixed argument, write `ω a` for the central character of a cuspidal label and
`t a` for its half-step twist factor, including the rank of the label. The doubled
exponents in each string sum to zero. Thus the central character of the expansion
depends only on the original characters and the block dimensions.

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

/-- Evaluate the determinant as a product over all labelled twists. The twist
factor can vary with the label, allowing blocks of different ranks. -/
theorem prod_map_isobaricTwists [CommGroup G] (ω t : α → G) (s : Multiset (α × ℕ)) :
    ((isobaricTwists s).map fun p => ω p.1 * t p.1 ^ p.2).prod =
      parameterDeterminant ω s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [isobaricTwists_cons, map_add, prod_add, ih, map_map, Function.comp_def]
    have h : ((twistString p.2).map fun k => t p.1 ^ k).prod = 1 := by
      have he := Finset.prod_zpow_eq_zpow_sum
        ⟨twistString p.2, nodup_twistString p.2⟩ (t p.1) id
      change _ = t p.1 ^ ((twistString p.2).map id).sum at he
      simpa using he
    simp [prod_map_mul, h, pow_succ']

/-- The dual determinant is the inverse of the transformed determinant.
The endomorphism can act by conjugation on character values. -/
theorem parameterDeterminant_map_eq_inv [CommGroup G] (ω : α → G) (d : α → α)
    (σ : G →* G) {s : Multiset (α × ℕ)}
    (hω : ∀ p ∈ s, ω (d p.1) = (σ (ω p.1))⁻¹) :
    parameterDeterminant ω (s.map (Prod.map d id)) = (σ (parameterDeterminant ω s))⁻¹ := by
  rw [parameterDeterminant_map, parameterDeterminant, parameterDeterminant,
    ← prod_hom', ← prod_map_inv]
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

end TauCeti.Langlands
