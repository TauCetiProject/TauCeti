/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Algebraic submonoids of groups

Multiplication extends from a subset to an algebraic set when every polynomial
that vanishes on the subset also vanishes on the algebraic set.
The descending chain condition on algebraic sets gives equality when a left
translate of a set lies inside it. This gives inverses in an algebraic submonoid.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti.IsAlgebraicSet

section Multiplication

variable {G ι R : Type*} [MulOneClass G] [CommSemiring R] {c : G → ι → R}

/-- Suppose translations have algebraic preimages, `M` is algebraic, and `S * S ⊆ M`.
If every polynomial that vanishes on `S` vanishes on `M`, then `M` is closed under multiplication.
The polynomial condition says that `M` lies in the Zariski closure of `S`. -/
theorem mul_mem_of_coordVanishingIdeal_le {M S : Set G} (hM : IsAlgebraicSet c M)
    (ha : HasAlgebraicTranslates c) (he : coordVanishingIdeal c S ≤ coordVanishingIdeal c M)
    (h : S * S ⊆ M) : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
  have extend {T : Set G} (ht : IsAlgebraicSet c T) (hs : S ⊆ T) : M ⊆ T :=
    ht.subset_of_coordVanishingIdeal_le ((coordVanishingIdeal_antitone c hs).trans he)
  intro a ha' b hb
  refine extend (hM.preimage_mul_right ha b) ?_ ha'
  intro x hx
  have ht : IsAlgebraicSet c ((x * ·) ⁻¹' M) := by
    simpa only [mul_one] using hasAlgebraicTranslates_iff.mp ha _ hM x 1
  exact extend ht (fun _ hy ↦ h (mul_mem_mul hx hy)) hb

end Multiplication

variable {G ι R : Type*} [Group G] [CommSemiring R] {c : G → ι → R}
  {M : Set G} (hM : IsAlgebraicSet c M) (ha : HasAlgebraicTranslates c)

include hM ha

/-- A left translate of an algebraic set contained in that set is equal
to it when the polynomial ring is Noetherian. -/
theorem image_mul_left_eq_of_mapsTo [IsNoetherianRing (MvPolynomial ι R)] {g : G}
    (hg : MapsTo (g * ·) M M) : (g * ·) '' M = M := by
  obtain ⟨S, -, -, ⟨a, rfl⟩, hmin⟩ := hM.exists_minimal
    (P := fun S ↦ ∃ a : G, S = (a * ·) '' M) ⟨1, by simp⟩
  have hs : (a * g * ·) '' M ⊆ (a * ·) '' M := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hg hy, (mul_assoc a g y).symm⟩
  have he := hmin _ hs (hM.image_mul_left ha _) ⟨_, rfl⟩
  refine Subset.antisymm hg.image_subset fun y hy ↦ ?_
  obtain ⟨b, hb, heq⟩ := (show a * y ∈ (a * g * ·) '' M from he.symm ▸ mem_image_of_mem _ hy)
  exact ⟨b, hb, mul_left_cancel ((mul_assoc a g b).symm.trans heq)⟩

/-- A multiplicatively closed algebraic set containing the identity also
contains the inverse of each element. -/
theorem inv_mem [IsNoetherianRing (MvPolynomial ι R)] (h1 : 1 ∈ M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) {g : G} (hg : g ∈ M) : g⁻¹ ∈ M := by
  have he := hM.image_mul_left_eq_of_mapsTo ha (g := g) (fun b ↦ hm g hg b)
  obtain ⟨b, hb, heq⟩ := (show 1 ∈ (g * ·) '' M by rwa [he])
  exact (eq_inv_of_mul_eq_one_right heq) ▸ hb

end TauCeti.IsAlgebraicSet
