/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet

/-!
# Algebraic submonoids of groups

The descending chain condition on algebraic sets gives equality when a left
translate of a set lies inside it. This gives inverses in an algebraic submonoid.
-/

public section

open Set

namespace TauCeti.IsAlgebraicSet

variable {G ι R : Type*} [Group G] [CommSemiring R] {c : G → ι → R}
  {M : Set G} (hM : IsAlgebraicSet c M) (ha : HasAlgebraicTranslates c)

include hM ha

/-- A right translation has algebraic preimages of algebraic sets. -/
theorem preimage_mul_right (b : G) : IsAlgebraicSet c ((· * b) ⁻¹' M) := by
  simpa only [one_mul] using TauCeti.hasAlgebraicTranslates_iff.mp ha _ hM 1 b

/-- Left translation preserves algebraic sets. -/
theorem image_mul_left (a : G) : IsAlgebraicSet c ((a * ·) '' M) := by
  have he : (a * ·) '' M = (fun y ↦ a⁻¹ * y * 1) ⁻¹' M := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa using hb
    · intro hy
      exact ⟨_, hy, by simp⟩
  rw [he]
  exact TauCeti.hasAlgebraicTranslates_iff.mp ha _ hM _ _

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
