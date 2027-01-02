/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Explicit sections of finite residue maps

Suppose a surjective ring map onto a finite field of cardinality q has
kernel annihilated elementwise by the q^n-th power map. In equal characteristic
this power map factors through the residue map, giving the unique ring section.
The exponent bound is pointwise and does not require a finitely generated kernel.

## Source

Adapted from `Quintic.Counting.Curvilinear.finite_residue_unique_section` in the Igusa
formalization (`Quintic/Counting/FiniteResidueCoefficientField.lean`). Here the exponent is
specified explicitly, and the bound is imposed on individual kernel elements.
-/

public section

namespace FiniteField

variable {A F : Type*} [CommRing A] [Field F] [Finite F]

/-- When each kernel element has vanishing q ^ n-th power, the unique section sends
the image of any element to the q ^ n-th power of that element, where q is the
cardinality of the field. This formula is independent of the choice of lift. -/
theorem exists_section_pow_card_pow_of_pow_eq_zero_on_ker (p : ℕ) [ExpChar A p] [CharP F p]
    (ev : A →+* F) (hs : Function.Surjective ev) (n : ℕ)
    (hn : ∀ a ∈ RingHom.ker ev, a ^ (Nat.card F ^ n) = 0) :
    ∃ s : F →+* A, ev.comp s = RingHom.id F ∧
      (∀ a, s (ev a) = a ^ (Nat.card F ^ n)) ∧
      ∀ t : F →+* A, ev.comp t = RingHom.id F → t = s := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hn ⊢
  obtain ⟨d, _, hd⟩ := FiniteField.card F p
  let q := Fintype.card F
  let f := iterateFrobenius A p ((d : ℕ) * n)
  have hf (a : A) : f a = a ^ (q ^ n) := by
    simp only [f, iterateFrobenius_def]
    rw [pow_mul, ← hd]
  have hK : RingHom.ker ev ≤ RingHom.ker f := by
    intro a ha
    exact RingHom.mem_ker.mpr ((hf a).trans (hn a ha))
  let s := ev.liftOfSurjective hs ⟨f, hK⟩
  have hS (a : A) : s (ev a) = f a :=
    ev.liftOfSurjective_comp_apply hs ⟨f, hK⟩ a
  have hh : ev.comp s = RingHom.id F := by
    ext b
    obtain ⟨a, rfl⟩ := hs b
    rw [RingHom.comp_apply, RingHom.id_apply, hS, hf, map_pow]
    exact FiniteField.pow_card_pow n _
  refine ⟨s, hh, fun a => (hS a).trans (hf a), ?_⟩
  intro t ht
  ext b
  have hb : ev (t b) = b := by
    simpa only [RingHom.comp_apply, RingHom.id_apply] using DFunLike.congr_fun ht b
  calc
    t b = (t b) ^ (q ^ n) := by rw [←map_pow, FiniteField.pow_card_pow]
    _ = f (t b) := (hf _).symm
    _ = s b := by rw [←hS, hb]

end FiniteField
