/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A nilpotent residue extension in equal characteristic has a unique
finite coefficient field, obtained by a sufficiently high Frobenius power. -/

public section

namespace FiniteField

variable {A F : Type*} [CommRing A] [Field F] [Finite F]

/-- The coefficient field of a nilpotent thickening in equal characteristic is
unique. When each kernel element has vanishing q ^ n-th power, the section sends
the image of any element to the q ^ n-th power of that element, where q is the
cardinality of the field. This formula is independent of the choice of lift. -/
theorem exists_section_pow_card_of_pow_eq_zero_on_ker (p : ℕ) [ExpChar A p] [CharP F p]
    (ev : A →+* F) (hs : Function.Surjective ev) (n : ℕ)
    (hn : ∀ a ∈ RingHom.ker ev, a ^ (Nat.card F ^ n) = 0) :
    ∃ s : F →+* A, ev.comp s = RingHom.id F ∧
      (∀ a, s (ev a) = a ^ (Nat.card F ^ n)) ∧
      ∀ t : F →+* A, ev.comp t = RingHom.id F → t = s := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hn ⊢
  let I := RingHom.ker ev
  obtain ⟨d, _, hd⟩ := FiniteField.card F p
  let q := Fintype.card F
  let f := iterateFrobenius A p ((d : ℕ) * n)
  have hf (a : A) : f a = a ^ (q ^ n) := by
    change a ^ (p ^ ((d : ℕ) * n)) = a ^ (q ^ n)
    rw [pow_mul, ← hd]
  have hK : I ≤ RingHom.ker f := by
    intro a ha
    exact RingHom.mem_ker.mpr ((hf a).trans (hn a ha))
  let E := RingHom.quotientKerEquivOfSurjective hs
  let s := (Ideal.Quotient.lift I f hK).comp E.symm.toRingHom
  have hS (a : A) : s (ev a) = f a := by
    have hE : E (Ideal.Quotient.mk I a) = ev a := rfl
    change Ideal.Quotient.lift I f hK (E.symm (ev a)) = f a
    rw [←hE, E.symm_apply_apply]
    rfl
  have hh : ev.comp s = RingHom.id F := by
    ext b
    obtain ⟨a, rfl⟩ := hs b
    change ev (s (ev a)) = ev a
    rw [hS, hf, map_pow]
    exact FiniteField.pow_card_pow n _
  refine ⟨s, hh, fun a => (hS a).trans (hf a), ?_⟩
  intro t ht
  ext b
  have hb : ev (t b) = b := DFunLike.congr_fun ht b
  calc
    t b = (t b) ^ (q ^ n) := by rw [←map_pow, FiniteField.pow_card_pow]
    _ = f (t b) := (hf _).symm
    _ = s b := by rw [←hS, hb]

end FiniteField
