/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# The irreducible representations of `S₃` in characteristic zero

Over any field of characteristic zero, the irreducible finite-dimensional representations of
`S₃ = Equiv.Perm (Fin 3)` are the trivial representation, the sign representation and the standard
representation. The field need not be algebraically closed, nor contain a primitive cube root of
unity. The proof pairs the character `χ` of an irreducible representation with
`1 + sgn + 2 χ_std`, which is the regular character, equal to `6` at the identity and `0` elsewhere:
if the representation were equivalent to none of the three, then `6 χ(1)` would be `0`.

In characteristic `3` and `2` the irreducible representations are given by
`Representation.IsIrreducible.nonempty_equiv_trivial_or_sign_perm_fin_three` and
`Representation.IsIrreducible.nonempty_equiv_trivial_or_standard_perm_fin_three`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, §1.3 and §2.3.
-/

public section

namespace Representation

open TauCeti

universe u

variable {k : Type u} {V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **The irreducible representations of `S₃` over a field of characteristic zero** are the trivial,
the sign and the standard representation. -/
theorem IsIrreducible.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three
    {ρ : Representation k (Equiv.Perm (Fin 3)) V} (hρ : ρ.IsIrreducible) :
    Nonempty (ρ.Equiv (trivial k (Equiv.Perm (Fin 3)) k)) ∨
      Nonempty (ρ.Equiv (ofLinearCharacter (signLinearCharacter k (Fin 3)))) ∨
        Nonempty (ρ.Equiv (standardRepresentation k (Fin 3))) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have := isIrreducible_standardRepresentation_fin_three (k := k) (by norm_num)
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have hpair {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k (Equiv.Perm (Fin 3)) W) [σ.IsIrreducible] (he : IsEmpty (ρ.Equiv σ)) :
      ∑ g, ρ.character g * σ.character g⁻¹ = 0 := by
    have : IsEmpty (σ.Equiv ρ) := ⟨fun e ↦ he.false e.symm⟩
    have h := card_inv_mul_sum_char_mul_char_eq_finrank σ ρ
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Invertible.ne_zero _))
  -- `1 + sgn + 2 χ_std` is the regular character.
  have hreg (g : Equiv.Perm (Fin 3)) :
      (trivial k (Equiv.Perm (Fin 3)) k).character g⁻¹ +
        (ofLinearCharacter (signLinearCharacter k (Fin 3))).character g⁻¹ +
          2 * (standardRepresentation k (Fin 3)).character g⁻¹ = if g = 1 then 6 else 0 := by
    rw [char_standardRepresentation_fin_three, char_ofLinearCharacter, ← ofLinearCharacter_one,
      char_ofLinearCharacter, Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
    · by_cases h1 : g = 1 <;> norm_num [h1, hg, inv_eq_one]
    · have h1 : g ≠ 1 := by rintro rfl; simp at hg
      norm_num [h1, hg, inv_eq_one]
  have hsum : ∑ g, ρ.character g * (if g = 1 then (6 : k) else 0) = 0 := by
    simp_rw [← hreg, mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : k), ← Finset.mul_sum,
      hpair _ h1, hpair _ h2, hpair _ h3]
    simp
  have := hρ.nontrivial
  simp [Module.finrank_pos.ne'] at hsum

end Representation
