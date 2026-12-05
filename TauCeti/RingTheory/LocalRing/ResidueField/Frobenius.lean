/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius on algebras over a local ring

For a local ring `O` with finite residue field of cardinality `q = Nat.card (ResidueField O)`,
any `O`-algebra `A` in which every element of `maximalIdeal O` maps to `0` carries an
`O`-algebra endomorphism `a ↦ a ^ q`. This parallels Mathlib's `FiniteField.frobeniusAlgHom`,
working relative to `O` rather than over the residue field itself.

## Main definitions

* `TauCeti.IsLocalRing.frobeniusAlgHom`: when every element of `maximalIdeal O` maps to `0` in
  `A`, the `O`-algebra endomorphism `a ↦ a ^ q` of `A`, where `q = Nat.card (ResidueField O)`.
* `TauCeti.IsLocalRing.frobeniusAlgEquiv`: when every element of `maximalIdeal O` maps to `0` in
  `A` and `a ↦ a ^ q` is bijective on `A`, `frobeniusAlgHom` as an `O`-algebra automorphism of
  `A`.
-/

public section

noncomputable section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "q" => Nat.card (ResidueField O)

/-- When every element of `maximalIdeal O` maps to `0` in `A`, raising to the `q`-th power
(where `q = Nat.card (ResidueField O)`) is an `O`-algebra endomorphism of `A`. -/
def frobeniusAlgHom (h : ∀ r ∈ maximalIdeal O, algebraMap O A r = 0) :
    A →ₐ[O] A where
  toFun a := a ^ q
  map_one' := one_pow _
  map_mul' a b := mul_pow a b _
  map_zero' := zero_pow Nat.card_pos.ne'
  map_add' a b := by
    have : Fintype (ResidueField O) := Fintype.ofFinite _
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' (ResidueField O)
    have hpO : (p : O) ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    have hpA : (p : A) = 0 := by simpa using h p hpO
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp a b (n : ℕ)
    simp [hcard, hr, hpA]
  commutes' r := by
    have : Fintype (ResidueField O) := Fintype.ofFinite _
    have hres : r ^ q - r ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
      simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card (residue O r)
    simpa [sub_eq_zero] using h _ hres

/-- `frobeniusAlgHom` sends `a` to `a ^ q`, where `q = Nat.card (ResidueField O)`. -/
@[simp]
theorem frobeniusAlgHom_apply (h : ∀ r ∈ maximalIdeal O, algebraMap O A r = 0) (a : A) :
    frobeniusAlgHom h a = a ^ q :=
  (rfl)

/-- When every element of `maximalIdeal O` maps to `0` in `A` and `a ↦ a ^ q` is bijective on
`A`, `frobeniusAlgHom` promotes to an `O`-algebra automorphism of `A`. -/
def frobeniusAlgEquiv (h : ∀ r ∈ maximalIdeal O, algebraMap O A r = 0)
    (hq : Function.Bijective (fun a : A ↦ a ^ q)) : A ≃ₐ[O] A :=
  AlgEquiv.ofBijective (frobeniusAlgHom h) hq

/-- `frobeniusAlgEquiv` sends `a` to `a ^ q`, where `q = Nat.card (ResidueField O)`. -/
@[simp]
theorem frobeniusAlgEquiv_apply (h : ∀ r ∈ maximalIdeal O, algebraMap O A r = 0)
    (hq : Function.Bijective (fun a : A ↦ a ^ q)) (a : A) :
    frobeniusAlgEquiv h hq a = a ^ q :=
  (rfl)

/-- Raising `(frobeniusAlgEquiv h hq).symm a` to the `q`-th power recovers `a`. -/
@[simp]
theorem pow_frobeniusAlgEquiv_symm_apply (h : ∀ r ∈ maximalIdeal O, algebraMap O A r = 0)
    (hq : Function.Bijective (fun a : A ↦ a ^ q)) (a : A) :
    ((frobeniusAlgEquiv h hq).symm a) ^ q = a :=
  (frobeniusAlgEquiv h hq).apply_symm_apply a

end TauCeti.IsLocalRing
