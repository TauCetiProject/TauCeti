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

For a local ring `O` with finite residue field of cardinality `q = Nat.card (ResidueField O)` and
an element `π : O` such that `maximalIdeal O ≤ Ideal.span {π}`, any `O`-algebra `A` in which `π`
maps to `0` carries an `O`-algebra endomorphism `a ↦ a ^ q`. This parallels Mathlib's
`FiniteField.frobeniusAlgHom`, working relative to `O` rather than over the residue field itself.

## Main definitions

* `TauCeti.IsLocalRing.frobeniusAlgHom`: when `maximalIdeal O ≤ Ideal.span {π}` and
  `algebraMap O A π = 0`, the `O`-algebra endomorphism `a ↦ a ^ q` of `A`, where
  `q = Nat.card (ResidueField O)`.
* `TauCeti.IsLocalRing.frobeniusAlgEquiv`: when `maximalIdeal O ≤ Ideal.span {π}`,
  `algebraMap O A π = 0`, and `a ↦ a ^ q` is bijective on `A`, `frobeniusAlgHom` as an
  `O`-algebra automorphism of `A`.
-/

public section

noncomputable section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  {A : Type*} [CommRing A] [Algebra O A]

local notation "q" => Nat.card (ResidueField O)

/-- When `maximalIdeal O ≤ Ideal.span {π}` and `π` maps to `0` in `A`, raising to the `q`-th
power (where `q = Nat.card (ResidueField O)`) is an `O`-algebra endomorphism of `A`. -/
def frobeniusAlgHom (hπm : maximalIdeal O ≤ Ideal.span {π}) (hπ : algebraMap O A π = 0) :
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
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hπm hpO)
    have hpA : (p : A) = 0 := by
      have := congrArg (algebraMap O A) hc
      simpa [hπ] using this
    have hq : q = p ^ (n : ℕ) := by simpa [Nat.card_eq_fintype_card] using hcard
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp a b (n : ℕ)
    rw [hq, hr, hpA, zero_mul, zero_mul, zero_mul, add_zero]
  commutes' r := by
    have : Fintype (ResidueField O) := Fintype.ofFinite _
    have hres : residue O (r ^ q - r) = 0 := by
      rw [map_sub, map_pow, sub_eq_zero]
      simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card (residue O r)
    rw [residue_eq_zero_iff] at hres
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hπm hres)
    have h := congrArg (algebraMap O A) hc
    simpa [sub_eq_zero, hπ] using h

/-- `frobeniusAlgHom` sends `a` to `a ^ q`, where `q = Nat.card (ResidueField O)`. -/
@[simp]
theorem frobeniusAlgHom_apply (hπm : maximalIdeal O ≤ Ideal.span {π}) (hπ : algebraMap O A π = 0)
    (a : A) : frobeniusAlgHom hπm hπ a = a ^ q :=
  (rfl)

/-- When `maximalIdeal O ≤ Ideal.span {π}`, `π` maps to `0` in `A`, and `a ↦ a ^ q` is
bijective on `A`, `frobeniusAlgHom` promotes to an `O`-algebra automorphism of `A`. -/
def frobeniusAlgEquiv (hπm : maximalIdeal O ≤ Ideal.span {π}) (hπ : algebraMap O A π = 0)
    (hq : Function.Bijective (fun a : A ↦ a ^ q)) : A ≃ₐ[O] A :=
  AlgEquiv.ofBijective (frobeniusAlgHom hπm hπ) hq

/-- `frobeniusAlgEquiv` sends `a` to `a ^ q`, where `q = Nat.card (ResidueField O)`. -/
@[simp]
theorem frobeniusAlgEquiv_apply (hπm : maximalIdeal O ≤ Ideal.span {π})
    (hπ : algebraMap O A π = 0) (hq : Function.Bijective (fun a : A ↦ a ^ q)) (a : A) :
    frobeniusAlgEquiv hπm hπ hq a = a ^ q :=
  (rfl)

/-- Raising `(frobeniusAlgEquiv hπm hπ hq).symm a` to the `q`-th power recovers `a`. -/
@[simp]
theorem pow_frobeniusAlgEquiv_symm_apply (hπm : maximalIdeal O ≤ Ideal.span {π})
    (hπ : algebraMap O A π = 0) (hq : Function.Bijective (fun a : A ↦ a ^ q)) (a : A) :
    ((frobeniusAlgEquiv hπm hπ hq).symm a) ^ q = a :=
  (frobeniusAlgEquiv hπm hπ hq).apply_symm_apply a

end TauCeti.IsLocalRing
