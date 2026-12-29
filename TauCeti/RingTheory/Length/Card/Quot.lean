/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.RingTheory.Length

/-!
# Submodule indices and quotient lengths

Over a local ring, `Submodule.cardQuot_eq_pow_length` expresses a finite submodule index as a
power of the residue field cardinality. This converts local index counts to length counts.
Conversely, `Submodule.cardQuot_eq_pow_of_length_eq` computes the index of a submodule whose
quotient has finite length; when the residue field is finite,
`Submodule.length_quotient_eq_iff_cardQuot_eq_pow` characterises the colength by the index, and
`Submodule.sigmaLengthQuotientEquiv` sorts the submodules of finite index by the length of the
quotient.
-/

/-- Over a local ring whose residue field has `q` elements, a submodule whose quotient has finite
length `e` has index `q ^ e`. -/
public theorem Submodule.cardQuot_eq_pow_of_length_eq {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] {N : Submodule A M} {e : ℕ} (h : Module.length A (M ⧸ N) = e) :
    N.cardQuot = Nat.card (IsLocalRing.ResidueField A) ^ e := by
  rw [cardQuot_apply]
  exact TauCeti.natCard_eq_pow_of_length_eq h

/-- Over a local ring whose residue field is finite with `q` elements, the quotient by a
submodule has length `e` if and only if the submodule has index `q ^ e`. -/
public theorem Submodule.length_quotient_eq_iff_cardQuot_eq_pow {A M : Type*} [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [AddCommGroup M] [Module A M]
    {N : Submodule A M} (e : ℕ) :
    Module.length A (M ⧸ N) = e ↔ N.cardQuot = Nat.card (IsLocalRing.ResidueField A) ^ e := by
  rw [cardQuot_apply]
  exact TauCeti.length_eq_iff_natCard_eq_pow e

/-- Over a local ring whose residue field has `q` elements, a submodule of nonzero index has index
`q ^ ℓ`, where `ℓ` is the length of the quotient. -/
public theorem Submodule.cardQuot_eq_pow_length {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] {N : Submodule A M} (hN : N.cardQuot ≠ 0) :
    N.cardQuot = Nat.card (IsLocalRing.ResidueField A) ^ (Module.length A (M ⧸ N)).toNat := by
  rw [cardQuot_apply] at hN ⊢
  have := Nat.finite_of_card_ne_zero hN
  exact TauCeti.natCard_eq_pow_length_toNat

/-- Over a local ring whose residue field is finite, the submodules of finite index are exactly
those whose quotient has finite length: they correspond to the pairs of a natural number `e` and a
submodule whose quotient has length `e`. -/
public noncomputable def Submodule.sigmaLengthQuotientEquiv (A M : Type*) [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [AddCommGroup M] [Module A M] :
    (Σ e : ℕ, {N : Submodule A M // Module.length A (M ⧸ N) = e}) ≃
      {N : Submodule A M // N.cardQuot ≠ 0} where
  toFun N := ⟨N.2.val, by
    rw [cardQuot_eq_pow_of_length_eq N.2.property]
    exact pow_ne_zero _ Nat.card_pos.ne'⟩
  invFun N := ⟨(Module.length A (M ⧸ N.val)).toNat, N.val,
    (length_quotient_eq_iff_cardQuot_eq_pow _).2 (cardQuot_eq_pow_length N.property)⟩
  left_inv N := Sigma.subtype_ext (by simp [N.2.property]) rfl
  right_inv _ := rfl

@[simp]
public theorem Submodule.coe_sigmaLengthQuotientEquiv_apply {A M : Type*} [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [AddCommGroup M] [Module A M]
    (N : Σ e : ℕ, {N : Submodule A M // Module.length A (M ⧸ N) = e}) :
    (sigmaLengthQuotientEquiv A M N : Submodule A M) = N.2 :=
  (rfl)

@[simp]
public theorem Submodule.fst_sigmaLengthQuotientEquiv_symm_apply {A M : Type*} [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [AddCommGroup M] [Module A M]
    (N : {N : Submodule A M // N.cardQuot ≠ 0}) :
    ((sigmaLengthQuotientEquiv A M).symm N).1 = (Module.length A (M ⧸ N.val)).toNat :=
  (rfl)

@[simp]
public theorem Submodule.coe_snd_sigmaLengthQuotientEquiv_symm_apply {A M : Type*} [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [AddCommGroup M] [Module A M]
    (N : {N : Submodule A M // N.cardQuot ≠ 0}) :
    (((sigmaLengthQuotientEquiv A M).symm N).2 : Submodule A M) = N.val :=
  (rfl)
