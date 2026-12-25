/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis

import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The action of `(ℤ/N)ˣ` on power series modulo `(1 + X) ^ N - 1`

Let `O` be a commutative ring and `N` a positive integer. Write `u = 1 + X` in `O⟦X⟧`. Substituting
`X ↦ (1 + X) ^ a - 1` sends `u` to `u ^ a`, and modulo `u ^ N - 1` this depends only on `a` modulo
`N`. When `a` is prime to `N`, the image `u ^ a - 1` of `X` divides `u - 1 = X` modulo `u ^ N - 1`,
so the substitution extends to the ring `S ⧸ ((1 + X) ^ N - 1)` obtained by inverting `X`. This
file constructs the resulting action of `(ℤ/N)ˣ` by ring automorphisms.

For a complex oriented theory with multiplicative formal group, `u` is the class of a faithful
character of the cyclic group `C_N`, and the substitution is the effect of the automorphism
`g ↦ g ^ a` of `C_N`.

## Main definitions

* `TauCeti.CyclotomicQuotient.unitsRingAut`: the homomorphism from `(ℤ/N)ˣ` to the ring
  automorphisms of `S ⧸ ((1 + X) ^ N - 1)`.

## Main results

* `TauCeti.CyclotomicQuotient.algebraMap_frobeniusSubst_congr`: modulo `(1 + X) ^ N - 1`, the
  substitution `X ↦ (1 + X) ^ a - 1` depends only on `a` modulo `N`.
* `TauCeti.CyclotomicQuotient.unitsRingAut_algebraMap`,
  `TauCeti.CyclotomicQuotient.unitsRingAut_unitOfCoprime_algebraMap`: `a` acts on the class of a
  power series by the substitution `X ↦ (1 + X) ^ a - 1`.

## Implementation notes

The substitution is `PowerSeries.frobeniusSubst`, which is defined for every natural exponent. The
action is a homomorphism to `RingAut` rather than an instance, so that no scalar action of `(ℤ/N)ˣ`
is put on a quotient ring that may already carry one.
-/

public section

noncomputable section

open PowerSeries

namespace TauCeti.CyclotomicQuotient

variable {O : Type*} [CommRing O] (S : Type*) [CommRing S] [Algebra O⟦X⟧ S] (N : ℕ)

local notation "T" => S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + X) ^ N - 1)}

/-- The class of `1 + X` is an `N`-th root of unity modulo `(1 + X) ^ N - 1`. -/
theorem algebraMap_one_add_X_pow : algebraMap O⟦X⟧ T (1 + X) ^ N = 1 := by
  rw [← sub_eq_zero, ← map_pow, ← map_one (algebraMap O⟦X⟧ T), ← map_sub,
    ← Ideal.Quotient.mk_algebraMap]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

variable {S N}

/-- Modulo `(1 + X) ^ N - 1`, the substitution `X ↦ (1 + X) ^ a - 1` depends only on `a`
modulo `N`. -/
theorem algebraMap_frobeniusSubst_congr {a b : ℕ} (h : a ≡ b [MOD N]) (f : O⟦X⟧) :
    algebraMap O⟦X⟧ T (frobeniusSubst O a f) = algebraMap O⟦X⟧ T (frobeniusSubst O b f) := by
  have hd := sub_dvd_subst_sub_subst (hasSubst_one_add_X_pow_sub_one (R := O) a)
    (hasSubst_one_add_X_pow_sub_one b) f
  have hab : algebraMap O⟦X⟧ T ((1 + X) ^ a - 1 - ((1 + X) ^ b - 1)) = 0 := by
    rw [sub_sub_sub_cancel_right, (algebraMap O⟦X⟧ T).map_sub, (algebraMap O⟦X⟧ T).map_pow,
      (algebraMap O⟦X⟧ T).map_pow, sub_eq_zero]
    exact pow_eq_pow_of_modEq h (algebraMap_one_add_X_pow S N)
  rw [frobeniusSubst_apply, frobeniusSubst_apply, ← sub_eq_zero, ← (algebraMap O⟦X⟧ T).map_sub]
  exact zero_dvd_iff.1 (hab ▸ map_dvd (algebraMap O⟦X⟧ T) hd)

variable [IsLocalization.Away (X : O⟦X⟧) S]

/-- Two ring homomorphisms out of a quotient of the localization `S` of `O⟦X⟧` away from `X` are
equal if they agree on the classes of power series. -/
private theorem ringHom_ext {I : Ideal S} {R : Type*} [Semiring R] {φ ψ : S ⧸ I →+* R}
    (h : ∀ f : O⟦X⟧, φ (algebraMap _ _ f) = ψ (algebraMap _ _ f)) : φ = ψ :=
  Ideal.Quotient.ringHom_ext <| IsLocalization.ringHom_ext (.powers (X : O⟦X⟧)) <| RingHom.ext h

/-- For `a` prime to `N`, the substitution `X ↦ (1 + X) ^ a - 1` sends `X` to a unit. -/
private theorem isUnit_algebraMap_frobeniusSubst_X {a : ℕ} (ha : a.Coprime N) [NeZero N] :
    IsUnit ((algebraMap O⟦X⟧ T).comp (frobeniusSubst O a : O⟦X⟧ →+* O⟦X⟧) X) := by
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_of_coprime 1 ha (NeZero.ne N)
  have hX : IsUnit (algebraMap O⟦X⟧ T X) := by
    rw [← Ideal.Quotient.mk_algebraMap]
    exact (IsLocalization.Away.algebraMap_isUnit (X : O⟦X⟧)).map _
  refine isUnit_of_dvd_unit ?_ hX
  have h1 : algebraMap O⟦X⟧ T X = algebraMap O⟦X⟧ T (frobeniusSubst O (a * b) X) := by
    rw [algebraMap_frobeniusSubst_congr hb, frobeniusSubst_one, AlgHom.id_apply]
  rw [h1, RingHom.comp_apply, RingHom.coe_coe, frobeniusSubst_X, frobeniusSubst_X, pow_mul]
  exact map_dvd _ (sub_one_dvd_pow_sub_one _ _)

/-- The endomorphism of `S ⧸ ((1 + X) ^ N - 1)` induced by `X ↦ (1 + X) ^ a - 1`. -/
private def unitsEnd [NeZero N] (a : (ZMod N)ˣ) : T →+* T :=
  Ideal.Quotient.lift _
    (IsLocalization.Away.lift (X : O⟦X⟧)
      (isUnit_algebraMap_frobeniusSubst_X (ZMod.val_coe_unit_coprime a)))
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have h : frobeniusSubst O (a : ZMod N).val ((1 + X) ^ N - 1) =
          ((1 + X) ^ N) ^ (a : ZMod N).val - 1 := by
        rw [map_sub, map_pow, frobeniusSubst_one_add_X, map_one, pow_right_comm]
      rw [RingHom.map_mul, IsLocalization.Away.lift_eq, RingHom.comp_apply, RingHom.coe_coe, h,
        (algebraMap O⟦X⟧ T).map_sub, (algebraMap O⟦X⟧ T).map_pow, (algebraMap O⟦X⟧ T).map_pow,
        algebraMap_one_add_X_pow, one_pow, (algebraMap O⟦X⟧ T).map_one, sub_self, mul_zero])

private theorem unitsEnd_algebraMap [NeZero N] (a : (ZMod N)ˣ) (f : O⟦X⟧) :
    unitsEnd (S := S) a (algebraMap O⟦X⟧ T f) =
      algebraMap O⟦X⟧ T (frobeniusSubst O (a : ZMod N).val f) := by
  rw [← Ideal.Quotient.mk_algebraMap, unitsEnd, Ideal.Quotient.lift_mk,
    IsLocalization.Away.lift_eq, RingHom.comp_apply, RingHom.coe_coe]

private theorem unitsEnd_one [NeZero N] :
    unitsEnd (O := O) (S := S) (1 : (ZMod N)ˣ) = RingHom.id _ :=
  ringHom_ext fun f ↦ by
    rw [unitsEnd_algebraMap, algebraMap_frobeniusSubst_congr (b := 1), frobeniusSubst_one,
      AlgHom.id_apply, RingHom.id_apply]
    rw [← ZMod.natCast_eq_natCast_iff]
    simp

private theorem unitsEnd_mul [NeZero N] (a b : (ZMod N)ˣ) :
    unitsEnd (O := O) (S := S) (a * b) = (unitsEnd a).comp (unitsEnd b) :=
  ringHom_ext fun f ↦ by
    rw [RingHom.comp_apply, unitsEnd_algebraMap, unitsEnd_algebraMap, unitsEnd_algebraMap,
      frobeniusSubst_frobeniusSubst]
    refine algebraMap_frobeniusSubst_congr ?_ f
    rw [← ZMod.natCast_eq_natCast_iff]
    simp

variable (S N)

/-- **The action of `(ℤ/N)ˣ` on `S ⧸ ((1 + X) ^ N - 1)`**, where `S` is the localization of `O⟦X⟧`
away from `X`: the unit `a` acts by the substitution `X ↦ (1 + X) ^ a - 1`. -/
def unitsRingAut [NeZero N] : (ZMod N)ˣ →* RingAut T where
  toFun a := .ofRingHom (unitsEnd a) (unitsEnd a⁻¹)
    (by rw [← unitsEnd_mul, mul_inv_cancel, unitsEnd_one])
    (by rw [← unitsEnd_mul, inv_mul_cancel, unitsEnd_one])
  map_one' := RingEquiv.ext <| RingHom.congr_fun unitsEnd_one
  map_mul' a b := RingEquiv.ext <| RingHom.congr_fun (unitsEnd_mul a b)

/-- A unit `a` acts on the class of a power series by the substitution `X ↦ (1 + X) ^ a - 1`, where
the exponent is the representative of `a` in `[0, N)`. -/
@[simp]
theorem unitsRingAut_algebraMap [NeZero N] (a : (ZMod N)ˣ) (f : O⟦X⟧) :
    unitsRingAut S N a (algebraMap O⟦X⟧ T f) =
      algebraMap O⟦X⟧ T (frobeniusSubst O (a : ZMod N).val f) :=
  unitsEnd_algebraMap a f

/-- A natural number `a` prime to `N` acts on the class of a power series by the substitution
`X ↦ (1 + X) ^ a - 1`. -/
theorem unitsRingAut_unitOfCoprime_algebraMap [NeZero N] {a : ℕ} (ha : a.Coprime N) (f : O⟦X⟧) :
    unitsRingAut S N (ZMod.unitOfCoprime a ha) (algebraMap O⟦X⟧ T f) =
      algebraMap O⟦X⟧ T (frobeniusSubst O a f) := by
  rw [unitsRingAut_algebraMap]
  refine algebraMap_frobeniusSubst_congr ?_ f
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

end TauCeti.CyclotomicQuotient
