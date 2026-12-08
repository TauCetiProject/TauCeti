/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Constants of a derivation

The elements killed by a derivation of a commutative algebra form a subalgebra. The subalgebra
contains all `p`-th powers when `p` vanishes in the algebra. Localization at a constant commutes
with taking constants, even when the denominator is a zero divisor. In that case, an extra
power of the denominator clears the derivative of the numerator.

## References

* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*,
  Math. USSR Izv. 10 (1976), §1, [DOI 10.1070/IM1976v010n06ABEH001833].
-/

public section

namespace Derivation

open scoped nonZeroDivisors

section Constants

variable {R A M : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] (D : Derivation R A M)

/-- The subalgebra of elements killed by a derivation. -/
def constants : Subalgebra R A :=
  (LinearMap.ker D.toLinearMap).toSubalgebra D.map_one_eq_zero fun a b ha hb ↦ by
    simp only [LinearMap.mem_ker, Derivation.coeFn_coe] at ha hb ⊢
    simp [D.leibniz, ha, hb]

/-- An element lies in the constants exactly when the derivation kills it. -/
@[simp] theorem mem_constants {a : A} : a ∈ D.constants ↔ D a = 0 := (Iff.rfl)

/-- Every `p`-th power is a constant when `p` vanishes in the algebra. -/
theorem pow_mem_constants {p : ℕ} (hp : (p : A) = 0) (a : A) : a ^ p ∈ D.constants := by
  rw [mem_constants, D.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, hp, zero_smul]

/-- The `p`-th power map with codomain restricted to the constants. -/
def powToConstants (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0) : A →+* D.constants :=
  (TauCeti.powRingHom A p hp).codRestrict D.constants.toSubsemiring fun a ↦ by
    simpa only [TauCeti.powRingHom_apply, Subalgebra.mem_toSubsemiring]
      using D.pow_mem_constants hp a

/-- The map into the constants sends an element to its `p`-th power. -/
@[simp] theorem coe_powToConstants (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0) (a : A) :
    (D.powToConstants p hp a : A) = a ^ p :=
  TauCeti.powRingHom_apply hp a

end Constants

section Localization

variable {R A B : Type*} [CommRing R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B] (D : Derivation R A A) (E : Derivation R B B)

/-- A homomorphism intertwining two derivations induces a homomorphism of their constants. -/
def constantsMap (f : A →+* B) (hf : ∀ a, E (f a) = f (D a)) :
    D.constants →+* E.constants :=
  (f.comp (algebraMap D.constants A)).codRestrict E.constants.toSubsemiring fun a ↦
    (E.mem_constants).2 (by simp [hf, (D.mem_constants).1 a.property])

/-- The induced map on constants acts by the original homomorphism. -/
@[simp] theorem coe_constantsMap (f : A →+* B) (hf : ∀ a, E (f a) = f (D a))
    (a : D.constants) : (D.constantsMap E f hf a : B) = f a := (rfl)

/-- Taking constants commutes with localization away from a constant. The algebra map on
constants is induced by the algebra map of the original localization. -/
theorem isLocalizationAway_constants [Algebra A B] (s : D.constants)
    [IsLocalization.Away (s : A) B]
    (h : ∀ a, E (algebraMap A B a) = algebraMap A B (D a)) :
    letI := (D.constantsMap E (algebraMap A B) h).toAlgebra
    IsLocalization.Away s E.constants := by
  let := (D.constantsMap E (algebraMap A B) h).toAlgebra
  have hmap (a : D.constants) :
      (algebraMap D.constants E.constants a : B) = algebraMap A B (a : A) :=
    D.coe_constantsMap E (algebraMap A B) h a
  refine IsLocalization.Away.mk s ?_ (fun b ↦ ?_) (fun a b hab ↦ ?_)
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.Away.algebraMap_isUnit (S := B) (s : A))
    have hs : E (algebraMap A B (s : A)) = 0 := by
      rw [h, (D.mem_constants).1 s.property, map_zero]
    have hv' : v ∈ E.constants := by
      have hprod := E.leibniz (algebraMap A B (s : A)) v
      rw [hv, E.map_one_eq_zero, hs, smul_zero, add_zero] at hprod
      exact (E.mem_constants).2 <| (IsLocalization.Away.algebraMap_isUnit (S := B)
        (s : A)).smul_left_cancel.mp (hprod.symm.trans (smul_zero _).symm)
    exact isUnit_iff_exists_inv.mpr ⟨⟨v, hv'⟩, Subtype.ext (by simpa only [Subalgebra.coe_mul,
      hmap, Subalgebra.coe_one] using hv)⟩
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (s : A) (b : B)
    have hn : D ((s : A) ^ n) = 0 := by
      simp [D.leibniz_pow, (D.mem_constants).1 s.property]
    have hzero : algebraMap A B (D a) = 0 := by
      rw [← h, ← ha, ← map_pow, E.leibniz, h, hn, map_zero, (E.mem_constants).1 b.property]
      simp
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (s : A)
      (hzero.trans (map_zero (algebraMap A B)).symm)
    have hconst : (s : A) ^ m * a ∈ D.constants := by
      rw [mem_constants, D.leibniz, D.leibniz_pow, (D.mem_constants).1 s.property]
      simpa [smul_eq_mul] using hm
    refine ⟨n + m, ⟨(s : A) ^ m * a, hconst⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hmap, map_mul, map_pow]
    rw [pow_add, ← mul_assoc, ha, mul_comm]
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (s : A)
      (by simpa only [hmap] using congrArg Subtype.val hab)
    exact ⟨n, Subtype.ext hn⟩

end Localization

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

/-- Rescaling a derivation by a non-zero-divisor leaves its constants unchanged. -/
theorem constants_smul {a : A} (ha : a ∈ A⁰) : (a • D).constants = D.constants := by
  ext x
  simp only [mem_constants, smul_apply, smul_eq_mul, mul_left_mem_nonZeroDivisors_eq_zero_iff ha]

/-- The algebra of constants of a derivation of an integrally closed domain is integrally
closed. -/
instance [IsDomain A] [IsIntegrallyClosed A] : IsIntegrallyClosed D.constants := by
  let C := D.constants
  let K := FractionRing A
  let f : FractionRing C →ₐ[C] K :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId C K) (by
      intro x y h
      exact (FaithfulSMul.algebraMap_injective C A) ((IsFractionRing.injective A K) (by
        simpa only [Algebra.ofId_apply, IsScalarTower.algebraMap_apply C A K] using h)))
  refine (isIntegrallyClosed_iff (FractionRing C)).2 (fun {z} hz ↦ ?_)
  have hInt : IsIntegral A (f z) := (hz.map f).tower_top
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).1 ‹IsIntegrallyClosed A› hInt
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective C z
  have hc' : (c : A) ≠ 0 := Subtype.val_injective.ne
    (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have heq : a * (c : A) = (b : A) := by
    apply IsFractionRing.injective A K
    calc
      algebraMap A K (a * (c : A)) = f z * f (algebraMap C (FractionRing C) c) := by
        rw [map_mul, ha, f.commutes, IsScalarTower.algebraMap_apply C A K]
        rfl
      _ = algebraMap A K (b : A) := by
        have hmul := (div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc)).mp hbc
        rw [← map_mul, ← hmul, f.commutes, IsScalarTower.algebraMap_apply C A K]
        rfl
  have ha' : a ∈ D.constants := by
    have hD := congrArg D heq
    rw [D.leibniz, (D.mem_constants).1 b.property, (D.mem_constants).1 c.property, smul_zero,
      zero_add, smul_eq_mul] at hD
    exact (D.mem_constants).2 ((mul_eq_zero.mp hD).resolve_left hc')
  refine ⟨⟨a, ha'⟩, f.injective ?_⟩
  exact (f.commutes (⟨a, ha'⟩ : C)).trans ha

end Derivation
