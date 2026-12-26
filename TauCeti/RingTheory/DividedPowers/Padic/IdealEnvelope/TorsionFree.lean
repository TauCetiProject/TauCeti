/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Maps from the rational divided power envelope into torsion-free rings

The subalgebra generated in `A[1/p]` by the fractions `x^n/n!` for `x ∈ I` has a
universal property against all rings without `p`-torsion. No regular sequence
hypothesis on the source ideal is needed for this restricted class of targets.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal

open scoped Nat

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [CommRing T] {I : Ideal A}

local notation "D" => periodPDEnvelopeOfIdeal p I

/-- Adjoining the divided powers of elements already divisible in every degree
does not enlarge the image of the base ring. -/
theorem eq_bot_of_le_factorialDvdPowIdeal (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] [Algebra ℤ_[p] A] {I : Ideal A} (hI : I ≤ factorialDvdPowIdeal A) :
    periodPDEnvelopeOfIdeal p I = ⊥ := by
  apply eq_bot_iff.mpr
  apply (periodPDEnvelopeOfIdeal_le_iff p I).mpr
  intro x hx n
  obtain ⟨y, hy⟩ := mem_factorialDvdPowIdeal.mp (hI hx) n
  refine Algebra.mem_bot.mpr ⟨y, ?_⟩
  rw [← map_pow, hy, map_mul, map_natCast,
    Ring.inverse_mul_cancel_left _ _ (PadicInt.isUnit_factorial_localizationAway p A n)]

/-- For a `p`-torsion-free base the preceding equality gives an algebra isomorphism. -/
def equivOfLeFactorialDvdPowIdeal (hp : IsSMulRegular A (p : A))
    (hI : I ≤ factorialDvdPowIdeal A) : D ≃ₐ[A] A :=
  (Subalgebra.equivOfEq _ _ (eq_bot_of_le_factorialDvdPowIdeal p hI)).trans <|
    Algebra.botEquivOfInjective <|
      (IsLocalization.Away.injective_iff_isRegular (p : A)).mpr
        (isLeftRegular_iff_isRegular.mp hp.isLeftRegular)

/-- Every element can be cleared by a power of `p`. -/
theorem exists_natCast_pow_mul_eq_algebraMap (x : D) :
    ∃ (n : ℕ) (a : A), (p : D) ^ n * x = algebraMap A D a := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : A)
    (x : Localization.Away (p : A))
  refine ⟨n, a, Subtype.ext ?_⟩
  rw [mul_comm, ← map_natCast (algebraMap A D) p]
  simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_algebraMap] using ha

/-- Ring maps to a `p`-torsion-free target are determined by the underlying base map. -/
theorem ringHom_ext_of_isSMulRegular (hT : IsSMulRegular T (p : T)) {g g' : D →+* T}
    (h : g.comp (algebraMap A D) = g'.comp (algebraMap A D)) : g = g' := by
  ext x
  obtain ⟨n, a, ha⟩ := exists_natCast_pow_mul_eq_algebraMap x
  apply (hT.pow n).isLeftRegular
  simpa only [RingHom.comp_apply, ← ha, map_mul, map_pow, map_natCast] using
    DFunLike.congr_fun h a

variable (hT : IsSMulRegular T (p : T)) (f : A →+* T)
  (hf : I ≤ (factorialDvdPowIdeal T).comap f)

/-- The extension into a `p`-torsion-free ring, using the envelope of its
factorially divisible ideal. -/
@[expose] def liftOfIsSMulRegular : D →+* T :=
  letI : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  (equivOfLeFactorialDvdPowIdeal hT le_rfl).toRingEquiv.toRingHom.comp
    (f.mapPeriodPDEnvelopeOfIdeal hf)

@[simp]
theorem liftOfIsSMulRegular_algebraMap (x : A) :
    liftOfIsSMulRegular hT f hf (algebraMap A D x) = f x := by
  let : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  rw [liftOfIsSMulRegular, RingHom.comp_apply, RingHom.mapPeriodPDEnvelopeOfIdeal_algebraMap]
  exact (equivOfLeFactorialDvdPowIdeal hT le_rfl).commutes (f x)

variable (I) in
/-- Restriction to the base ring identifies maps out of the rational envelope
with maps carrying `I` into the factorially divisible ideal. -/
@[expose] def ringHomEquivOfIsSMulRegular :
    (periodPDEnvelopeOfIdeal p I →+* T) ≃
      {f : A →+* T // I ≤ (factorialDvdPowIdeal T).comap f} where
  toFun g := ⟨g.comp (algebraMap A D), fun _ hx ↦
    map_mem_factorialDvdPowIdeal g
      ((dividedPowers p I).le_factorialDvdPowIdeal (algebraMap_mem_pdIdeal p I hx))⟩
  invFun f := liftOfIsSMulRegular hT f.val f.property
  left_inv _ := ringHom_ext_of_isSMulRegular hT (RingHom.ext fun x ↦
    liftOfIsSMulRegular_algebraMap hT _ _ x)
  right_inv _ := Subtype.ext (RingHom.ext fun x ↦ liftOfIsSMulRegular_algebraMap hT _ _ x)

end TauCeti.periodPDEnvelopeOfIdeal
