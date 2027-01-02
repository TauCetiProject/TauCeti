/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.TwistedMap
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.Ideal.Operations

/-!
# Factorization of the twisted prism map modulo p

For an oriented prism with ideal `I`, the reduction of the twisted map
factors through the Frobenius map from `A/(p,I)` to `A/(p,I^p)`.
-/

public noncomputable section

namespace TauCeti.Prism

open periodPDEnvelopeOfIdeal

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (P : Prism p A)

local notation "J" => Ideal.span {(p : A)}
local notation "K" => Ideal.span {(p : A)} ⊔ P.ideal ^ p

/-- The middle arrow in the factorization in Bhatt–Scholze, Construction 6.1. -/
def frobeniusModIdealPow : A ⧸ (J ⊔ P.ideal) →+* A ⧸ (K) :=
  Ideal.frobeniusQuot _ _ p (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    fun _ hx ↦ Ideal.sup_pow_le_sup_pow_right _ _ p (Ideal.pow_mem_pow hx p)

@[simp]
theorem frobeniusModIdealPow_mk (a : A) :
    P.frobeniusModIdealPow (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ^ p) := by
  rw [frobeniusModIdealPow, Ideal.frobeniusQuot_mk]

variable [Algebra ℤ_[p] A] {P}

local notation "B" => Completion p P.ideal
local notation "L" => Ideal.span {(p : B)}

namespace Orientation

/-- The structure map carries `I^p` into `pB`. -/
theorem map_pow_le_span_natCast (d : P.Orientation) :
    (P.ideal ^ p).map (algebraMap A B) ≤ L := by
  rw [Ideal.map_pow, congrArg (Ideal.map (algebraMap A B)) d.ideal_eq, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  exact P.pow_algebraMap_mem_span_natCast d.gen_mem

/-- The last arrow, induced by the untwisted structure map. -/
def toPDMod (d : P.Orientation) : A ⧸ (K) →+* B ⧸ L :=
  Ideal.quotientMap L (algebraMap A B)
    (sup_le Ideal.span_natCast_le_comap (Ideal.map_le_iff_le_comap.mp d.map_pow_le_span_natCast))

@[simp]
theorem toPDMod_mk (d : P.Orientation) (a : A) :
    d.toPDMod (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a) := by
  rw [toPDMod, Ideal.quotientMap_mk]

/-- The reduction of the twisted prism map is the composite of quotient,
relative Frobenius on the thickening and the untwisted map to the PD envelope. -/
theorem toCrystalline_mod_factorization (d : P.Orientation) :
    Ideal.quotientMap L P.toCrystalline.toRingHom (Ideal.span_natCast_le_comap (n := p)) =
      d.toPDMod.comp (P.frobeniusModIdealPow.comp
        (Ideal.Quotient.factor (show J ≤ J ⊔ P.ideal from le_sup_left))) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.factor_mk,
    frobeniusModIdealPow_mk, toPDMod_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  change (p : B) ∣ P.toCrystalline a - algebraMap A B (a ^ p)
  rw [toCrystalline_apply_eq, map_pow, add_sub_cancel_left]
  exact dvd_mul_right _ _

end Orientation

end TauCeti.Prism
