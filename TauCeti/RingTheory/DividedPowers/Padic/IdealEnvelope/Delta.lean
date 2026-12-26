/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Completion
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Generators
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Frobenius and delta structures on the divided power envelope of an ideal

A Frobenius lift on the base extends to a Frobenius lift on the rational divided
power envelope. Indeed, the image of each relation is divisible by `p`, hence
so is the image of each of its positive divided powers. Checking on generators
also proves the Frobenius congruence. We obtain compatible delta structures on
the envelope and its completion for every ideal in a delta ring over the p-adics.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal

open DeltaRing Ideal

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (I : Ideal A)

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "P" => Ideal.span {(p : D)}

section Lift

variable (φ : A →+* A) (hφ : IsFrobeniusLift p φ)

include hφ in
/-- The lifted Frobenius sends a relation to a multiple of `p` in the envelope. -/
theorem algebraMap_frobeniusLift_mem_span_natCast {x : A} (hx : x ∈ I) :
    algebraMap A D (φ x) ∈ P := by
  have ha := pow_mem_span_natCast_of_mem_factorialDvdPowIdeal
    ((dividedPowers p I).le_factorialDvdPowIdeal (algebraMap_mem_pdIdeal p I hx)) hp.out.ne_zero
  have hb : algebraMap A D (φ x) - algebraMap A D x ^ p ∈ P := by
    rw [mem_span_singleton]
    simpa only [map_sub, map_pow, map_natCast] using map_dvd (algebraMap A D) (hφ.dvd_sub_pow x)
  simpa only [sub_add_cancel] using (P).add_mem hb ha

/-- The endomorphism extending the chosen Frobenius lift. -/
@[expose] def frobeniusLift : D →+* D :=
  φ.mapPeriodPDEnvelopeOfIdealOfMem fun _ hx ↦ by
    rw [pdIdeal_eq_sup]
    exact Ideal.mem_sup_right (algebraMap_frobeniusLift_mem_span_natCast p I φ hφ hx)

@[simp]
theorem frobeniusLift_algebraMap (a : A) :
    frobeniusLift p I φ hφ (algebraMap A D a) = algebraMap A D (φ a) :=
  φ.mapPeriodPDEnvelopeOfIdealOfMem_algebraMap _ _

/-- The full divided power ideal maps into `pD`. -/
theorem map_frobeniusLift_pdIdeal_le_span_natCast :
    (pdIdeal p I).map (frobeniusLift p I φ hφ) ≤ P := by
  rw [pdIdeal_eq_sup, Ideal.map_sup, sup_le_iff, Ideal.map_span, Set.image_singleton,
    map_natCast, Ideal.map_le_iff_le_comap, augmentationIdeal_le_iff]
  refine ⟨fun x n hn ↦ ?_, le_rfl⟩
  rw [mem_comap, frobeniusLift, RingHom.mapPeriodPDEnvelopeOfIdealOfMem_inclusion_dp]
  exact (isSubDPIdeal_span_singleton_natCast p I).dpow_mem n hn
    (algebraMap_frobeniusLift_mem_span_natCast p I φ hφ x.property)

/-- The extension acts by the absolute Frobenius after reduction modulo `p`. -/
theorem isFrobeniusLift_frobeniusLift : IsFrobeniusLift p (frobeniusLift p I φ hφ) := by
  have he : (Ideal.Quotient.mk P).comp (frobeniusLift p I φ hφ) =
      Ideal.Quotient.powMk p (mem_span_singleton_self _) := by
    refine ringHom_ext_of_dpow (p := p) (I := I) (T := D ⧸ P)
      (f := (Ideal.Quotient.mk P).comp (frobeniusLift p I φ hφ))
      (g := Ideal.Quotient.powMk p (mem_span_singleton_self (p : D))) ?_ ?_
    · intro a
      rw [RingHom.comp_apply, frobeniusLift_algebraMap, Ideal.Quotient.powMk_apply,
        Ideal.Quotient.eq, mem_span_singleton]
      simpa only [map_sub, map_pow, map_natCast] using map_dvd (algebraMap A D) (hφ.dvd_sub_pow a)
    · intro x n hn
      have hx := augmentationIdeal_le_pdIdeal p I
        (inclusion_dp_mem_augmentationIdeal p I x hn)
      rw [RingHom.comp_apply, Ideal.Quotient.powMk_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (map_frobeniusLift_pdIdeal_le_span_natCast p I φ hφ (mem_map_of_mem _ hx)),
        eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_span_natCast_of_mem_factorialDvdPowIdeal
        ((dividedPowers p I).le_factorialDvdPowIdeal hx) hp.out.ne_zero
  refine ⟨fun x ↦ ?_⟩
  have h := DFunLike.congr_fun he x
  rwa [RingHom.comp_apply, Ideal.Quotient.powMk_apply, Ideal.Quotient.eq, mem_span_singleton] at h

end Lift

omit hp in
private theorem regular_localization {B : Type*} [CommRing B]
    (S : Subalgebra B (Localization.Away (p : B))) : IsRegular (p : S) :=
  (Commute.isRegular_iff (Commute.all (p : S))).mpr
    (Subalgebra.isSMulRegular_natCast_localizationAway p S).isLeftRegular

/-- Regularity of `p` on the rational envelope. -/
theorem isRegular_natCast : IsRegular (p : D) :=
  regular_localization p D

variable [DeltaRing p A]

/-- The delta structure induced by the Frobenius on the envelope. -/
instance deltaRing : DeltaRing p D :=
  ofFrobeniusLift (isRegular_natCast p I) _
    (isFrobeniusLift_frobeniusLift p I (DeltaRing.frobenius p A)
      (isFrobeniusLift_frobenius p A))

/-- The inclusion into the rational envelope is a delta map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap A D) := by
  apply (isDeltaMap_iff_comp_frobenius (isRegular_natCast p I) _).mpr
  unfold deltaRing
  rw [frobenius_ofFrobeniusLift]
  exact RingHom.ext fun a ↦ (frobeniusLift_algebraMap _ _ _ _ a).symm

namespace Completion

/-- The completed envelope inherits its delta structure by continuity. -/
instance deltaRing : DeltaRing p (Completion p I) :=
  adicCompletion (Ideal.mem_span_singleton_self (p : D))

/-- The map from the original delta ring to the completed envelope is a delta map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap A (Completion p I)) := by
  rw [IsScalarTower.algebraMap_eq A D (Completion p I)]
  exact (isDeltaMap_algebraMap_adicCompletion (Ideal.mem_span_singleton_self (p : D))).comp
    (periodPDEnvelopeOfIdeal.isDeltaMap_algebraMap p I)

end Completion

end TauCeti.periodPDEnvelopeOfIdeal
