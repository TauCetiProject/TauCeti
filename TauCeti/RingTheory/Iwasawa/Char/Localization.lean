/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import TauCeti.RingTheory.Length.Localization

/-!
# Localizing characteristic ideals

Localization preserves the height and local length at every surviving prime. For a finitely
generated module over a noetherian ring, the characteristic ideal therefore extends to the
characteristic ideal of the localized module, even when the ring has zero divisors.
The divisor comparison `charDivisor_apply_comap_of_isLocalization` counts infinite lengths
as zero. The ideal formula `charIdeal_localization` applies in particular to the coordinate
projections used in `TauCeti.RingTheory.Iwasawa.Char.Product`.
-/

public section

open TensorProduct

namespace TauCeti.Iwasawa

variable {A : Type*} [CommRing A] [IsNoetherianRing A] (B : Type*) [CommRing B] [Algebra A B]
  (S : Submonoid A) [IsLocalization S B] {M : Type*} [AddCommGroup M] [Module A M]
  [Module.Finite A M]

include S in
/-- The multiplicity of a prime of a localization in the characteristic divisor after base
change is the original multiplicity at its contraction, for a finitely generated module over
a noetherian ring. -/
theorem charDivisor_apply_comap_of_isLocalization (q : PrimeSpectrum B) :
    charDivisor A M (PrimeSpectrum.comap (algebraMap A B) q) =
      charDivisor B (B ⊗[A] M) q := by
  have ht : (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.height = q.asIdeal.height := by
    rw [PrimeSpectrum.comap_asIdeal, ← Ideal.under_def, IsLocalization.height_under S]
  by_cases hq : q.asIdeal.height = 1
  · have := IsLocalization.isNoetherianRing S B ‹_›
    rw [charDivisor_apply_of_height_eq_one (ht.trans hq), charDivisor_apply_of_height_eq_one hq]
    simp only [PrimeSpectrum.comap_asIdeal, ← Ideal.under_def]
    exact congrArg ENat.toNat (S.length_localizedModule_under M q.asIdeal)
  · rw [charDivisor_apply_of_height_ne_one (fun h ↦ hq (ht.symm.trans h)),
      charDivisor_apply_of_height_ne_one hq]

include S in
/-- Over a noetherian ring, the characteristic ideal of a finitely generated module
commutes with localization. -/
theorem charIdeal_localization :
    charIdeal B (B ⊗[A] M) = (charIdeal A M).map (algebraMap A B) := by
  have hf := charDivisor_apply_comap_of_isLocalization B S (M := M)
  have hs (q : PrimeSpectrum B) :
      PrimeSpectrum.comap (algebraMap A B) q ∈ (charDivisor A M).support ↔
        q ∈ (charDivisor B (B ⊗[A] M)).support := by
    rw [Finsupp.mem_support_iff, hf, Finsupp.mem_support_iff]
  rw [charIdeal_def, charIdeal_def, ← Ideal.mapHom_apply, map_finsuppProd]
  simp only [Finsupp.prod, Ideal.mapHom_apply, Ideal.map_pow]
  -- Contraction indexes the factors that survive localization.
  refine Finset.prod_of_injOn _ (PrimeSpectrum.localization_comap_injective B S).injOn ?_ ?_ ?_
  · exact fun q hq ↦ Finset.mem_coe.mpr ((hs q).mpr (Finset.mem_coe.mp hq))
  · intro p hp hout
    have htop : p.asIdeal.map (algebraMap A B) = ⊤ := by
      by_contra hne
      have hr : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
        rw [PrimeSpectrum.localization_comap_range B S, Set.mem_ofPred_eq]
        exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint S B _).mp hne
      obtain ⟨q, rfl⟩ := hr
      exact hout (Set.mem_image_of_mem _ (Finset.mem_coe.mpr ((hs q).mp hp)))
    rw [htop, ← Ideal.one_eq_top, one_pow]
  · intro q _
    rw [hf, PrimeSpectrum.comap_asIdeal, ← Ideal.under_def, IsLocalization.map_under S]

end TauCeti.Iwasawa
