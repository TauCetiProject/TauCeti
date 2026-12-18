/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-!
# Functoriality of the Fontaine envelope of an ideal

A ring homomorphism carrying `I` into `J` induces a map `D(I) → D(J)` preserving the
augmentation ideal and the base-compatible divided powers. In particular, automorphisms
preserving the kernel of Fontaine's map act on its envelope without a choice of generator.

We restrict the localization map using `periodPDEnvelopeOfIdeal_eq_iSup` and the maps
`RingHom.mapPeriodPDEnvelope` on the principal pieces. The resulting map commutes with
every principal presentation when the ideals are principal. No regularity is needed.

See J.-M. Fontaine, *Le corps des périodes p-adiques*, §§2.2–2.3.
-/

public noncomputable section

open TauCeti TauCeti.periodPDEnvelopeOfIdeal Ideal DividedPowers

namespace RingHom

variable {p : ℕ} [Fact p.Prime]
  {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]
  {I : Ideal A} {J : Ideal B} {K : Ideal C}

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "E" => periodPDEnvelopeOfIdeal p J

/-- The map of Fontaine envelopes induced by a ring map carrying `I` into `J`. -/
def mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f) : D →+* E := by
  let F : Localization.Away (p : A) →+* Localization.Away (p : B) :=
    IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B)) _ f
      (Submonoid.powers_le.mpr (by simp [Submonoid.mem_comap]))
  let S : Subalgebra A (Localization.Away (p : A)) :=
    { (E).toSubsemiring.comap F with
      algebraMap_mem' := fun a ↦ by
        suffices F (algebraMap A _ a) ∈ E from this
        rw [IsLocalization.map_eq]
        exact (E).algebraMap_mem (f a) }
  have h : D ≤ S := by
    rw [periodPDEnvelopeOfIdeal_eq_iSup]
    refine iSup_le fun x y hy ↦ ?_
    have hmem := periodPDEnvelope_le_periodPDEnvelopeOfIdeal p J
      (x := f x) (hf x.property) (f.mapPeriodPDEnvelope (p := p) (ξ := (x : A)) (dvd_refl (f x))
        ⟨y, hy⟩).property
    rw [coe_mapPeriodPDEnvelope] at hmem
    exact hmem
  exact (F.comp (D).val.toRingHom).codRestrict (E).toSubring fun x ↦ h x.property

/-- The induced map is the restriction of the localization map at `p`. -/
@[simp]
theorem coe_mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f) (x : D) :
    (f.mapPeriodPDEnvelopeOfIdeal hf x : Localization.Away (p : B)) =
      IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B)) _ f
        (Submonoid.powers_le.mpr (by simp [Submonoid.mem_comap]))
        (x : Localization.Away (p : A)) := (rfl)

@[simp]
theorem mapPeriodPDEnvelopeOfIdeal_algebraMap (f : A →+* B) (hf : I ≤ J.comap f) (a : A) :
    f.mapPeriodPDEnvelopeOfIdeal (p := p) hf (algebraMap A D a) = algebraMap B E (f a) := by
  apply Subtype.ext
  simp only [coe_mapPeriodPDEnvelopeOfIdeal, Subalgebra.coe_algebraMap, IsLocalization.map_eq]

/-- Restriction to the principal piece indexed by `x` gives the principal map to the
piece indexed by `f x`. -/
@[simp]
theorem mapPeriodPDEnvelopeOfIdeal_inclusion (f : A →+* B) (hf : I ≤ J.comap f)
    (x : I) (y : periodPDEnvelope p A x) :
    f.mapPeriodPDEnvelopeOfIdeal hf (inclusion p I x y) =
      inclusion p J ⟨f x, hf x.property⟩ (f.mapPeriodPDEnvelope (dvd_refl (f x)) y) := by
  apply Subtype.ext
  rw [coe_mapPeriodPDEnvelopeOfIdeal, coe_inclusion, coe_inclusion, coe_mapPeriodPDEnvelope]

/-- The ideal map commutes with the principal presentations for any pair of generators. -/
theorem presentation_mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f)
    {ξ : A} {η : B} (hI : I = span {ξ}) (hJ : J = span {η}) (x : D) :
    presentation p hJ (f.mapPeriodPDEnvelopeOfIdeal hf x) =
      f.mapPeriodPDEnvelope (ξ := ξ) (η := η)
        (mem_span_singleton.mp (hJ ▸ (hf (I.span_singleton_le_iff_mem.mp hI.ge) : f ξ ∈ J)))
        (presentation p hI x) := by
  apply Subtype.ext
  simp only [coe_presentation, coe_mapPeriodPDEnvelopeOfIdeal, coe_mapPeriodPDEnvelope]

/-- The induced map preserves the ideal of positive divided powers. -/
theorem map_mapPeriodPDEnvelopeOfIdeal_augmentationIdeal_le (f : A →+* B)
    (hf : I ≤ J.comap f) :
    (augmentationIdeal p I).map (f.mapPeriodPDEnvelopeOfIdeal hf) ≤ augmentationIdeal p J := by
  rw [Ideal.map_le_iff_le_comap, augmentationIdeal_le_iff]
  intro x n hn
  simp only [mem_comap, mapPeriodPDEnvelopeOfIdeal_inclusion, mapPeriodPDEnvelope_dp]
  exact inclusion_dp_mem_augmentationIdeal p J _ hn

/-- The induced map preserves the base-compatible divided powers. -/
theorem isDPMorphism_mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f) :
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (f.mapPeriodPDEnvelopeOfIdeal hf) := by
  refine isDPMorphism_of_isSMulRegular_factorial _ _ ?_
    (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  rw [pdIdeal_eq_sup, pdIdeal_eq_sup, Ideal.map_sup, Ideal.map_span_natCast]
  exact sup_le_sup (f.map_mapPeriodPDEnvelopeOfIdeal_augmentationIdeal_le hf) le_rfl

@[simp]
theorem mapPeriodPDEnvelopeOfIdeal_id :
    (RingHom.id A).mapPeriodPDEnvelopeOfIdeal (p := p) (I := I) (J := I) (by simp) =
      RingHom.id D := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [coe_mapPeriodPDEnvelopeOfIdeal, IsLocalization.map_id, RingHom.id_apply]

/-- Forming the map of ideal envelopes commutes with composition. -/
theorem mapPeriodPDEnvelopeOfIdeal_comp (f : A →+* B) (g : B →+* C)
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    (g.comp f).mapPeriodPDEnvelopeOfIdeal (p := p) (I := I) (J := K)
        (by rw [← Ideal.comap_comap]; exact hf.trans (Ideal.comap_mono hg)) =
      (g.mapPeriodPDEnvelopeOfIdeal hg).comp (f.mapPeriodPDEnvelopeOfIdeal hf) := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [RingHom.comp_apply, coe_mapPeriodPDEnvelopeOfIdeal, coe_mapPeriodPDEnvelopeOfIdeal,
    coe_mapPeriodPDEnvelopeOfIdeal, IsLocalization.map_map]

end RingHom
