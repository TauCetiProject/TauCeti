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

More generally, `RingHom.mapPeriodPDEnvelopeOfIdealOfMem` only requires the image of
`I` to land in the base-compatible divided-power ideal of `D(J)`. This allows Frobenius
lifts that need not preserve the augmentation ideal. We restrict the localization map
by testing it on the fractions `x ^ n / n!` using `periodPDEnvelopeOfIdeal_le_iff`.
For maps carrying `I` into `J`, the restriction commutes with every principal presentation.
No regularity of the ideals is needed.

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

private theorem map_inverse_factorial_mul_pow (f : A →+* B)
    (F : Localization.Away (p : A) →+* Localization.Away (p : B))
    (x : A) (hF : F (algebraMap A _ x) = algebraMap B _ (f x))
    (hx : algebraMap B E (f x) ∈ pdIdeal p J) (n : ℕ) :
    F (Ring.inverse (n.factorial : Localization.Away (p : A)) * algebraMap A _ x ^ n) =
      ((dividedPowers p J).dpow n (algebraMap B E (f x)) : Localization.Away (p : B)) := by
  rw [map_mul, map_pow, hF, (PadicInt.isUnit_factorial_localizationAway p A n).map_ringInverse F,
    map_natCast, coe_dividedPowers_dpow p J n hx, Subalgebra.coe_algebraMap]

/-- A base map carrying `I` into the divided-power ideal of `D(J)` induces a map of envelopes. -/
def mapPeriodPDEnvelopeOfIdealOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ pdIdeal p J) : D →+* E := by
  let F : Localization.Away (p : A) →+* Localization.Away (p : B) :=
    IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B)) _ f
      (Submonoid.powers_le.mpr (by simp [Submonoid.mem_comap]))
  let S : Subalgebra A (Localization.Away (p : A)) :=
    { (E).toSubsemiring.comap F with
      algebraMap_mem' := fun a ↦ by
        refine Subsemiring.mem_comap.mpr ?_
        rw [IsLocalization.map_eq]
        exact (E).algebraMap_mem (f a) }
  have mem_S (y : Localization.Away (p : A)) : y ∈ S ↔ F y ∈ E :=
    Subsemiring.mem_comap
  have hle : D ≤ S := by
    refine (periodPDEnvelopeOfIdeal_le_iff p I).mpr fun x hx n ↦ ?_
    rw [mem_S, map_inverse_factorial_mul_pow f F x (IsLocalization.map_eq _ x) (h x hx)]
    exact Subtype.property _
  exact F.restrict D E fun y hy ↦ (mem_S y).mp (hle hy)

/-- The generalized map acts by localization at `p`. -/
@[simp]
theorem coe_mapPeriodPDEnvelopeOfIdealOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ pdIdeal p J) (x : D) :
    (f.mapPeriodPDEnvelopeOfIdealOfMem h x : Localization.Away (p : B)) =
      IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B)) _ f
        (Submonoid.powers_le.mpr (by simp [Submonoid.mem_comap]))
        (x : Localization.Away (p : A)) := (rfl)

/-- The generalized map extends the base map. -/
@[simp]
theorem mapPeriodPDEnvelopeOfIdealOfMem_algebraMap (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ pdIdeal p J) (a : A) :
    f.mapPeriodPDEnvelopeOfIdealOfMem h (algebraMap A D a) = algebraMap B E (f a) := by
  apply Subtype.ext
  simp only [coe_mapPeriodPDEnvelopeOfIdealOfMem, Subalgebra.coe_algebraMap, IsLocalization.map_eq]

/-- Each principal generator maps to the corresponding divided power in the target. -/
@[simp]
theorem mapPeriodPDEnvelopeOfIdealOfMem_inclusion_dp (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ pdIdeal p J) (x : I) (n : ℕ) :
    f.mapPeriodPDEnvelopeOfIdealOfMem h (inclusion p I x (periodPDEnvelope.dp p A x n)) =
      (dividedPowers p J).dpow n (algebraMap B E (f x)) := by
  apply Subtype.ext
  rw [coe_mapPeriodPDEnvelopeOfIdealOfMem, coe_inclusion, periodPDEnvelope.coe_dp]
  exact map_inverse_factorial_mul_pow f _ x (IsLocalization.map_eq _ _) (h x x.property) n

/-- The generalized map preserves the base-compatible divided powers. -/
theorem isDPMorphism_mapPeriodPDEnvelopeOfIdealOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ pdIdeal p J) :
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (f.mapPeriodPDEnvelopeOfIdealOfMem h) := by
  refine isDPMorphism_of_isSMulRegular_factorial _ _ ?_
    (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  rw [pdIdeal_eq_sup, Ideal.map_sup, sup_le_iff, Ideal.map_span_natCast]
  refine ⟨?_, (pdIdeal p J).span_singleton_le_iff_mem.mpr (natCast_mem_pdIdeal p J)⟩
  rw [Ideal.map_le_iff_le_comap, augmentationIdeal_le_iff]
  intro x n hn
  rw [mem_comap, mapPeriodPDEnvelopeOfIdealOfMem_inclusion_dp]
  exact (dividedPowers p J).dpow_mem hn (h x x.property)

/-- The map of Fontaine envelopes induced by a ring map carrying `I` into `J`. -/
def mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f) : D →+* E :=
  f.mapPeriodPDEnvelopeOfIdealOfMem fun _ hx ↦ algebraMap_mem_pdIdeal p J (hf hx)

/-- The induced map is the restriction of the localization map at `p`. -/
@[simp]
theorem coe_mapPeriodPDEnvelopeOfIdeal (f : A →+* B) (hf : I ≤ J.comap f) (x : D) :
    (f.mapPeriodPDEnvelopeOfIdeal hf x : Localization.Away (p : B)) =
      IsLocalization.map (M := Submonoid.powers (p : A)) (T := Submonoid.powers (p : B)) _ f
        (Submonoid.powers_le.mpr (by simp [Submonoid.mem_comap]))
        (x : Localization.Away (p : A)) := (rfl)

@[simp]
theorem mapPeriodPDEnvelopeOfIdeal_algebraMap (f : A →+* B) (hf : I ≤ J.comap f) (a : A) :
    f.mapPeriodPDEnvelopeOfIdeal (p := p) hf (algebraMap A D a) = algebraMap B E (f a) :=
  f.mapPeriodPDEnvelopeOfIdealOfMem_algebraMap
    (I := I) (fun _ hx ↦ algebraMap_mem_pdIdeal p J (hf hx)) a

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
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (f.mapPeriodPDEnvelopeOfIdeal hf) :=
  f.isDPMorphism_mapPeriodPDEnvelopeOfIdealOfMem
    (I := I) (fun _ hx ↦ algebraMap_mem_pdIdeal p J (hf hx))

/-- The identity on the base ring induces the identity on the Fontaine envelope of an ideal. -/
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
