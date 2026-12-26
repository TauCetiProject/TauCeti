/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.DividedPowers
public import TauCeti.RingTheory.Prismatic.Envelope.Basic

/-!
# Frobenius-twisted envelopes in crystalline comparison

For a `δ`-ring `B` and an ideal `J`, consider the prismatic envelope for the ideal
`(p) + φ(J)B`. It is crystalline. Over a crystalline target, the condition on `φ(J)`
amounts to sending `J` into the maximal divided power ideal of the target. Thus the
envelope represents the divided power extension problem on crystalline `δ`-rings.
-/

public section

namespace TauCeti.Prism

open DeltaRing

universe u v w

variable {p : ℕ} [Fact p.Prime] {B : Type u} {C : Type v} {T : Type w}
  [CommRing B] [DeltaRing p B] [CommRing C] [DeltaRing p C] [CommRing T] [DeltaRing p T]
  {Q : Prism p C} {R : Prism p T}

/-- A prism whose ideal contains `p` is already crystalline, by rigidity. -/
theorem isCrystalline_of_natCast_mem (h : (p : C) ∈ Q.ideal) : Q.IsCrystalline := by
  let I := Ideal.span {(p : C)}
  have hi : (p : C) ∈ I ⊔ I.map (DeltaRing.frobenius p C) :=
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have he := map_eq_ideal_of_natCast_mem_sup hi Q (isDeltaMap_id p C)
    (by rw [Ideal.map_id]; exact (Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [Ideal.map_id] at he
  exact Q.isCrystalline_iff.mpr he.symm

/-- The ideal imposing the crystalline condition and the Frobenius images of `J`. -/
def crystallineRelations (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
    (J : Ideal B) : Ideal B :=
  Ideal.span {(p : B)} ⊔ J.map (DeltaRing.frobenius p B)

variable (p) in
theorem natCast_mem_crystallineRelations (J : Ideal B) :
    (p : B) ∈ crystallineRelations p J :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

/-- If the relations already contain `p`, simply transport them by Frobenius. -/
theorem map_frobenius_eq_crystallineRelations {J : Ideal B} (h : (p : B) ∈ J) :
    J.map (DeltaRing.frobenius p B) = crystallineRelations p J := by
  rw [crystallineRelations, eq_comm, sup_eq_right, Ideal.span_singleton_le_iff_mem]
  simpa only [map_natCast] using Ideal.mem_map_of_mem (DeltaRing.frobenius p B) h

variable {J : Ideal B} {f : B →+* T}

/-- A target admitting the twisted relations is automatically crystalline. -/
theorem isCrystalline_of_map_crystallineRelations_le
    (h : (crystallineRelations p J).map f ≤ R.ideal) : R.IsCrystalline := by
  apply isCrystalline_of_natCast_mem
  simpa only [map_natCast] using h (Ideal.mem_map_of_mem f (natCast_mem_crystallineRelations p J))

/-- Testing the twisted relations on a crystalline prism amounts to factorial
divisibility of the images of elements of `J`. -/
theorem IsCrystalline.map_crystallineRelations_le_iff (hR : R.IsCrystalline)
    (hf : IsDeltaMap p f) :
    (crystallineRelations p J).map f ≤ R.ideal ↔ J ≤ (factorialDvdPowIdeal T).comap f := by
  rw [hR.factorialDvdPowIdeal_eq_comap, crystallineRelations, Ideal.map_sup, sup_le_iff,
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_map, hf.comp_frobenius,
    Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  exact and_iff_right (R.isCrystalline_iff.mp hR).ge

namespace IsEnvelope

variable [Algebra B C] (h : IsEnvelope.{u, v, w} (crystallineRelations p J) Q)

include h in
/-- The twisted envelope is crystalline. -/
theorem isCrystalline : Q.IsCrystalline :=
  isCrystalline_of_map_crystallineRelations_le h.map_le

include h in
/-- The image of the untwisted ideal lies in the maximal divided power ideal. -/
theorem le_comap_factorialDvdPowIdeal :
    J ≤ (factorialDvdPowIdeal C).comap (algebraMap B C) :=
  (h.isCrystalline.map_crystallineRelations_le_iff h.isDeltaMap).mp h.map_le

/-- Restriction to the base identifies maps to any crystalline target with the
`δ`-maps carrying the original relations into the target's maximal divided power ideal. -/
noncomputable def crystallineHomEquiv (hR : R.IsCrystalline) :
    Hom Q R ≃ {f : B →+* T // IsDeltaMap p f ∧ J ≤ (factorialDvdPowIdeal T).comap f} :=
  (h.homEquiv R (Ideal.mem_sup_left (natCast_mem_crystallineRelations p J))).trans <|
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun hf ↦
      hR.map_crystallineRelations_le_iff hf

theorem crystallineHomEquiv_coe (hR : R.IsCrystalline) (g : Hom Q R) :
    (h.crystallineHomEquiv hR g).val = g.toRingHom.comp (algebraMap B C) :=
  h.coe_homEquiv_apply _ g

end IsEnvelope

end TauCeti.Prism
