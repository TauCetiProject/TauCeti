/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Envelope
public import TauCeti.RingTheory.DeltaRing.CompletedTensorProduct
public import TauCeti.RingTheory.Regular.TensorProductReduction
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Completed base change of a crystalline prismatic envelope

Suppose the relations contain `p`. For a delta algebra flat modulo `p` and
without p-torsion, base change of the envelope is computed by the ordinary
tensor product followed by p-adic completion. This is a termwise result.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.Prism.IsEnvelope

open DeltaRing

universe u v w t

variable {p : ℕ} [Fact p.Prime] {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [DeltaRing p R] [DeltaRing p A] [DeltaRing p B] {J : Ideal R} {Q : Prism p B}
  (h : IsEnvelope.{u, w, t} J Q) (hp : (p : R) ∈ J) (ha : IsDeltaMap p (algebraMap R A))

local notation "S" => A ⊗[R] B
local notation "C" => AdicCompletion (Ideal.span {(p : S)}) S
local notation "ι" => algebraMap S C

include h hp in
/-- An envelope with `p` among the relations is crystalline. -/
theorem isCrystalline_of_mem : Q.IsCrystalline := by
  apply isCrystalline_of_natCast_mem
  simpa only [map_natCast] using h.map_le (Ideal.mem_map_of_mem _ hp)

include hp in
/-- A regular completed tensor product realizes the base-changed envelope. -/
theorem of_isRegular_completedTensorProduct (hr : IsRegular (p : C)) :
    letI := tensorProduct p ha h.isDeltaMap
    letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
    IsEnvelope.{v, max v w, t} (J.map (algebraMap R A))
      (crystalline hr IsDerivedComplete.of_isAdicComplete) := by
  let := tensorProduct p ha h.isDeltaMap
  let := adicCompletion (Ideal.mem_span_singleton_self (p : S))
  let r : B →+* C := (ι).comp Algebra.TensorProduct.includeRight.toRingHom
  have hl : algebraMap A C = (ι).comp Algebra.TensorProduct.includeLeftRingHom := by
    rw [IsScalarTower.algebraMap_eq A S C, Algebra.TensorProduct.algebraMap_def,
      Algebra.algebraMap_self, RingHom.comp_id]
  have he : (algebraMap A C).comp (algebraMap R A) = r.comp (algebraMap R B) := by
    rw [hl, RingHom.comp_assoc, Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
    exact (RingHom.comp_assoc _ _ _).symm
  have hd := isDeltaMap_algebraMap_adicCompletion
    (Ideal.mem_span_singleton_self (p : S))
  have hdr : IsDeltaMap p r := hd.comp (isDeltaMap_includeRight_tensorProduct ha h.isDeltaMap)
  constructor
  · rw [hl]
    exact hd.comp (isDeltaMap_includeLeft_tensorProduct ha h.isDeltaMap)
  · rw [Ideal.map_map, he, ← Ideal.map_map, crystalline_ideal]
    exact (Ideal.map_mono h.map_le).trans (by
      rw [Q.isCrystalline_iff.mp (h.isCrystalline_of_mem hp), Ideal.map_span_natCast])
  · intro T _ _ U f hf hJ
    rw [Ideal.map_map] at hJ
    have hu : U.IsCrystalline := isCrystalline_of_natCast_mem (by
      simpa only [map_natCast] using hJ (Ideal.mem_map_of_mem _ hp))
    let := hu.isAdicComplete
    obtain ⟨g, ⟨hg, hgf⟩, hgu⟩ := h.existsUnique U (hf.comp ha) hJ
    obtain ⟨k, ⟨hk, hkl, _⟩, hku⟩ :=
      existsUnique_isDeltaMap_completedTensorProduct ha h.isDeltaMap hf hg hgf.symm
    refine ⟨k, ⟨hk, by rwa [hl]⟩, fun l hll ↦ hku l
      ⟨hll.1, by rw [← hl, hll.2], hgu _ ⟨hll.1.comp hdr, ?_⟩⟩⟩
    rw [RingHom.comp_assoc, ← he, ← RingHom.comp_assoc, hll.2]

variable (hr : IsRegular (p : A))
  (hf : (Ideal.quotientMap (Ideal.span {(p : A)}) (algebraMap R A)
    Ideal.span_natCast_le_comap).Flat)

include h hp hr hf in
omit [DeltaRing p A] in
/-- The regularity needed to form the crystalline prism after base change. -/
theorem isRegular_completedTensorProduct : IsRegular (p : C) :=
  hr.natCast_adicCompletion_tensorProduct_of_flat_mod
    (h.isCrystalline_of_mem hp).isRegular_natCast hf

/-- **Completed base change** for an envelope along a p-torsion-free delta
algebra flat modulo `p`. -/
theorem completedTensorProduct :
    letI := tensorProduct p ha h.isDeltaMap
    letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
    IsEnvelope.{v, max v w, t} (J.map (algebraMap R A))
      (crystalline (h.isRegular_completedTensorProduct hp hr hf)
        IsDerivedComplete.of_isAdicComplete) :=
  h.of_isRegular_completedTensorProduct hp ha _

end TauCeti.Prism.IsEnvelope
