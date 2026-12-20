/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Excellent
import TauCeti.RingTheory.Noetherian.Localization
import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover

/-!
# Zariski locality of excellence

To recognize excellence on an affine scheme one may check the rings of any principal open
cover. The G-ring and universal catenarity conditions can be tested at primes once
Noetherianity is known. For J-2, the cover pulls back to every finite type algebra, where
the regular loci on the pullbacks glue to an open set.
-/

public section

namespace TauCeti.Excellence

open PrimeSpectrum _root_.IsLocalRing

variable {R : Type*} [CommRing R] {s : Set R}

/-- The G-ring condition can be checked on a principal open cover. -/
theorem isGRing_iff_of_span_eq_top (hs : Ideal.span s = ⊤) :
    IsGRing R ↔ ∀ f ∈ s, IsGRing (Localization.Away f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦
    ⟨isNoetherianRing_of_span_eq_top hs fun f hf ↦ (h f hf).isNoetherianRing, ?_⟩⟩
  intro p hp
  obtain ⟨f, hf, q, ⟨e⟩⟩ := p.exists_atPrime_equiv_away_of_span_eq_top hs
  have := h f hf
  exact e.regularAlgebraMap_adicCompletion
    (map_ringEquiv_maximalIdeal _)

/-- The J-2 condition can be checked on a principal open cover. -/
theorem isJ2_iff_of_span_eq_top (hs : Ideal.span s = ⊤) :
    IsJ2 R ↔ ∀ f ∈ s, IsJ2 (Localization.Away f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦
    ⟨isNoetherianRing_of_span_eq_top hs fun f hf ↦ (h f hf).isNoetherianRing, ?_⟩⟩
  intro B _ _ _
  refine isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_
  have hB : Ideal.span (algebraMap R B '' s) = ⊤ := by rw [← Ideal.map_span, hs, Ideal.map_top]
  obtain ⟨_, ⟨f, hf, rfl⟩, q, rfl⟩ := p.exists_comap_away_of_span_eq_top hB
  let g := algebraMap R B f
  let C := Localization.Away g
  have := h f hf
  let : Algebra (Localization.Away f) C :=
    (Localization.awayMapₐ (Algebra.ofId R B) f).toRingHom.toAlgebra
  have : IsScalarTower R (Localization.Away f) C := IsScalarTower.of_algebraMap_eq'
    (Localization.awayMapₐ (Algebra.ofId R B) f).comp_algebraMap.symm
  have := Algebra.FiniteType.trans (R := R) (S := B) (A := C)
  have : Algebra.FiniteType (Localization.Away f) C := .of_restrictScalars_finiteType R _ _
  have ho : IsOpen (comap (algebraMap B C) ⁻¹' regularLocus B) := by
    rw [(Submonoid.powers g).preimage_comap_regularLocus]
    exact IsJ2.isOpen_regularLocus_of_finiteType (R := Localization.Away f)
  exact ⟨_, Set.image_preimage_subset _ _, (localization_away_isOpenEmbedding C g).isOpenMap _ ho,
    q, hp, rfl⟩

/-- Universal catenarity can be checked on a principal open cover. -/
theorem isUniversallyCatenary_iff_of_span_eq_top (hs : Ideal.span s = ⊤) :
    IsUniversallyCatenary R ↔ ∀ f ∈ s, IsUniversallyCatenary (Localization.Away f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have := isNoetherianRing_of_span_eq_top hs fun f hf ↦ (h f hf).isNoetherianRing
  refine isUniversallyCatenary_iff_forall_isPrime.mpr fun p hp ↦ ?_
  obtain ⟨f, hf, q, ⟨e⟩⟩ := p.exists_atPrime_equiv_away_of_span_eq_top hs
  have := h f hf
  exact e.isUniversallyCatenary

/-- Quasi-excellence can be checked on a principal open cover. -/
theorem isQuasiExcellentRing_iff_of_span_eq_top (hs : Ideal.span s = ⊤) :
    IsQuasiExcellentRing R ↔ ∀ f ∈ s, IsQuasiExcellentRing (Localization.Away f) := by
  simp only [isQuasiExcellentRing_iff, isGRing_iff_of_span_eq_top hs,
    isJ2_iff_of_span_eq_top hs, forall_and]

/-- Excellence can be checked on a principal open cover. -/
theorem isExcellentRing_iff_of_span_eq_top (hs : Ideal.span s = ⊤) :
    IsExcellentRing R ↔ ∀ f ∈ s, IsExcellentRing (Localization.Away f) := by
  simp only [isExcellentRing_iff, isQuasiExcellentRing_iff_of_span_eq_top hs,
    isUniversallyCatenary_iff_of_span_eq_top hs, forall_and]

end TauCeti.Excellence
