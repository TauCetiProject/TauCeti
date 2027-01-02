/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Delta
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.TorsionFreeCompletion
public import TauCeti.RingTheory.Prismatic.Crystalline.Envelope
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Crystalline comparison of envelopes

For a delta ring `A` over the p-adics and any ideal `I`, the p-adic completion
of the algebra generated inside `A[1/p]` by all `x^n/n!` for `x ∈ I`
is the prismatic envelope of `(A,(p) + φ(I)A)`.

The envelope on the divided power side is the rational envelope with p-torsion
removed before completion. No comparison with a derived divided power envelope
for a nonregular ideal is asserted.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

open Prism DeltaRing

universe u v

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Algebra ℤ_[p] A]
  [DeltaRing p A] (I : Ideal A)

local notation "D" => Completion p I

/-- The crystalline prism of the completed rational divided power envelope. -/
def prism : Prism p D :=
  crystalline (isLeftRegular_iff_isRegular.mp (isSMulRegular_natCast p I).isLeftRegular)
    IsDerivedComplete.of_isAdicComplete

theorem isCrystalline_prism : (prism p I).IsCrystalline :=
  isCrystalline_crystalline _ _

/-- **Comparison of envelopes.** The completed rational divided power envelope
satisfies the prismatic envelope property for the Frobenius-twisted relations. -/
theorem isEnvelope : IsEnvelope.{u, u, v} (crystallineRelations p I) (prism p I) where
  isDeltaMap := isDeltaMap_algebraMap p I
  map_le := ((isCrystalline_prism p I).map_crystallineRelations_le_iff
    (isDeltaMap_algebraMap p I)).mpr fun _ hx ↦
      (dividedPowers p I).le_factorialDvdPowIdeal (algebraMap_mem_pdIdeal p I hx)
  existsUnique {T} _ _ R f hf hJ := by
    have hR := isCrystalline_of_map_crystallineRelations_le hJ
    let := hR.isAdicComplete
    have hT : IsSMulRegular T (p : T) := hR.isRegular_natCast.left
    have hI := (hR.map_crystallineRelations_le_iff hf).mp hJ
    let g := liftOfIsSMulRegular hT f hI
    have hg : g.comp (algebraMap A D) = f := liftOfIsSMulRegular_comp_algebraMap hT f hI
    refine ⟨g, ⟨?_, hg⟩, fun _ h ↦ ringHom_ext_of_isSMulRegular hT (h.2.trans hg.symm)⟩
    apply (isDeltaMap_iff_comp_frobenius hR.isRegular_natCast g).mpr
    apply ringHom_ext_of_isSMulRegular hT
    rw [RingHom.comp_assoc, ← (isDeltaMap_algebraMap p I).comp_frobenius,
      ← RingHom.comp_assoc, hg, RingHom.comp_assoc, hg, hf.comp_frobenius]

/-- In a delta ring over the p-adic integers, the integer `p` is distinguished.
No compatibility of the algebra structure with delta is needed. -/
theorem _root_.TauCeti.DeltaRing.isDistinguished_natCast_of_padicInt :
    IsDistinguished p (p : A) := by
  have h := isDistinguished_natCast_self (Prism.padicInt (p := p)).natCast_mem_jacobson
  rw [isDistinguished_iff, delta_natCast_self] at h ⊢
  simpa only [map_sub, map_one, map_pow, map_natCast] using h.map (algebraMap ℤ_[p] A)

/-- The comparison with the chosen model of the prismatic envelope. -/
def envelopeEquiv : Envelope p (p : A) (crystallineRelations p I) ≃ₐ[A] D :=
  (isEnvelope_envelope (isDistinguished_natCast_of_padicInt p)
    (natCast_mem_crystallineRelations p I)).algEquiv (isEnvelope p I)

theorem isDeltaMap_envelopeEquiv : IsDeltaMap p (envelopeEquiv p I).toRingEquiv.toRingHom :=
  (isEnvelope_envelope (isDistinguished_natCast_of_padicInt p)
    (natCast_mem_crystallineRelations p I)).isDeltaMap_algEquiv (isEnvelope p I)

/-- The comparison intertwines the Frobenius endomorphisms. -/
theorem envelopeEquiv_frobenius (x : Envelope p (p : A) (crystallineRelations p I)) :
    envelopeEquiv p I (DeltaRing.frobenius p _ x) =
      DeltaRing.frobenius p D (envelopeEquiv p I x) :=
  DFunLike.congr_fun (isDeltaMap_envelopeEquiv p I).comp_frobenius x

end TauCeti.periodPDEnvelopeOfIdeal.Completion
