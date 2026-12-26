/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.PDEnvelope
import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# The Frobenius-twisted map to a crystalline prism

Bhatt–Scholze, Construction 6.1. For a prism `(A,I)` over the p-adic integers
we can use the completed rational PD envelope of `I` as a crystalline target.
The composite of Frobenius with the structure map is a prism map. Rigidity
then implies that an orientation maps to `p` times a unit.
-/

public noncomputable section

namespace TauCeti.Prism

open DeltaRing periodPDEnvelopeOfIdeal

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [DeltaRing p A] (P : Prism p A)

local notation "B" => Completion p P.ideal
local notation "Q" => Completion.prism p P.ideal

/-- The map from a prism to the crystalline prism of the completed divided power
envelope of its ideal. The twist by Frobenius is essential. -/
@[expose] def toCrystalline : Hom P Q where
  toRingHom := (algebraMap A B).comp (DeltaRing.frobenius p A)
  isDeltaMap := by
    apply (isDeltaMap_iff_comp_frobenius
      (Completion.isCrystalline_prism p P.ideal).isRegular_natCast _).mpr
    rw [← RingHom.comp_assoc, ← (Completion.isDeltaMap_algebraMap p P.ideal).comp_frobenius]
  map_ideal_le := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply,
      (Completion.isDeltaMap_algebraMap p P.ideal).map_frobenius]
    exact le_of_eq (Completion.isCrystalline_prism p P.ideal).factorialDvdPowIdeal_eq_comap
      ((Completion.dividedPowers p P.ideal).le_factorialDvdPowIdeal
        (Completion.algebraMap_mem_pdIdeal p P.ideal hx))

theorem toCrystalline_apply (x : A) :
    P.toCrystalline x = algebraMap A B (DeltaRing.frobenius p A x) := rfl

theorem toCrystalline_apply_eq (x : A) :
    P.toCrystalline x = algebraMap A B x ^ p + p * algebraMap A B (delta p x) := by
  rw [toCrystalline_apply, DeltaRing.frobenius_apply, map_add, map_mul, map_natCast, map_pow]

theorem toCrystalline_map_ideal :
    P.ideal.map P.toCrystalline.toRingHom = Ideal.span {(p : B)} :=
  P.toCrystalline.map_ideal_eq.trans ((Q).isCrystalline_iff.mp
    (Completion.isCrystalline_prism p P.ideal))

variable {P} in
/-- The twisted image of any orientation is a unit multiple of `p`. -/
theorem Orientation.exists_toCrystalline_gen_eq (d : P.Orientation) :
    ∃ u : Bˣ, P.toCrystalline d.gen = p * (u : B) := by
  let e : (Q).Orientation :=
    ⟨P.toCrystalline d.gen, by
      rw [← P.toCrystalline.map_ideal_eq,
        congrArg (Ideal.map P.toCrystalline.toRingHom) d.ideal_eq, Ideal.map_span,
        Set.image_singleton]
      rfl⟩
  obtain ⟨u, hu⟩ := (Orientation.crystalline
    (Completion.isCrystalline_prism p P.ideal)).exists_unit_mul_eq e
  rw [Orientation.crystalline_gen, mul_comm] at hu
  exact ⟨u, hu.symm⟩

/-- A relation raised to its `p`-th power vanishes modulo `p` in the target. -/
theorem pow_algebraMap_mem_span_natCast {x : A} (hx : x ∈ P.ideal) :
    algebraMap A B x ^ p ∈ Ideal.span {(p : B)} := by
  rw [← P.toCrystalline_map_ideal]
  have h := (Completion.isCrystalline_prism p P.ideal).mem_factorialDvdPowIdeal_iff.mp
    ((Completion.dividedPowers p P.ideal).le_factorialDvdPowIdeal
      (Completion.algebraMap_mem_pdIdeal p P.ideal hx))
  rwa [P.toCrystalline.map_ideal_eq]

variable {P} in
/-- Completeness also holds for the image of the prism topology under the
untwisted structure map. -/
theorem Orientation.isAdicComplete_pdEnvelope (d : P.Orientation) :
    IsAdicComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B := by
  rw [congrArg (Ideal.map (algebraMap A B)) d.ideal_eq, Ideal.map_span, Set.image_singleton]
  exact IsAdicComplete.sup_span_singleton_of_pow_mem (P.pow_algebraMap_mem_span_natCast d.gen_mem)

end TauCeti.Prism
