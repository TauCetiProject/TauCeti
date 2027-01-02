/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Completion
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.TorsionFree
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The completed divided power envelope against torsion-free targets

For arbitrary source ideals, the completion of the rational envelope represents
maps carrying the ideal into the maximal divided power ideal on `p`-torsion-free
`p`-adically complete targets.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [CommRing T] [IsAdicComplete (Ideal.span {(p : T)}) T] {I : Ideal A}

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "Dhat" => Completion p I
local notation "ι" => algebraMap D Dhat

/-- Completion does not change ring maps to a `p`-adically complete ring. -/
@[expose] def restrictionEquiv (p : ℕ) [Fact p.Prime] {A T : Type*}
    [CommRing A] [Algebra ℤ_[p] A] [CommRing T]
    [IsAdicComplete (Ideal.span {(p : T)}) T] (I : Ideal A) :
    (Completion p I →+* T) ≃ (periodPDEnvelopeOfIdeal p I →+* T) where
  toFun g := g.comp (algebraMap _ _)
  invFun f := AdicCompletion.liftOfComplete f (Ideal.map_span_natCast _ p).le
  left_inv _ :=
    (AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) _ _
      ((Ideal.map_span_natCast _ p).le.trans Ideal.span_natCast_le_comap) rfl).symm
  right_inv f := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f _)

variable (hT : IsSMulRegular T (p : T))

variable (I) in
/-- The torsion-free universal property of the completed envelope. -/
@[expose] def ringHomEquivOfIsSMulRegular :
    (Dhat →+* T) ≃ {f : A →+* T // I ≤ (factorialDvdPowIdeal T).comap f} :=
  (restrictionEquiv p I).trans
    (periodPDEnvelopeOfIdeal.ringHomEquivOfIsSMulRegular I hT)

/-- The forward map is restriction to the base. -/
theorem ringHomEquivOfIsSMulRegular_apply (g : Dhat →+* T) :
    (ringHomEquivOfIsSMulRegular I hT g).val = g.comp (algebraMap A Dhat) := by
  change (g.comp ι).comp (algebraMap A D) = _
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

include hT in
/-- Any two maps to a complete `p`-torsion-free target agreeing on the base coincide. -/
theorem ringHom_ext_of_isSMulRegular {g g' : Dhat →+* T}
    (h : g.comp (algebraMap A Dhat) = g'.comp (algebraMap A Dhat)) : g = g' := by
  apply (ringHomEquivOfIsSMulRegular I hT).injective
  apply Subtype.ext
  rwa [ringHomEquivOfIsSMulRegular_apply, ringHomEquivOfIsSMulRegular_apply]

variable (f : A →+* T) (hf : I ≤ (factorialDvdPowIdeal T).comap f)

/-- The unique extension to the completion. -/
abbrev liftOfIsSMulRegular : Dhat →+* T :=
  (ringHomEquivOfIsSMulRegular I hT).symm ⟨f, hf⟩

theorem liftOfIsSMulRegular_comp_algebraMap :
    (liftOfIsSMulRegular hT f hf).comp (algebraMap A Dhat) = f := by
  rw [← ringHomEquivOfIsSMulRegular_apply hT, liftOfIsSMulRegular,
    Equiv.apply_symm_apply]

@[simp]
theorem liftOfIsSMulRegular_algebraMap (x : A) :
    liftOfIsSMulRegular hT f hf (algebraMap A Dhat x) = f x :=
  DFunLike.congr_fun (liftOfIsSMulRegular_comp_algebraMap hT f hf) x

end TauCeti.periodPDEnvelopeOfIdeal.Completion
