/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Serial.Basic
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Uniserial.Basic

/-!
# Seriality under ring isomorphisms and passage to the opposite

Transport of left seriality across a ring isomorphism applies in particular to the
canonical identification of a ring with its double opposite.
-/

public section

namespace TauCeti

universe u v

variable {R : Type u} [Ring R]

/-- Left seriality is preserved under ring isomorphisms, even between different universes. -/
theorem IsLeftSerial.of_ringEquiv {S : Type v} [Ring S] (hR : IsLeftSerial R)
    (e : R ≃+* S) : IsLeftSerial S := by
  refine (isLeftSerial_iff S).mpr ?_
  intro P _ _ _ _ hP
  -- Restrict scalars along e. The inverse pairs let us use f and its semilinear inverse.
  let moduleR := Module.compHom P (e : R →+* S)
  have hInv := RingHomInvPair.of_ringEquiv e
  have hInvSymm := RingHomInvPair.of_ringEquiv e.symm
  let f : P ≃ₛₗ[(e : R →+* S)] P :=
    e.restrictScalarsSemilinearEquiv (ModuleCat.of S P)
  -- Seriality tests finite projectives in the universe of R. Transport both properties
  -- along f.symm, then use finite generation to shrink P into that universe.
  have hFinite := Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective
  have hProjective := Module.Projective.of_equiv f.symm
  have hSmall := Module.Finite.small.{u} R P
  let g := (Shrink.linearEquiv R P).symm
  -- Pull uniseriality back from the small copy to P over R, then to P over S.
  have hShrink := hR.total ((hP.of_linearEquiv f.symm).of_linearEquiv g)
  have hTotalR := g.symm.toLinearMap.submodule_le_total_of_surjective g.symm.surjective
  exact f.toLinearMap.submodule_le_total_of_surjective f.surjective

/-- A Nakayama ring is Nakayama on passage to the opposite ring. -/
theorem IsNakayama.mulOpposite (hR : IsNakayama R) : IsNakayama Rᵐᵒᵖ :=
  (isNakayama_iff _).mpr ⟨hR.isLeftSerial_op, hR.isLeftSerial.of_ringEquiv (RingEquiv.opOp R)⟩

end TauCeti
