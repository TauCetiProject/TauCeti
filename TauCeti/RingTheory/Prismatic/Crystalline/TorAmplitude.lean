/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Kernel
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.RegularElement

/-!
# Complete Tor-amplitudes of the factors in the crystalline reduction

The reduction of the twisted prism map factors as a regular quotient followed
by a faithfully flat map. We obtain complete Tor-amplitudes for both of these
maps, expressed using derived reduction at any ideal of their respective sources.
-/

public section

open CategoryTheory DerivedCategory

universe w w' u

namespace TauCeti.Prism.Orientation

open DerivedDeRham periodPDEnvelopeOfIdeal

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (d : P.Orientation)

local notation "J" => Ideal.span {(p : A)}
local notation "R" => A ⧸ J
local notation "S" => A ⧸ (J ⊔ P.ideal)

include d in
/-- The first step, the quotient by the reduced orientation, has complete
Tor-amplitude in `[-1,0]`. -/
theorem hasCompleteTorAmplitude_factor (h : P.IsTransversal) (I : Ideal R)
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ I))] :
    letI := (Ideal.Quotient.factor (show J ≤ J ⊔ P.ideal from le_sup_left)).toAlgebra
    HasCompleteTorAmplitude I (-1) 0
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S)) := by
  let := (Ideal.Quotient.factor (show J ≤ J ⊔ P.ideal from le_sup_left)).toAlgebra
  have ht := hasCompleteTorAmplitude_quotient
    (isRegular_iff_mem_nonZeroDivisors.mp (d.isRegular_gen_mod h)) I
  let e := (singleFunctor (ModuleCat.{u} R) 0).mapIso d.factorModEquiv.toLinearEquiv.toModuleIso
  exact (HasCompleteTorAmplitude I (-1) 0).prop_of_iso e ht

variable [Algebra ℤ_[p] A]

local notation "B" => Completion p P.ideal
local notation "T" => B ⧸ Ideal.span {(p : B)}

/-- The remainder of the factorization is completely faithfully flat. -/
theorem isCompletelyFaithfullyFlat_toPDMod_comp (h : P.IsTransversal)
    (hf : P.frobeniusModIdealPow.Flat) (I : Ideal S)
    [HasDerivedCategory.{w} (ModuleCat.{u} S)] [HasDerivedCategory.{w'} (ModuleCat.{u} (S ⧸ I))] :
    letI := (d.toPDMod.comp P.frobeniusModIdealPow).toAlgebra
    IsCompletelyFaithfullyFlat I
      ((singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S T)) := by
  let := (d.toPDMod.comp P.frobeniusModIdealPow).toAlgebra
  have : Module.FaithfullyFlat S T := d.faithfullyFlat_toPDMod_comp h hf
  exact ModuleCat.isCompletelyFaithfullyFlat_single _

end TauCeti.Prism.Orientation
