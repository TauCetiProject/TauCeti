/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Japanese

import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.RingTheory.IntegralClosure.Transfer

/-!
# Testing the Japanese property on finite extension domains

The finite model argument of the [Stacks Project, Tag 0351](https://stacks.math.columbia.edu/tag/0351)
reduces the Japanese property to finiteness of normalization in fraction fields.
Mathlib's `FiniteDimensional.exists_is_basis_integral` supplies generators for a model
inside each finite extension, including inseparable ones.
-/

public section

universe u

namespace TauCeti.Ring

variable {R : Type u} [CommRing R]

/-- A domain is Japanese if and only if every module-finite extension domain is N-1.
It suffices to test extensions in the universe of the base. -/
theorem isJapanese_iff_forall_isN1_of_finite [IsDomain R] :
    IsJapanese R ↔ ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S]
      [FaithfulSMul R S] [Module.Finite R S], IsN1 S := by
  refine ⟨fun _ S _ _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have := IsJapanese.of_finite R S
    infer_instance
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  -- A basis over the fraction field consisting of integral elements generates a finite model.
  obtain ⟨_, b, hb⟩ := FiniteDimensional.exists_is_basis_integral R (FractionRing R) L
  let S := Algebra.adjoin R (Set.range b)
  have : Module.Finite R S :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b) (by
      rintro _ ⟨i, rfl⟩
      exact hb i)
  have : IsFractionRing S L :=
    IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top b.adjoin_range_eq_top
  have : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S (FractionRing R) L
  have := h S
  have : IsIntegralClosure (integralClosure S L) R L :=
    TauCeti.IsIntegralClosure.tower_bot (A := S)
  have : Module.Finite R (integralClosure S L) := .trans S _
  exact .equiv
    (IsIntegralClosure.equiv R (integralClosure S L) L (integralClosure R L)).toLinearEquiv

end TauCeti.Ring
