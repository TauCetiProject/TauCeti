/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import TauCeti.RingTheory.DiscreteValuationRing.ValuedFractionField

/-!
# Extending to the fraction field of a complete DVR

The extension of adic completions along a prime lying over another prime gives maps into a
complete DVR and its fraction field by identifying the target with its own completion.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open IsDedekindDomain HeightOneSpectrum _root_.IsDiscreteValuationRing
open scoped AdicCompletionExtension

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

local notation "w" => maximalIdeal R

/-- An extension from a Dedekind domain to a complete DVR induces compatible maps from the
completion at the contracted prime. The induced map on valuation rings is local. -/
theorem exists_adicCompletionHom {A E : Type*} [CommRing A] [IsDedekindDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E] [Algebra A R] [Algebra E K]
    [Algebra A K] [IsScalarTower A E K] [IsScalarTower A R K]
    (v : HeightOneSpectrum A) [(w).asIdeal.LiesOver v.asIdeal] :
    ∃ (f : v.adicCompletion E →+* K) (fR : v.adicCompletionIntegers E →+* R),
      IsLocalHom fR ∧ f.comp (algebraMap E (v.adicCompletion E)) = algebraMap E K ∧
        (algebraMap R K).comp fR = f.comp (algebraMap (v.adicCompletionIntegers E) _) := by
  let j := adicCompletionEquiv (R := R) K
  let jR := adicCompletionIntegersEquiv (R := R) K
  let g := v.adicCompletionExtension E K w
  let gR := v.adicCompletionIntegersExtension E K w
  have : IsLocalHom gR := by
    simpa only [gR, ← algebraMap_adicCompletionIntegersExtensionAlgebra] using
      isLocalHom_algebraMap_adicCompletionIntegers E K v w
  have : IsLocalHom jR.symm.toRingHom := jR.symm.surjective.isLocalHom
  refine ⟨j.symm.toRingHom.comp g, jR.symm.toRingHom.comp gR,
    RingHom.isLocalHom_comp _ _, ?_, ?_⟩
  · ext x
    apply j.injective
    simp [j, g, adicCompletionExtension_coe, algebraMap_adicCompletion]
  · ext x
    apply j.injective
    have hx := jR.apply_symm_apply (gR x)
    rw [adicCompletionIntegersEquiv_apply] at hx
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, j, RingEquiv.apply_symm_apply,
      adicCompletionEquiv_apply]
    have h := congrArg Subtype.val hx
    rw [algebraMap_adicCompletionIntegers_apply, coe_adicCompletionIntegersExtension] at h
    simpa only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
      ValuationSubring.algebraMap_apply] using h

end TauCeti.IsDiscreteValuationRing
