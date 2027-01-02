/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.PseudoFlat
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Completion

import TauCeti.RingTheory.Huber.Restricted.BaseChange
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete

/-!
# Restricted power series are 2-pseudoflat

Let `A` be a complete Hausdorff Tate ring, not assumed noetherian. The `A`-module
`A⟨T₁, …, Tₖ⟩` is `2`-pseudoflat. Over a noetherian `A` it is even flat
(`TauCeti.Huber.flat_restrictedMvPowerSeriesSubring`).

## Main results

* `TauCeti.Huber.isPseudoFlat_restrictedMvPowerSeriesSubring`: the ring of restricted power series
  over `A` is `2`-pseudoflat.
* `TauCeti.Huber.isPseudoFlat_restrictedMvPowerSeriesCompletion`: the same for the completed
  algebra `restrictedMvPowerSeriesCompletion k A`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  arXiv:1602.06899, §2.4, Corollaries 2.4.8 and 2.4.9. The source deduces `2`-pseudoflatness from
  pro-projectivity; here it follows from the base change theorem for finitely presented modules.
-/

public section

namespace TauCeti.Huber

variable (k : ℕ) (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A] [NonarchimedeanRing A] [IsTateRing A]

/-- **Restricted power series are `2`-pseudoflat.** Over a complete Hausdorff Tate ring `A` the
`A`-module `A⟨T₁, …, Tₖ⟩` is `2`-pseudoflat. -/
theorem isPseudoFlat_restrictedMvPowerSeriesSubring :
    IsPseudoFlat A (restrictedMvPowerSeriesSubring k A) 2 := by
  refine ⟨fun n K hK ↦ ?_⟩
  have hK₂ : IsPseudoCoherentOver A ((Fin n → A) ⧸ K) ((1 : ℕ∞) + 1) := by
    simpa [one_add_one_eq_two] using hK.isPseudoCoherentOver
  have h₁ : IsPseudoCoherentOver A K 1 :=
    (hK₂.ker_of_projective K.mkQ_surjective).of_equiv (LinearEquiv.ofEq _ _ K.ker_mkQ)
  have _ : Module.FinitePresentation A K := h₁.finitePresentation le_rfl
  -- The relations `K` are closed in `Aⁿ`, so the subspace topology of `K` is the module topology.
  have hcl : IsClosed (K : Set (Fin n → A)) := by
    simpa using (isNaturallyComplete_iff_isClosed_ker K.mkQ_surjective).mp
      hK.isStrictlyPseudoCoherent.isNaturallyComplete
  have _ : CompleteSpace K := hcl.completeSpace_coe
  have _ : (uniformity A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have _ : IsModuleTopology A K := IsTateRing.isModuleTopology
  exact rTensor_restrictedMvPowerSeriesSubring_injective continuous_subtypeVal.continuousAt
    K.subtype_injective restrictedMvPowerSeriesBaseChange_bijective_of_t2Space.injective

/-- **The completed restricted power-series algebra is `2`-pseudoflat.** Over a complete Hausdorff
Tate ring `A` the `A`-module `restrictedMvPowerSeriesCompletion k A` is `2`-pseudoflat. -/
theorem isPseudoFlat_restrictedMvPowerSeriesCompletion :
    IsPseudoFlat A (restrictedMvPowerSeriesCompletion k A) 2 := by
  let e : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ≃ₐ[A]
      restrictedMvPowerSeriesSubring k A :=
    AlgEquiv.ofCommutes (RingEquiv.subringCongr weightedRestrictedSubring_one_weight)
      fun a ↦ by simp
  exact (isPseudoFlat_restrictedMvPowerSeriesSubring k A).of_equiv
    ((restrictedMvPowerSeriesCompletionAlgEquiv k A).trans e).symm.toLinearEquiv

end TauCeti.Huber
