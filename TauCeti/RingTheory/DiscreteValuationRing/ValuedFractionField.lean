/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

import TauCeti.RingTheory.DedekindDomain.AdicValuation.IdealCompletion
import TauCeti.RingTheory.Huber.CompleteRankOneBase.FractionRing
import TauCeti.Topology.Algebra.UniformRing

/-!
# The valued fraction field of a complete discrete valuation ring

Adic completeness for the maximal ideal makes the fraction field complete for the
normalized discrete valuation. The two valuations used to transfer completeness both
have the original discrete valuation ring as their valuation ring. Consequently, the canonical
maps from the fraction field and the DVR to the completed field and its valuation ring are
isomorphisms.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open _root_.IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The fraction field of an adically complete DVR is complete for the normalized
discrete valuation. -/
theorem completeSpace_withVal_of_isAdicComplete [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    CompleteSpace (WithVal ((maximalIdeal R).valuation K)) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  let : TopologicalSpace R := (Ideal.span {π}).adicTopology
  have : Huber.IsCompleteRankOneBase R π :=
    { ringKrullDim_eq_one := ringKrullDim_eq_one R
      ne_zero := hπ.ne_zero
      not_isUnit := hπ.not_isUnit
      isAdic := rfl
      isAdicComplete := hπ.maximalIdeal_eq ▸ inferInstanceAs
        (IsAdicComplete (IsLocalRing.maximalIdeal R) R) }
  have heq : ((maximalIdeal R).valuation K).IsEquiv (ValuationRing.valuation R K) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    exact ⟨fun hx ↦ by
      obtain ⟨a, rfl⟩ := exists_lift_of_le_one hx
      exact (ValuationRing.integers R K).map_le_one a,
      fun hx ↦ by
        obtain ⟨a, rfl⟩ := (ValuationRing.integers R K).exists_of_le_one hx
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a⟩
  exact heq.uniformEquiv.completeSpace_iff.mpr
    (Huber.IsCompleteRankOneBase.completeSpace_withVal π K)

open IsDedekindDomain HeightOneSpectrum

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

local notation "w" => maximalIdeal R

/-- The fraction field of a complete DVR is canonically isomorphic to its completion at the
maximal ideal. -/
noncomputable def adicCompletionEquiv : K ≃+* (w).adicCompletion K := by
  letI := completeSpace_withVal_of_isAdicComplete (R := R) K
  let e := UniformSpace.Completion.completeRingEquivSelf (WithVal ((w).valuation K))
  refine RingEquiv.ofBijective (algebraMap K ((w).adicCompletion K)) ?_
  convert (adicCompletion.equiv K w).symm.bijective.comp
    (e.symm.bijective.comp (WithVal.equiv ((w).valuation K)).symm.bijective) using 1
  funext x
  apply (adicCompletion.equiv K w).injective
  simp only [Function.comp_apply, RingEquiv.apply_symm_apply, adicCompletion.equiv_apply,
    algebraMap_adicCompletion, Algebra.algebraMap_self_apply,
    e, UniformSpace.Completion.completeRingEquivSelf_symm_apply, WithVal.equiv_symm_apply]

/-- The completion equivalence is the canonical map from the fraction field. -/
@[simp]
theorem adicCompletionEquiv_apply (x : K) :
    adicCompletionEquiv K x = algebraMap K ((w).adicCompletion K) x :=
  (rfl)

/-- The inverse completion equivalence sends the canonical image of a fraction back to it. -/
@[simp]
theorem adicCompletionEquiv_symm_algebraMap (x : K) :
    (adicCompletionEquiv K).symm (algebraMap K ((w).adicCompletion K) x) = x := by
  rw [← adicCompletionEquiv_apply, RingEquiv.symm_apply_apply]

/-- The canonical map sends the inverse image of a completed fraction back to it. -/
@[simp]
theorem algebraMap_adicCompletionEquiv_symm (x : (w).adicCompletion K) :
    algebraMap K ((w).adicCompletion K) ((adicCompletionEquiv K).symm x) = x := by
  rw [← adicCompletionEquiv_apply, RingEquiv.apply_symm_apply]

/-- A complete DVR is canonically isomorphic to the valuation ring of the completion of its
fraction field. -/
noncomputable def adicCompletionIntegersEquiv : R ≃+* (w).adicCompletionIntegers K :=
  letI : IsAdicComplete (w).asIdeal R :=
    inferInstanceAs (IsAdicComplete (IsLocalRing.maximalIdeal R) R)
  ((AdicCompletion.ofAlgEquiv (w).asIdeal).trans
    ((w).adicCompletionAsIdealAlgEquivIntegers K)).toRingEquiv

/-- The equivalence of valuation rings is the canonical map on the DVR. -/
@[simp]
theorem adicCompletionIntegersEquiv_apply (a : R) :
    adicCompletionIntegersEquiv K a = algebraMap R ((w).adicCompletionIntegers K) a := by
  simp only [adicCompletionIntegersEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply,
    AdicCompletion.ofAlgEquiv_apply, adicCompletionAsIdealAlgEquivIntegers_of]

/-- The inverse equivalence of valuation rings sends the canonical image of a DVR element
back to it. -/
@[simp]
theorem adicCompletionIntegersEquiv_symm_algebraMap (a : R) :
    (adicCompletionIntegersEquiv K).symm (algebraMap R ((w).adicCompletionIntegers K) a) = a := by
  rw [← adicCompletionIntegersEquiv_apply, RingEquiv.symm_apply_apply]

/-- The canonical map sends the inverse image of a completed integer back to it. -/
@[simp]
theorem algebraMap_adicCompletionIntegersEquiv_symm (a : (w).adicCompletionIntegers K) :
    algebraMap R ((w).adicCompletionIntegers K) ((adicCompletionIntegersEquiv K).symm a) = a := by
  rw [← adicCompletionIntegersEquiv_apply, RingEquiv.apply_symm_apply]

end TauCeti.IsDiscreteValuationRing
