/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt

/-!
# Principal-unit components of integral ideles

The reduction map on integral finite ideles detects the first step of the local unit filtration.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

/-- The reduction of an integral finite idele at `v` is trivial exactly when its local
component is a principal unit. -/
theorem integralUnitsReduction_eq_one_iff {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    [IsNonarchimedeanLocalField (v.adicCompletion K)] (x : integralUnits R K) :
    v.integralUnitsReduction x = 1 ↔
      unitsProj K v x ∈ TauCeti.unitFiltration (v.adicCompletion K) 1 := by
  let u : (v.adicCompletionIntegers K).unitGroup :=
    ⟨unitsProj K v x, (Valuation.mem_unitGroup_iff _ Valued.v _).2 (by
      simpa only [coe_unitsProj_apply] using (mem_integralUnits_iff.1 x.property v))⟩
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq x u rfl,
    ← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap,
    v.mem_unitFiltration_adicCompletion_iff]
  have huv : Valued.v (unitsProj K v x : v.adicCompletion K) = 1 :=
    (Valuation.mem_unitGroup_iff _ Valued.v _).1 u.property
  rw [and_iff_right huv, ValuationSubring.mem_principalUnitGroup_iff]
  have he : Valued.v.IsEquiv (v.adicCompletionIntegers K).valuation :=
    Valuation.isEquiv_valuation_valuationSubring Valued.v
  -- Compare the canonical valuation of the valuation subring with the adic valuation.
  rw [← map_one (v.adicCompletionIntegers K).valuation, ← he.lt_iff_lt, map_one]
  simpa only [u, Subgroup.coe_subtype, Nat.cast_one] using TauCeti.lt_one_iff_le_exp_neg_one

end IsDedekindDomain.HeightOneSpectrum
