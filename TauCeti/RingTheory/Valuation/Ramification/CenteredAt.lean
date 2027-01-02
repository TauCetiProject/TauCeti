/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.Valuation.LocalizationAtCenter
public import TauCeti.RingTheory.Valuation.Ramification.InitialIndex
public import TauCeti.RingTheory.Valuation.Ramification.ResidueDegree
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Ramification of a valuation and of its centre

Let `w` be a valuation on a field `L` extending a valuation `v` on a field `K`, with valuation rings
`W` and `V`. Let `B` be a `V`-algebra with fraction field `L`, for instance the integral closure of
`V` in `L`, and let `W` be centred at a prime `P` of `B` such that `B_P` is a valuation ring. Then
`W = B_P`, so the numerical invariants of `w` over `v` are those of the ideal `P` over `V`: the
initial index is the ramification index of `P`, and the residue degree of `w` is that of `P`.

The ramification index `e = [Γ_L : Γ_K]` of `w` can be larger than the ramification index of `P`,
since it can be larger than the initial index (see
`TauCeti.RingTheory.Valuation.Ramification.InitialIndex`).

## Main results

* `Valuation.initialIndex_eq_ideal_ramificationIdx_of_isCenteredAt`: `ε(w/v) = e(P/V)`.
* `Valuation.residueDegree_eq_inertiaDeg_of_isCenteredAt`: `f(w/v) = f(P/V)`.
-/

public section

open IsLocalRing

namespace Valuation

variable {K L Γ₀ Γ₁ B : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (v : Valuation K Γ₀) (w : Valuation L Γ₁) [v.HasExtension w] [CommRing B]
  [Algebra v.valuationSubring B] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower v.valuationSubring B L] {P : Ideal B} [P.IsPrime]
  [PreValuationRing (Localization.AtPrime P)]

include v in
/-- The valuation ring of `w` is the localization of `B` at `P`, compatibly with the algebra
structures over the valuation ring of `v`. -/
private theorem exists_isLocalization_atPrime_of_isCenteredAt
    (h : w.valuationSubring.IsCenteredAt P) :
    ∃ _ : Algebra B w.valuationSubring, IsScalarTower v.valuationSubring B w.valuationSubring ∧
      IsLocalization.AtPrime w.valuationSubring P := by
  obtain ⟨_, _, _⟩ : ∃ _ : Algebra B w.valuationSubring,
      IsScalarTower B w.valuationSubring L ∧ IsLocalization.AtPrime w.valuationSubring P :=
    h.eq_valuationSubringAtPrime ▸ ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨_, .of_algebraMap_eq fun x ↦ Subtype.ext ?_, ‹_›⟩
  rw [HasExtension.coe_algebraMap_valuationSubring_eq]
  exact (IsScalarTower.algebraMap_apply v.valuationSubring B L x).trans
    (IsScalarTower.algebraMap_apply B w.valuationSubring L (algebraMap _ _ x))

/-- **The initial index of a valuation is the ramification index of its centre.** If the valuation
ring of `w` is centred at the prime `P` of `B`, and `B_P` is a valuation ring, then the initial
index of `w` over `v` is the ramification index of `P` over the valuation ring of `v`. -/
theorem initialIndex_eq_ideal_ramificationIdx_of_isCenteredAt
    (h : w.valuationSubring.IsCenteredAt P) :
    w.initialIndex K = P.ramificationIdx v.valuationSubring := by
  obtain ⟨_, _, _⟩ := exists_isLocalization_atPrime_of_isCenteredAt v w h
  rw [initialIndex_eq_ideal_ramificationIdx v w,
    ← Ideal.ramificationIdx_under_of_isLocalization _ P.primeCompl,
    IsLocalization.AtPrime.under_maximalIdeal w.valuationSubring P]

/-- **The residue degree of a valuation is the residue degree of its centre.** If the valuation
ring of `w` is centred at the prime `P` of `B`, and `B_P` is a valuation ring, then the residue
degree of `w` over `v` is that of `P` over the valuation ring of `v`. -/
theorem residueDegree_eq_inertiaDeg_of_isCenteredAt
    (h : w.valuationSubring.IsCenteredAt P) :
    w.residueDegree K = P.inertiaDeg v.valuationSubring := by
  obtain ⟨_, _, _⟩ := exists_isLocalization_atPrime_of_isCenteredAt v w h
  rw [← HasExtension.finrank_residueField_eq_residueDegree v w,
    ← TauCeti.IsLocalRing.inertiaDeg_maximalIdeal,
    ← Ideal.inertiaDeg_under_of_isLocalization _ P.primeCompl,
    IsLocalization.AtPrime.under_maximalIdeal w.valuationSubring P]

end Valuation
