/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.RingOfDefinition
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic

/-!
# Restricted power series over a ring of definition

The coefficients of a restricted power series over a Huber ring `A` tend to zero, so all but
finitely many of them lie in any given ring of definition. If the coefficients are power-bounded,
the ring of definition can be enlarged to contain the remaining ones. Statements about restricted
series over a ring of definition, such as Newton's method, thus apply to every finite system of
series with power-bounded coefficients.

## Main results

* `TauCeti.Huber.exists_pairOfDefinition_forall_mem_tateSeriesPlus`: finitely many restricted series
  with power-bounded coefficients have all their coefficients in one ring of definition.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Corollary 6.4, for rings of
  definition and power-bounded elements.
-/

public section

open Filter Topology

namespace TauCeti.Huber

/-- Finitely many restricted power series whose coefficients are power-bounded have all their
coefficients in a single ring of definition. -/
theorem exists_pairOfDefinition_forall_mem_tateSeriesPlus {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] {ι : Type*} [Finite ι] {N : ℕ}
    (F : ι → tateSeries N A)
    (hF : ∀ i ν, IsPowerBounded (MvPowerSeries.coeff ν (F i : MvPowerSeries (Fin N) A))) :
    ∃ P : PairOfDefinition A, ∀ i, F i ∈ tateSeriesPlus N A P.ringOfDefinition := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  -- only finitely many coefficients lie outside a given ring of definition; adjoin them
  let c (i : ι) (ν : Fin N →₀ ℕ) : A := MvPowerSeries.coeff ν (F i : MvPowerSeries (Fin N) A)
  let B : Set A := ⋃ i, c i '' {ν | c i ν ∉ P.ringOfDefinition}
  have hB : B.Finite := Set.finite_iUnion fun i ↦ Set.Finite.image _ <| eventually_cofinite.mp <|
    (isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp (F i).property))
      (P.isOpen_ringOfDefinition.mem_nhds (zero_mem _))
  have hb : IsBounded (Subring.closure B : Set A) := isBounded_subringClosure hB fun x hx ↦ by
    obtain ⟨i, ν, -, rfl⟩ := Set.mem_iUnion.mp hx
    exact hF i ν
  refine ⟨P.enlargeSup _ hb, fun i ↦ mem_tateSeriesPlus_iff.mpr fun ν ↦ ?_⟩
  by_cases h : c i ν ∈ P.ringOfDefinition
  · exact P.le_enlargeSup_left _ hb h
  · exact P.le_enlargeSup_right _ hb (Subring.subset_closure (Set.mem_iUnion.mpr ⟨i, ν, h, rfl⟩))

end TauCeti.Huber

end
