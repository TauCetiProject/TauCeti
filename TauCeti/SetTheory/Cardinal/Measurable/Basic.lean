/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Measurable.Completeness

/-!
# Measurable cardinals

An uncountable cardinal is measurable exactly when it occurs as the completeness of a
nonprincipal ultrafilter. Thus every countably complete nonprincipal ultrafilter gives a
measurable cardinal no larger than its carrier, even if the carrier is much larger than
the first size at which intersections fail.

See Kanamori and Magidor, *The evolution of large cardinal axioms in set theory*, §1,
pp. 108–109, and Jech, *Set Theory*, Chapter 10.
-/

public section

open Filter Cardinal

universe u

variable {κ : Cardinal.{u}} {I : Type u} {U : Ultrafilter I}

/-- An uncountable cardinal carrying a nonprincipal κ-complete ultrafilter. -/
def Cardinal.IsMeasurable (κ : Cardinal) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType,
    CardinalInterFilter (U : Filter κ.ord.ToType) κ ∧ ∀ a, U ≠ pure a

/-- Measurability in terms of a measure on the initial ordinal. -/
theorem Cardinal.isMeasurable_iff :
    κ.IsMeasurable ↔ ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType,
      CardinalInterFilter (U : Filter κ.ord.ToType) κ ∧ ∀ a, U ≠ pure a :=
  Iff.rfl

/-- The completeness of a countably complete nonprincipal ultrafilter is a measurable cardinal. -/
theorem Ultrafilter.isMeasurable_completeness [CountableInterFilter (U : Filter I)]
    (hU : ∀ a, U ≠ pure a) : U.completeness.IsMeasurable := by
  obtain ⟨f, hc, hf⟩ := U.exists_map_completeness hU
  refine Cardinal.isMeasurable_iff.mpr ⟨aleph_one_le_iff.mp ?_, U.map f, hc, hf⟩
  exact (U.cardinalInterFilter_iff_le_completeness hU).mp inferInstance

/-- A countably complete nonprincipal ultrafilter yields a measurable cardinal
no larger than the cardinality of its carrier. -/
theorem Ultrafilter.exists_isMeasurable_of_countableInterFilter (U : Ultrafilter I)
    [CountableInterFilter (U : Filter I)] (hU : ∀ a, U ≠ pure a) :
    ∃ κ : Cardinal.{u}, κ.IsMeasurable ∧ κ ≤ #I :=
  ⟨_, U.isMeasurable_completeness hU, U.completeness_le_mk⟩

/-- Measurability can be witnessed on a carrier of the given size. -/
theorem Cardinal.isMeasurable_iff_exists_ultrafilter :
    κ.IsMeasurable ↔ ℵ₀ < κ ∧ ∃ I : Type u, #I = κ ∧
      ∃ U : Ultrafilter I, CardinalInterFilter (U : Filter I) κ ∧ ∀ a, U ≠ pure a := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, κ.ord.ToType, by simp, h⟩
  · rintro ⟨hk, I, rfl, U, hc, hU⟩
    have := CardinalInterFilter.toCountableInterFilter (U : Filter I) hk
    exact U.completeness_eq_mk hU ▸ U.isMeasurable_completeness hU

/-- Measurable cardinals are exactly the uncountable completeness values of
nonprincipal ultrafilters, with no restriction on carrier size. -/
theorem Cardinal.isMeasurable_iff_exists_completeness :
    κ.IsMeasurable ↔ ℵ₀ < κ ∧ ∃ (I : Type u) (U : Ultrafilter I),
      (∀ a, U ≠ pure a) ∧ U.completeness = κ := by
  constructor
  · intro h
    obtain ⟨hk, I, rfl, U, hc, hU⟩ := isMeasurable_iff_exists_ultrafilter.mp h
    exact ⟨hk, I, U, hU, U.completeness_eq_mk hU⟩
  · rintro ⟨hk, I, U, hU, rfl⟩
    have := (U.cardinalInterFilter_iff_le_completeness hU).mpr le_rfl
    have := CardinalInterFilter.toCountableInterFilter (U : Filter I) hk
    exact U.isMeasurable_completeness hU

/-- The least size of a carrier of a countably complete nonprincipal ultrafilter
is itself measurable. -/
theorem Cardinal.isMeasurable_of_isLeast (h : IsLeast
    {c | ∃ (I : Type u) (U : Ultrafilter I), #I = c ∧
      CountableInterFilter (U : Filter I) ∧ ∀ a, U ≠ pure a} κ) : κ.IsMeasurable := by
  obtain ⟨I, U, hi, hc, hU⟩ := h.1
  obtain ⟨μ, hm, hμ⟩ := U.exists_isMeasurable_of_countableInterFilter hU
  obtain ⟨hk, J, hj, V, hv, hV⟩ := isMeasurable_iff_exists_ultrafilter.mp hm
  have hle := h.2 ⟨J, V, hj, CardinalInterFilter.toCountableInterFilter _ hk, hV⟩
  exact hle.antisymm (hμ.trans_eq hi) ▸ hm
