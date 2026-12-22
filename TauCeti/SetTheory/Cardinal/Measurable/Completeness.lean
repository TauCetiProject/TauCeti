/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CardinalInter
public import TauCeti.Order.Filter.Ultrafilter

/-!
# Completeness of an ultrafilter

An ultrafilter is κ-complete precisely when it selects a piece of every partition into
fewer than κ pieces. A first failure of intersection closure thus gives a nonprincipal
image on a set of size exactly the completeness. For countably complete nonprincipal
ultrafilters this constructs a measure on an uncountable cardinal.

See Jech, *Set Theory*, Chapter 10, and Kanamori, *The Higher Infinite*, §2.
-/

public section

open Set Filter Cardinal

universe u

namespace Ultrafilter

variable {I J : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}}

/-- The image of a κ-complete ultrafilter under any map is κ-complete. -/
instance cardinalInterFilter_map [CardinalInterFilter (U : Filter I) κ] (f : I → J) :
    CardinalInterFilter (U.map f : Filter J) κ :=
  inferInstanceAs (CardinalInterFilter (Filter.map f (U : Filter I)) κ)

/-- A principal ultrafilter is complete at every cardinal. -/
instance cardinalInterFilter_pure (a : I) :
    CardinalInterFilter (↑(pure a : Ultrafilter I) : Filter I) κ := by
  rw [coe_pure, ← principal_singleton]
  infer_instance

/-- Small unions belong to a complete ultrafilter exactly when one summand does. -/
theorem cardinal_iUnion_mem_iff [CardinalInterFilter (U : Filter I) κ]
    (hJ : #J < κ) {s : J → Set I} : (⋃ j, s j) ∈ U ↔ ∃ j, s j ∈ U := by
  rw [← not_iff_not]
  simp only [← compl_mem_iff_notMem, compl_iUnion, not_exists]
  exact Filter.cardinal_iInter_mem hJ

/-- The small-union criterion for completeness. -/
theorem cardinalInterFilter_iff_iUnion_mem :
    CardinalInterFilter (U : Filter I) κ ↔
      ∀ {α : Type u}, #α < κ → ∀ s : α → Set I, (⋃ j, s j) ∈ U → ∃ j, s j ∈ U := by
  refine ⟨fun _ _ hα _ ↦ (cardinal_iUnion_mem_iff hα).mp, fun h ↦ ⟨?_⟩⟩
  intro S hS hs
  by_contra hn
  have hc := compl_mem_iff_notMem.mpr hn
  rw [sInter_eq_iInter, compl_iInter] at hc
  obtain ⟨j, hj⟩ := h hS _ hc
  exact compl_mem_iff_notMem.mp hj (hs j j.property)

/-- The partition criterion, with pieces indexed by the values of a function.
Empty fibers are allowed and can never be selected. -/
theorem cardinalInterFilter_iff_existsUnique :
    CardinalInterFilter (U : Filter I) κ ↔
      ∀ {α : Type u}, #α < κ → ∀ f : I → α, ∃! a, {i | f i = a} ∈ U := by
  constructor
  · intro h α hα f
    have hu : (⋃ a, {i | f i = a}) ∈ U := by
      exact U.mem_of_superset U.univ_mem fun i _ ↦ mem_iUnion.mpr ⟨f i, rfl⟩
    obtain ⟨a, ha⟩ := (cardinal_iUnion_mem_iff hα).mp hu
    exact ⟨a, ha, fun b hb ↦ pure_injective
      ((map_eq_pure_iff.mpr hb).symm.trans (map_eq_pure_iff.mpr ha))⟩
  · refine fun h ↦ ⟨fun S hS hs ↦ ?_⟩
    by_contra hn
    obtain ⟨f, hf⟩ := exists_map_ne_pure_of_sInter_notMem hs hn
    obtain ⟨a, ha, -⟩ := h hS f
    exact hf a (map_eq_pure_iff.mpr ha)

/-- Every member of a nonprincipal κ-complete ultrafilter has size at least κ. -/
theorem le_mk_of_mem [CardinalInterFilter (U : Filter I) κ]
    (hU : ∀ a, U ≠ pure a) {s : Set I} (hs : s ∈ U) : κ ≤ #s := by
  by_contra! h
  rw [← iUnion_of_singleton_coe s] at hs
  obtain ⟨a, ha⟩ := (cardinal_iUnion_mem_iff h).mp hs
  exact hU a (eq_of_le (Filter.le_pure_iff.mpr ha))

/-- The least size of a family of members with intersection outside the ultrafilter.
For principal ultrafilters the infimum is over the empty set. -/
noncomputable def completeness (U : Ultrafilter I) : Cardinal.{u} :=
  sInf {c | ∃ S : Set (Set I), #S = c ∧ (∀ s ∈ S, s ∈ U) ∧ ⋂₀ S ∉ U}

/-- A principal ultrafilter has no failing family, so its completeness takes
the default value of the empty infimum. -/
@[simp] theorem completeness_pure (a : I) : (pure a : Ultrafilter I).completeness = 0 := by
  unfold completeness
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans Cardinal.sInf_empty
  rintro _ ⟨S, -, hs, hn⟩
  exact hn (mem_pure.mpr (mem_sInter.mpr fun s h ↦ mem_pure.mp (hs s h)))

/-- A family of members whose intersection lies outside the ultrafilter bounds its
completeness from above. -/
theorem completeness_le_mk_of_sInter_notMem {S : Set (Set I)}
    (hs : ∀ s ∈ S, s ∈ U) (hn : ⋂₀ S ∉ U) : U.completeness ≤ #S := by
  unfold completeness
  exact csInf_le (OrderBot.bddBelow _) ⟨S, rfl, hs, hn⟩

/-- The completeness is attained and is the first size at which intersections can fail. -/
theorem isLeast_completeness (hU : ∀ a, U ≠ pure a) :
    IsLeast {c | ∃ S : Set (Set I), #S = c ∧ (∀ s ∈ S, s ∈ U) ∧ ⋂₀ S ∉ U}
      U.completeness := by
  refine ⟨?_, ?_⟩
  · unfold completeness
    apply csInf_mem
    refine ⟨_, range (fun i : I ↦ ({i} : Set I)ᶜ), rfl, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact compl_mem_iff_notMem.mpr fun hi ↦ hU i (eq_of_le (Filter.le_pure_iff.mpr hi))
    · simp [← compl_iUnion, iUnion_of_singleton]
  · rintro _ ⟨S, rfl, hs, hn⟩
    exact completeness_le_mk_of_sInter_notMem hs hn

/-- The complete cardinals of a nonprincipal ultrafilter form a closed initial segment. -/
theorem cardinalInterFilter_iff_le_completeness (hU : ∀ a, U ≠ pure a) :
    CardinalInterFilter (U : Filter I) κ ↔ κ ≤ U.completeness := by
  have h := isLeast_completeness hU
  constructor
  · intro hc
    obtain ⟨S, hS, hs, hn⟩ := h.1
    exact le_of_not_gt fun ht ↦ hn (hc.cardinal_sInter_mem S (hS.trans_lt ht) hs)
  · refine fun hk ↦ ⟨fun S hS hs ↦ ?_⟩
    by_contra hn
    exact hS.not_ge (hk.trans (h.2 ⟨S, rfl, hs, hn⟩))

/-- Every ultrafilter is complete at its own completeness cardinal. -/
theorem cardinalInterFilter_completeness (U : Ultrafilter I) :
    CardinalInterFilter (U : Filter I) U.completeness := by
  by_cases hU : ∀ a, U ≠ pure a
  · exact (cardinalInterFilter_iff_le_completeness hU).mpr le_rfl
  · obtain ⟨a, rfl⟩ := not_forall_not.mp hU
    infer_instance

/-- A nonprincipal ultrafilter has completeness at least `ℵ₀`. -/
theorem aleph0_le_completeness (hU : ∀ a, U ≠ pure a) : ℵ₀ ≤ U.completeness :=
  (cardinalInterFilter_iff_le_completeness hU).mp (Filter.cardinalInterFilter_aleph0 _)

/-- A countably complete nonprincipal ultrafilter has uncountable completeness. -/
theorem aleph0_lt_completeness [CountableInterFilter (U : Filter I)]
    (hU : ∀ a, U ≠ pure a) : ℵ₀ < U.completeness :=
  aleph_one_le_iff.mp ((U.cardinalInterFilter_iff_le_completeness hU).mp inferInstance)

/-- The completeness cannot exceed the size of the underlying type. -/
theorem completeness_le_mk (U : Ultrafilter I) : U.completeness ≤ #I := by
  by_cases hU : ∀ a, U ≠ pure a
  · have := U.cardinalInterFilter_completeness
    simpa using le_mk_of_mem (κ := U.completeness) hU U.univ_mem
  · obtain ⟨a, rfl⟩ := not_forall_not.mp hU
    simp

/-- A nonprincipal ultrafilter complete up to the size of its carrier has exactly
that completeness. -/
theorem completeness_eq_mk [CardinalInterFilter (U : Filter I) #I]
    (hU : ∀ a, U ≠ pure a) : U.completeness = #I :=
  U.completeness_le_mk.antisymm
    ((U.cardinalInterFilter_iff_le_completeness hU).mp inferInstance)

/-- A nonprincipal ultrafilter projects to a measure on its completeness. -/
theorem exists_map_completeness (hU : ∀ a, U ≠ pure a) :
    ∃ f : I → U.completeness.ord.ToType,
      CardinalInterFilter (U.map f : Filter U.completeness.ord.ToType) U.completeness ∧
      ∀ a, U.map f ≠ pure a := by
  obtain ⟨S, hS, hs, hn⟩ := (isLeast_completeness hU).1
  obtain ⟨f, hf⟩ := exists_map_ne_pure_of_sInter_notMem hs hn
  obtain ⟨e⟩ : Nonempty (S ≃ U.completeness.ord.ToType) := Cardinal.eq.mp (by simpa using hS)
  have := U.cardinalInterFilter_completeness
  refine ⟨e ∘ f, inferInstance, fun a ha ↦ ?_⟩
  apply hf (e.symm a)
  simpa [Equiv.eq_symm_apply] using ha

end Ultrafilter
