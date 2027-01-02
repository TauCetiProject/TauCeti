/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import TauCeti.Order.Filter.Ultrafilter

/-!
# Completeness of an ultrafilter

An ultrafilter is κ-complete precisely when it selects a piece of every partition into
fewer than κ pieces. A first failure of intersection closure thus gives a nonprincipal
image on a set of size exactly the completeness. For countably complete nonprincipal
ultrafilters this constructs a measure on an uncountable cardinal.

A κ-complete nonprincipal ultrafilter also contains every set whose complement has fewer than κ
elements, and its carrier has more than `2 ^ μ` elements for every `μ < κ`. A κ-complete proper
filter on a preorder that contains every final segment forces the cofinality of the order to
be at least κ. These are the ingredients of the inaccessibility of measurable cardinals.

See Jech, *Set Theory*, Chapter 10, and Kanamori, *The Higher Infinite*, §2.
-/

public section

open Set Filter Cardinal

universe u v

/-- A κ-complete proper filter containing every final segment `Set.Ioi a` of a preorder
forces the cofinality of the order to be at least κ. -/
theorem Filter.le_cof_of_forall_Ioi_mem {α : Type u} [Preorder α] {l : Filter α} [l.NeBot]
    {κ : Cardinal.{u}} [CardinalInterFilter l κ] (h : ∀ a, Ioi a ∈ l) : κ ≤ Order.cof α := by
  -- The final segments above the members of a small cofinal set would have empty intersection.
  refine Order.le_cof_iff.mpr fun s hs ↦ le_of_not_gt fun hlt ↦ ?_
  have hmem := (cardinal_bInter_mem hlt).mpr fun a _ ↦ h a
  refine l.empty_notMem (l.mem_of_superset hmem fun x hx ↦ ?_)
  obtain ⟨a, ha, hxa⟩ := hs x
  exact (not_lt_of_ge hxa) (mem_iInter₂.mp hx a ha)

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

/-- Small unions belong to a complete ultrafilter exactly when one summand does. The index type may
lie in another universe than the carrier of the ultrafilter. -/
theorem cardinal_iUnion_mem_iff_lift [CardinalInterFilter (U : Filter I) κ] {J : Type v}
    (hJ : lift.{u} #J < lift.{v} κ) {s : J → Set I} : (⋃ j, s j) ∈ U ↔ ∃ j, s j ∈ U := by
  rw [← not_iff_not]
  simp only [← compl_mem_iff_notMem, compl_iUnion, not_exists, ← sInter_range]
  have hr : #(range fun j ↦ (s j)ᶜ) < κ := lift_lt.1 (mk_range_le_lift.trans_lt hJ)
  exact (cardinal_sInter_mem hr).trans forall_mem_range

/-- Small unions belong to a complete ultrafilter exactly when one summand does. -/
theorem cardinal_iUnion_mem_iff [CardinalInterFilter (U : Filter I) κ]
    (hJ : #J < κ) {s : J → Set I} : (⋃ j, s j) ∈ U ↔ ∃ j, s j ∈ U :=
  cardinal_iUnion_mem_iff_lift (lift_lt.2 hJ)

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

/-- A nonprincipal κ-complete ultrafilter contains every set whose complement has fewer than
κ elements. -/
theorem mem_of_mk_compl_lt [CardinalInterFilter (U : Filter I) κ]
    (hU : ∀ a, U ≠ pure a) {s : Set I} (hs : #(sᶜ : Set I) < κ) : s ∈ U :=
  not_not.mp fun h ↦ hs.not_ge (le_mk_of_mem hU (compl_mem_iff_notMem.mpr h))

/-- In a linear order, a nonprincipal κ-complete ultrafilter contains the final segment above
every point with fewer than κ predecessors. -/
theorem Ioi_mem_of_mk_Iio_lt [LinearOrder I] [CardinalInterFilter (U : Filter I) κ]
    (hU : ∀ a, U ≠ pure a) {a : I} (ha : #(Iio a) < κ) : Ioi a ∈ U := by
  have hIci : Ici a ∈ U := mem_of_mk_compl_lt hU (by rwa [compl_Ici])
  have hne : {a}ᶜ ∈ U :=
    compl_mem_iff_notMem.mpr fun h ↦ hU a (eq_of_le (Filter.le_pure_iff.mpr h))
  filter_upwards [hIci, hne] with x h1 h2 using h1.lt_of_ne' (mem_compl_singleton_iff.mp h2)

/-- The carrier of a nonprincipal κ-complete ultrafilter has more than `2 ^ μ` elements for
every `μ < κ`. -/
theorem two_power_lt_mk [CardinalInterFilter (U : Filter I) κ] (hU : ∀ a, U ≠ pure a)
    {μ : Cardinal.{u}} (hμ : μ < κ) : 2 ^ μ < #I := by
  induction μ using Cardinal.inductionOn with | _ J
  refine lt_of_not_ge fun h ↦ ?_
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (mk_set (α := J) ▸ h)
  classical
  -- For each `j`, one of `{i | j ∈ f i}` and its complement belongs to `U`.
  let B : J → Set I := fun j ↦ if {i | j ∈ f i} ∈ U then {i | j ∈ f i} else {i | j ∈ f i}ᶜ
  have hB : ∀ j, B j ∈ U := fun j ↦ by
    by_cases hj : {i | j ∈ f i} ∈ U
    · simp [B, hj]
    · simpa [B, hj] using compl_mem_iff_notMem.mpr hj
  have hmem : ⋂ j, B j ∈ U := (cardinal_iInter_mem hμ).mpr hB
  -- The values of `f` on `⋂ j, B j` all agree, so this member of `U` is a singleton.
  obtain ⟨a, ha⟩ := U.nonempty_of_mem hmem
  have hsub : ⋂ j, B j ⊆ {a} := fun i hi ↦ f.injective <| Set.ext fun j ↦ by
    have hi := mem_iInter.mp hi j
    have haj := mem_iInter.mp ha j
    by_cases hj : {i | j ∈ f i} ∈ U
    · simp only [B, hj, ↓reduceIte, mem_ofPred_eq] at hi haj
      exact iff_of_true hi haj
    · simp only [B, hj, ↓reduceIte, mem_compl_iff, mem_ofPred_eq] at hi haj
      exact iff_of_false hi haj
  exact hU a (eq_of_le (Filter.le_pure_iff.mpr (U.mem_of_superset hmem hsub)))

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
