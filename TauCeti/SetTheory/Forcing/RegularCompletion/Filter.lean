/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.PFilter.Map
public import TauCeti.Order.PrimeIdeal
public import TauCeti.SetTheory.Forcing.RegularCompletion
public import TauCeti.SetTheory.Forcing.RegularCompletion.Atoms

/-!
# Filters of conditions and the filters they generate in a completion

Let `e : CompletionMap P B` be a completion map of a preorder `P` of forcing conditions into a
Boolean algebra `B` (smaller conditions are stronger). A filter `G` of conditions generates the
filter `U_G = {b | ∃ p ∈ G, e p ≤ b}` of `B`, the transported filter `G.map e`
(`Order.PFilter.map`): the least filter of `B` containing the image of `G`. This is how a filter
of conditions is read on the Boolean side, for instance to value Boolean-weighted names or to
compare a generic extension with a quotient of a Boolean-valued model. This file relates `G` and
`U_G` and states which conditions and Boolean elements each statement quantifies over.

* `U_G` is proper: it does not contain `⊥`, because conditions are sent to nonzero elements.
* `U_G` recovers `G`, in the sense that `e p ∈ U_G ↔ p ∈ G`, when `P` is separative, and also
  when `G` meets, for every condition `q`, the dense set of conditions that either strengthen `q`
  or are incompatible with `q`. Some hypothesis is needed: if `p < q` are the only conditions,
  then `P` is not separative, both are sent to `⊤`, and the filter `{q}` generates a filter
  containing `e p`.
* More generally, if the images of a family of conditions `r j` lie below `b` and have supremum
  `b`, then a filter `G` meeting the dense set of conditions that strengthen some `r j` or have
  image disjoint from `b` contains `b` in `U_G` exactly when it contains some `r j`. This is how a
  generic filter reads a weight `b` that a name lists through such a refining family, for instance
  through a maximal antichain below `b`.
* `U_G` contains `b` or `bᶜ` exactly when `G` meets the dense open set of conditions whose image
  lies below `b` or below `bᶜ`. Hence `U_G` is prime, that is an ultrafilter, exactly when `G`
  meets each of these sets. This is not automatic: a filter generic for a family of dense sets is
  only guaranteed to meet the decision sets in that family, so `U_G` is only guaranteed to decide
  the corresponding elements. If `G` contains a condition whose strengthenings are pairwise
  compatible, its image is an atom and `U_G` is the principal ultrafilter of that atom. For a
  complete `B` and a filter `G` with a countable subset below which all of `G` lies, for instance
  when there are countably many conditions, this is the only way `U_G` can be an ultrafilter: a
  filter of a countable atomless forcing never generates an ultrafilter of its completion.
* A set `D ⊆ B` of Boolean elements meets `U_G` exactly when `G` meets the conditions whose image
  lies below a member of `D`; these conditions are dense when `D` is dense among the nonzero
  elements of `B`.
* For a separative `P`, the completion map reflects the order
  (`TauCeti.Forcing.CompletionMap.apply_le_apply_iff_of_separative`), so the general results on
  transport along order-reflecting maps apply: generating filters is an order embedding of the
  filters of `P` into the filters of `B` (`Order.PFilter.map_le_map_iff`), and its image consists
  of the filters `U` with the local range condition (`Order.PFilter.exists_map_eq_iff`): every
  member of `U` lies above the image of a condition whose image is in `U`. Such a `U` comes from
  the filter `e ⁻¹' U` of conditions (`Order.PFilter.comap`).
* For an arbitrary preorder, generating filters is an order isomorphism between two classes of
  filters singled out by dense tests. On the side of `P` they are the filters meeting, for every
  condition `q`, the dense set of conditions that strengthen `q` or are incompatible with `q`. On
  the side of `B` they are the filters with the local range condition meeting, for all conditions
  `p` and `q`, the images of the *pair test* of conditions that strengthen both `p` and `q` or are
  incompatible with one of them; the pair tests are dense
  (`isCoinitial_setOf_le_and_le_or_not_compatible`). The inverse again takes `U` to the
  filter `e ⁻¹' U`. The pair tests are what makes `e ⁻¹' U` directed: without separativity, the
  local range condition only provides a condition `r` with `e r ≤ e p ⊓ e q`, which says that
  every strengthening of `r` is compatible with `p` and with `q`, not that `r ≤ p` and `r ≤ q`.

## Main declarations

* `TauCeti.Forcing.CompletionMap.bot_notMem_map`: `U_G` is proper.
* `TauCeti.Forcing.CompletionMap.apply_mem_map_iff_of_forall_exists`: `U_G` recovers `G` for a
  filter meeting the sets `{r | r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q}`, which are dense. For a separative
  `P` this is `Order.PFilter.apply_mem_map_iff` applied to
  `TauCeti.Forcing.CompletionMap.apply_le_apply_iff_of_separative`.
* `TauCeti.Forcing.CompletionMap.mem_map_iff_exists_mem` and
  `TauCeti.Forcing.CompletionMap.isCoinitial_setOf_exists_le_or_disjoint`: reading `b ∈ U_G` off
  a refining family of `b`.
* `TauCeti.Forcing.CompletionMap.isPrime_map_iff`: `U_G` is prime exactly when `G`
  meets every decision set `{p | e p ≤ b ∨ e p ≤ bᶜ}`; these are dense
  (`TauCeti.Forcing.CompletionMap.isCoinitial_setOf_le_or_le_compl`).
* `TauCeti.Forcing.CompletionMap.isPrime_map_of_mem`: a filter containing a condition whose
  strengthenings are pairwise compatible generates an ultrafilter.
* `TauCeti.Forcing.CompletionMap.isPrime_map_iff_of_countable`: for a complete `B`, a filter with
  a countable coinitial subset generates an ultrafilter only in this way.
* `TauCeti.Forcing.CompletionMap.not_isPrime_map`: for a countable atomless preorder and a
  complete `B`, no filter generates an ultrafilter.
* `TauCeti.Forcing.CompletionMap.isCoinitial_preimage_lowerClosure`: the conditions that Boolean
  tests pull back to (`Order.PFilter.exists_mem_map_iff`) are dense.
* `TauCeti.Forcing.CompletionMap.isPFilter_preimage_of_forall_exists`: for an arbitrary `P`, the
  conditions whose image lies in a proper filter `U` meeting the pair tests form a filter.
* `TauCeti.Forcing.CompletionMap.mapOrderIso`: for an arbitrary `P`, the order
  isomorphism between the filters of conditions meeting the single tests and the filters of `B`
  with the local range condition meeting the pair tests.
* `TauCeti.Forcing.mem_map_regularCompletionMap`: along the canonical map into `RO(P)`,
  a regular cut lies in `U_G` exactly when it contains a member of `G`.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14: generic filters
  on a separative partial order and on its completion.
* Joel David Hamkins and Daniel Evan Seabold, *Well-founded Boolean ultrapowers as large cardinal
  embeddings*, arXiv:1206.6075 (2012), Section 8: when a filter of conditions generates an
  ultrafilter of the completion.
-/

public section

namespace TauCeti.Forcing

open Order PFilter

variable {P : Type*} [Preorder P]

namespace CompletionMap

variable {B : Type*} [BooleanAlgebra B] (e : CompletionMap P B) {G : PFilter P} {U : PFilter B}
  {p : P} {b : B}

/-- A filter of `B` with the local range condition is proper: it does not contain `⊥`, as no
condition is sent to `⊥`. -/
theorem bot_notMem_of_forall_exists_apply_mem_le (hU : ∀ b ∈ U, ∃ p, e p ∈ U ∧ e p ≤ b) :
    ⊥ ∉ U := fun h ↦ by
  obtain ⟨p, -, hp⟩ := hU ⊥ h
  exact e.ne_bot p (le_bot_iff.1 hp)

/-- The generated filter is proper: it does not contain `⊥`. -/
theorem bot_notMem_map : ⊥ ∉ G.map e :=
  e.bot_notMem_of_forall_exists_apply_mem_le fun _ ↦ exists_apply_mem_map_and_le e

/-! ### Recovering the filter of conditions -/

/-- Let the images of the conditions `r j` lie below `b`. If `G` contains a condition that
strengthens some `r j` or whose image is disjoint from `b`, then the filter generated by `G`
contains `b` exactly when `G` contains some `r j`. When the images of the `r j` have supremum `b`,
for instance when the `r j` list a maximal antichain among the conditions whose image lies below
`b`, these conditions are dense
(`TauCeti.Forcing.CompletionMap.isCoinitial_setOf_exists_le_or_disjoint`). -/
theorem mem_map_iff_exists_mem {ι : Sort*} {r : ι → P} (hr : ∀ j, e (r j) ≤ b)
    (hG : ∃ q ∈ G, (∃ j, q ≤ r j) ∨ Disjoint (e q) b) :
    b ∈ G.map e ↔ ∃ j, r j ∈ G := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ (mem_map e).2 ⟨r j, hj, hr j⟩⟩
  obtain ⟨p, hp, hpb⟩ := (mem_map e).1 h
  obtain ⟨q, hq, ⟨j, hqj⟩ | hqb⟩ := hG
  · exact ⟨j, G.mem_of_le hqj hq⟩
  · -- A common strengthening of `p` and `q` in `G` would have its image below both `e q` and `b`.
    obtain ⟨s, -, hsp, hsq⟩ := G.directed p hp q hq
    exact absurd (hqb.mono_left (OrderHomClass.mono e hsq) |>.eq_bot_of_le
      ((OrderHomClass.mono e hsp).trans hpb)) (e.ne_bot s)

/-- If `G` meets, for every condition `q`, the set of conditions that strengthen `q` or are
incompatible with `q`, then the filter generated by `G` contains the image of exactly the members
of `G`. These sets are dense: a condition compatible with `q` has a strengthening below `q`, and
one incompatible with `q` belongs to the set. So this holds for every filter generic for a family
of dense sets containing them; `P` need not be separative. -/
theorem apply_mem_map_iff_of_forall_exists
    (hG : ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q) :
    e p ∈ G.map e ↔ p ∈ G := by
  obtain ⟨r, hr, hrp⟩ := hG p
  refine (e.mem_map_iff_exists_mem (r := fun _ : Unit ↦ p) (fun _ ↦ le_rfl)
    ⟨r, hr, hrp.imp (fun h ↦ ⟨(), h⟩) fun h ↦ ?_⟩).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
  exact e.disjoint_iff.2 h

/-! ### Deciding Boolean elements -/

/-- The conditions deciding `b`, those whose image lies below `b` or below `bᶜ`, are dense. -/
theorem isCoinitial_setOf_le_or_le_compl (b : B) : IsCoinitial {p | e p ≤ b ∨ e p ≤ bᶜ} :=
  fun p ↦ by
  by_cases h : e p ⊓ b = ⊥
  · exact ⟨p, Or.inr (_root_.disjoint_iff.2 h).le_compl_right, le_rfl⟩
  · obtain ⟨r, hrp, hr⟩ := e.exists_le_apply_le_of_inf_ne_bot h
    exact ⟨r, Or.inl hr, hrp⟩

/-- If `bᶜ` lies below the join of the `c i`, the conditions whose image lies below `b` or below
some `c i` are dense: a condition whose image is not below `b` meets `bᶜ`, hence some `c i`, and
can be strengthened into it. -/
theorem isCoinitial_setOf_le_or_exists_le {C : Type*} [CompleteBooleanAlgebra C]
    (f : CompletionMap P C) {ι : Sort*} {b : C} {c : ι → C} (h : bᶜ ≤ ⨆ i, c i) :
    IsCoinitial {p | f p ≤ b ∨ ∃ i, f p ≤ c i} := fun p ↦ by
  by_cases hp : f p ≤ b
  · exact ⟨p, .inl hp, le_rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, f p ⊓ c i ≠ ⊥ := by
    by_contra! hc
    refine hp (disjoint_compl_right_iff.1 (disjoint_iff_inf_le.2 ?_))
    calc f p ⊓ bᶜ
        _ ≤ f p ⊓ ⨆ i, c i := inf_le_inf_left _ h
        _ = ⨆ i, f p ⊓ c i := inf_iSup_eq _ _
        _ ≤ ⊥ := iSup_le fun i ↦ (hc i).le
  obtain ⟨q, hqp, hq⟩ := f.exists_le_apply_le_of_inf_ne_bot hi
  exact ⟨q, .inr ⟨i, hq⟩, hqp⟩

/-- The conditions deciding `b` form a lower set. -/
theorem isLowerSet_setOf_le_or_le_compl (b : B) : IsLowerSet {p | e p ≤ b ∨ e p ≤ bᶜ} :=
  fun _ _ hqp hp ↦ hp.imp (OrderHomClass.mono e hqp).trans (OrderHomClass.mono e hqp).trans

/-- The filter generated by `G` decides `b` exactly when `G` meets the conditions deciding `b`. -/
theorem mem_or_compl_mem_map_iff :
    b ∈ G.map e ∨ bᶜ ∈ G.map e ↔ ∃ p ∈ G, e p ≤ b ∨ e p ≤ bᶜ := by
  simp only [mem_map, and_or_left, exists_or]

/-- The filter generated by `G` is prime, that is an ultrafilter, exactly when `G` meets the
conditions deciding `b`, for every `b`. -/
theorem isPrime_map_iff :
    (G.map e).IsPrime ↔ ∀ b, ∃ p ∈ G, e p ≤ b ∨ e p ≤ bᶜ := by
  simp only [PFilter.isPrime_iff_mem_or_compl_mem e.bot_notMem_map, mem_or_compl_mem_map_iff]

/-- If `G` contains a condition whose strengthenings are pairwise compatible, then the filter it
generates is prime: it is the principal ultrafilter of the image of that condition, an atom. -/
theorem isPrime_map_of_mem (hp : p ∈ G)
    (h : ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r) : (G.map e).IsPrime :=
  PFilter.isPrime_of_isAtom_mem e.bot_notMem_map (e.isAtom_apply_iff.2 h)
    (apply_mem_map e hp)

/-! ### Boolean tests -/

/-- If a set `D` of Boolean elements is dense among the nonzero elements, then the conditions
whose image lies below a member of `D` are dense. -/
theorem isCoinitial_preimage_lowerClosure {D : Set B} (hD : ∀ b ≠ ⊥, ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ b) :
    IsCoinitial (e ⁻¹' lowerClosure D) := fun q ↦ by
  obtain ⟨d, hd, hd₀, hdq⟩ := hD (e q) (e.ne_bot q)
  obtain ⟨r, hrq, hr⟩ := e.exists_le_apply_le_of_le hd₀ hdq
  exact ⟨r, ⟨d, hd, hr⟩, hrq⟩

/-! ### The filters generated over an arbitrary preorder -/

/-- If the conditions whose image lies in a proper filter `U` of `B` meet every pair test, that
is, if for all conditions `p` and `q` some condition `r` with `e r ∈ U` strengthens both `p` and `q`
or is incompatible with one of them, then they form a filter. The pair tests are dense
(`isCoinitial_setOf_le_and_le_or_not_compatible`); `P` need not be separative. -/
theorem isPFilter_preimage_of_forall_exists (hU : ⊥ ∉ U)
    (hUt : ∀ p q, ∃ r, e r ∈ U ∧
      ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)) :
    IsPFilter (e ⁻¹' (U : Set B)) := by
  -- Two conditions whose images lie in `U` are compatible, as their images meet in `U`.
  have hcomp {p q : P} (hp : e p ∈ U) (hq : e q ∈ U) : ∃ s, s ≤ p ∧ s ≤ q :=
    e.inf_ne_bot_iff.1 fun h ↦ hU (h ▸ U.inf_mem hp hq)
  -- `B` is nontrivial, so there is a condition, and its pair test meets the preimage of `U`.
  obtain ⟨p₀, -⟩ := e.exists_le fun h : (⊤ : B) = ⊥ ↦ hU (h ▸ U.top_mem)
  obtain ⟨r, hr, -⟩ := hUt p₀ p₀
  refine .of_def ⟨r, hr⟩ (fun p hp q hq ↦ ?_) fun hpq hp ↦ U.mem_of_le (OrderHomClass.mono e hpq) hp
  obtain ⟨r, hr, ⟨hrp, hrq⟩ | hrp | hrq⟩ := hUt p q
  · exact ⟨r, hr, hrp, hrq⟩
  · exact absurd (hcomp hr hp) hrp
  · exact absurd (hcomp hr hq) hrq

/-- **The filter correspondence for an arbitrary preorder of conditions.** Generating filters is
an order isomorphism from the filters of conditions meeting, for every condition `q`, the dense set
of conditions that strengthen `q` or are incompatible with `q`, onto the filters `U` of `B` with
the local range condition that meet every pair test: for all conditions `p` and `q`, `U` contains
the image of a condition that strengthens both or is incompatible with one of them. The inverse
takes `U` to the filter of the conditions whose image lies in `U`
(`TauCeti.Forcing.CompletionMap.mem_mapOrderIso_symm_apply`). Every filter generic for
a family of dense sets containing the single tests belongs to the domain. -/
def mapOrderIso :
    {G : PFilter P // ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q} ≃o
      {U : PFilter B // (∀ b ∈ U, ∃ p, e p ∈ U ∧ e p ≤ b) ∧ ∀ p q, ∃ r, e r ∈ U ∧
        ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)} where
  toFun G := ⟨G.val.map e, fun _ ↦ exists_apply_mem_map_and_le e, fun p q ↦
    let ⟨r, hr, h⟩ := PFilter.exists_mem_le_and_le_or_not_compatible G.property p q
    ⟨r, apply_mem_map e hr, h⟩⟩
  invFun U := ⟨(e.isPFilter_preimage_of_forall_exists
      (e.bot_notMem_of_forall_exists_apply_mem_le U.property.1) U.property.2).toPFilter, fun q ↦
    -- The pair test of `q` and `q` is the single test of `q`.
    let ⟨r, hr, h⟩ := U.property.2 q q
    ⟨r, (IsPFilter.mem_toPFilter _).2 hr, by simpa only [and_self, or_self] using h⟩⟩
  left_inv G := Subtype.ext <| SetLike.ext fun _ ↦
    (IsPFilter.mem_toPFilter _).trans (e.apply_mem_map_iff_of_forall_exists G.property)
  right_inv U := Subtype.ext <|
    map_eq_of_forall_mem_iff e (fun _ ↦ IsPFilter.mem_toPFilter _) U.property.1
  map_rel_iff' {_ H} := map_le_map_iff_of_forall_apply_mem_iff e fun _ ↦
    e.apply_mem_map_iff_of_forall_exists H.property

@[simp]
theorem coe_mapOrderIso_apply
    (G : {G : PFilter P // ∀ q, ∃ r ∈ G, r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q}) :
    (e.mapOrderIso G : PFilter B) = G.val.map e :=
  (rfl)

@[simp]
theorem mem_mapOrderIso_symm_apply
    (U : {U : PFilter B // (∀ b ∈ U, ∃ p, e p ∈ U ∧ e p ≤ b) ∧ ∀ p q, ∃ r, e r ∈ U ∧
      ((r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q)}) :
    p ∈ (e.mapOrderIso.symm U : PFilter P) ↔ e p ∈ (U : PFilter B) :=
  (Iff.rfl)

section CompleteBooleanAlgebra

variable {B : Type*} [CompleteBooleanAlgebra B] (e : CompletionMap P B) {b : B}

/-- If the images of the conditions `r j` have supremum at least `b`, then the conditions that
strengthen some `r j` or whose image is disjoint from `b` are dense. If moreover each image
`e (r j)` lies below `b`, a filter meeting them contains `b` in its generated filter exactly when it
contains some `r j` (`TauCeti.Forcing.CompletionMap.mem_map_iff_exists_mem`). -/
theorem isCoinitial_setOf_exists_le_or_disjoint {ι : Sort*} {r : ι → P}
    (hr : b ≤ ⨆ j, e (r j)) : IsCoinitial {q | (∃ j, q ≤ r j) ∨ Disjoint (e q) b} := fun q ↦ by
  by_cases hqb : Disjoint (e q) b
  · exact ⟨q, Or.inr hqb, le_rfl⟩
  obtain ⟨q', hq'q, hq'b⟩ := e.exists_le_apply_le_of_inf_ne_bot (_root_.disjoint_iff.not.1 hqb)
  have hq' : e q' ≤ ⨆ a ∈ Set.range r, e a := by
    rw [iSup_range]
    exact hq'b.trans hr
  obtain ⟨_, ⟨j, rfl⟩, s, hsq', hsj⟩ := e.le_iSup₂_iff.1 hq' q' le_rfl
  exact ⟨s, Or.inl ⟨j, hsj⟩, hsq'.trans hq'q⟩

/-- **Countably generated filters and ultrafilters.** If every member of a filter `G` of
conditions lies above a member of a countable subset `S` of `G`, for instance if there are
countably many conditions, then `G` generates an ultrafilter of the complete Boolean algebra `B`
exactly when `G` contains a condition whose strengthenings are pairwise compatible, that is, whose
image is an atom. -/
theorem isPrime_map_iff_of_countable {G : PFilter P} {S : Set P} (hS : S.Countable)
    (hSG : S ⊆ G) (hGS : IsCoinitialFor (G : Set P) S) :
    (G.map e).IsPrime ↔ ∃ p ∈ G, ∀ q ≤ p, ∀ r ≤ p, ∃ s, s ≤ q ∧ s ≤ r := by
  refine ⟨fun hG ↦ ?_, fun ⟨p, hp, hpa⟩ ↦ e.isPrime_map_of_mem hp hpa⟩
  obtain ⟨a, ha, haa⟩ := hG.exists_isAtom_mem_of_countable (hS.image e)
    (Set.image_subset_iff.2 fun p hp ↦ apply_mem_map e (hSG hp)) fun b hb ↦ by
      obtain ⟨p, hp, hpb⟩ := (mem_map e).1 hb
      obtain ⟨s, hs, hsp⟩ := hGS hp
      exact ⟨e s, Set.mem_image_of_mem e hs, (OrderHomClass.mono e hsp).trans hpb⟩
  obtain ⟨p, hp, hpa⟩ := (mem_map e).1 ha
  rw [← (haa.le_iff_eq (e.ne_bot p)).1 hpa] at haa
  exact ⟨p, hp, e.isAtom_apply_iff.1 haa⟩

/-- **Countable atomless forcing generates no ultrafilter.** If there are countably many
conditions and every condition has two incompatible strengthenings
(`TauCeti.Forcing.IsAtomless`), then no filter `G` of conditions generates an ultrafilter of the
complete Boolean algebra `B`, generic or not: some `b` is such that `G` contains no condition
whose image lies below `b` or below `bᶜ`. In particular no filter meets all the dense sets
`{p | e p ≤ b ∨ e p ≤ bᶜ}`, so a filter that is generic for a family of dense sets decides only
some elements of `B`, never all of them. This applies to Cohen forcing on countably many
coordinates. -/
theorem not_isPrime_map [Countable P] (hP : IsAtomless P) (G : PFilter P) :
    ¬(G.map e).IsPrime := fun hG ↦ by
  obtain ⟨p, -, hp⟩ := (e.isPrime_map_iff_of_countable (Set.to_countable _) subset_rfl
    fun p hp ↦ ⟨p, hp, le_rfl⟩).1 hG
  obtain ⟨q, hq, r, hr, hqr⟩ := isAtomless_iff.1 hP p
  exact hqr (hp q hq r hr)

end CompleteBooleanAlgebra

end CompletionMap

/-- An element of the regular-open completion `RO(P)` lies in the filter generated by `G` along the
canonical map exactly when it contains a member of `G`. -/
theorem mem_map_regularCompletionMap {G : PFilter P} {b : RegularCompletion P} :
    b ∈ G.map regularCompletionMap ↔ ∃ p ∈ G, p ∈ (b : LowerSet P) := by
  simp only [mem_map, coe_regularCompletionMap, regularCondition_le_iff]

end TauCeti.Forcing
