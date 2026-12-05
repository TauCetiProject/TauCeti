/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Antichain
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.UpperLower.Closure

/-!
# Linked and centered sets, the Knaster property and the countable chain condition

For a preorder `P` of forcing conditions (smaller conditions are stronger), two conditions `p` and
`q` are compatible when they have a common strengthening, `∃ r, r ≤ p ∧ r ≤ q`; as elsewhere in
the forcing library this is written out explicitly. A set of conditions is

* *linked* when any two of its members are compatible, and
* *centered* when every nonempty finite subset has a common strengthening.

The preorder is *countably linked* (σ-linked), respectively *countably centered* (σ-centered),
when it is a countable union of linked, respectively centered, sets. It has the *Knaster property*
when every uncountable set of conditions has an uncountable linked subset, and it satisfies the
*countable chain condition* (ccc) when every antichain of pairwise incompatible conditions is
countable. These chain conditions are quantified externally, over all sets of conditions, and they
form the implication diagram

  countably centered → countably linked → Knaster → ccc.

Every countable preorder is countably centered (`TauCeti.Forcing.IsCountablyCentered.of_countable`).

All four properties of the preorder depend only on compatibility, and they are invariant under
dense maps. A monotone map `f : P → Q` with dense range (every `q` lies above some `f p`) carries
each of them from `P` to `Q`. Countable linkedness, the Knaster property and ccc pass back from `Q`
to `P` along any map which reflects compatibility; countable centeredness passes back along a
monotone, compatibility-reflecting map with dense range. Hence order isomorphisms and dense
embeddings, such as the passage to the separative quotient or to a completion, preserve and reflect
all four properties. Linked and centered *sets*, by contrast, belong to a chosen presentation.

The reflection of centeredness rests on a finite form of separativity
(`TauCeti.Forcing.exists_le_forall_le_of_forall_compatible`): if every strengthening of `p` is
compatible with each member of a finite set `t`, then `p` has a strengthening below all of `t`.

## Main declarations

* `TauCeti.Forcing.IsLinked`, `TauCeti.Forcing.IsCentered`: linked and centered sets.
* `TauCeti.Forcing.IsCountablyLinked`, `TauCeti.Forcing.IsCountablyCentered`: covers by countably
  many linked, respectively centered, sets.
* `TauCeti.Forcing.IsKnaster`: the Knaster property.
* `TauCeti.Forcing.IsCCC`: the countable chain condition.
* `TauCeti.Forcing.IsCountablyCentered.isCountablyLinked`,
  `TauCeti.Forcing.IsCountablyLinked.isKnaster`, `TauCeti.Forcing.IsKnaster.isCCC`: the
  implication diagram.
* `TauCeti.Forcing.isKnaster_iff_of_dense` and its siblings: invariance under dense maps.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter II, §2 (Martin's axiom and the countable chain condition) and its exercises.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 16 (Martin's
  axiom), where σ-centered forcings and the Knaster property appear.
-/

public section

namespace TauCeti.Forcing

open Set

variable {P Q : Type*}

section Preorder

variable [Preorder P] [Preorder Q] {s t : Set P} {p : P}

/-! ### Linked and centered sets -/

/-- A set of conditions is *linked* when any two of its members are compatible. -/
def IsLinked (s : Set P) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∃ r, r ≤ p ∧ r ≤ q

/-- A set of conditions is *centered* when every nonempty finite subset has a common
strengthening. -/
def IsCentered (s : Set P) : Prop :=
  ∀ u : Finset P, ↑u ⊆ s → u.Nonempty → BddBelow (u : Set P)

theorem isLinked_iff : IsLinked s ↔ ∀ p ∈ s, ∀ q ∈ s, ∃ r, r ≤ p ∧ r ≤ q :=
  Iff.rfl

theorem isCentered_iff :
    IsCentered s ↔ ∀ u : Finset P, ↑u ⊆ s → u.Nonempty → BddBelow (u : Set P) :=
  Iff.rfl

theorem IsLinked.mono (h : IsLinked s) (hts : t ⊆ s) : IsLinked t :=
  fun p hp q hq ↦ h p (hts hp) q (hts hq)

theorem IsCentered.mono (h : IsCentered s) (hts : t ⊆ s) : IsCentered t :=
  fun u hu hne ↦ h u (hu.trans hts) hne

/-- A set with a common strengthening is centered. -/
theorem isCentered_of_forall_le (h : ∀ q ∈ s, p ≤ q) : IsCentered s :=
  fun _ hu _ ↦ ⟨p, fun _ hq ↦ h _ (hu hq)⟩

@[simp]
theorem isLinked_empty : IsLinked (∅ : Set P) :=
  fun _ hp ↦ hp.elim

@[simp]
theorem isCentered_empty : IsCentered (∅ : Set P) :=
  fun _ hu ⟨_, hq⟩ ↦ (hu hq).elim

@[simp]
theorem isCentered_singleton (p : P) : IsCentered ({p} : Set P) :=
  isCentered_of_forall_le fun _ hq ↦ (mem_singleton_iff.1 hq).ge

/-- A centered set is linked. -/
theorem IsCentered.isLinked (h : IsCentered s) : IsLinked s := by
  classical
  intro p hp q hq
  obtain ⟨r, hr⟩ := h {p, q} (by simp [insert_subset_iff, hp, hq]) (Finset.insert_nonempty _ _)
  exact ⟨r, hr (by simp), hr (by simp)⟩

@[simp]
theorem isLinked_singleton (p : P) : IsLinked ({p} : Set P) :=
  (isCentered_singleton p).isLinked

/-- A linked set meets an antichain of pairwise incompatible conditions in at most one point. -/
theorem IsLinked.subsingleton_of_isAntichain (h : IsLinked s)
    (hs : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) s) : s.Subsingleton := by
  intro p hp q hq
  by_contra hne
  exact hs hp hq hne (h p hp q hq)

theorem IsLinked.image {f : P → Q} (hf : Monotone f) (h : IsLinked s) : IsLinked (f '' s) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨r, hrp, hrq⟩ := h p hp q hq
  exact ⟨f r, hf hrp, hf hrq⟩

theorem IsCentered.image {f : P → Q} (hf : Monotone f) (h : IsCentered s) :
    IsCentered (f '' s) := by
  classical
  intro u hu hne
  obtain ⟨u, hus, rfl⟩ := Finset.subset_set_image_iff.1 hu
  obtain ⟨r, hr⟩ := h u hus (Finset.image_nonempty.1 hne)
  refine ⟨f r, ?_⟩
  rw [Finset.coe_image]
  rintro _ ⟨q, hq, rfl⟩
  exact hf (hr hq)

theorem IsLinked.upperClosure (h : IsLinked s) : IsLinked (upperClosure s : Set P) := by
  intro p hp q hq
  obtain ⟨p', hp', hpp'⟩ := mem_upperClosure.1 hp
  obtain ⟨q', hq', hqq'⟩ := mem_upperClosure.1 hq
  obtain ⟨r, hrp, hrq⟩ := h p' hp' q' hq'
  exact ⟨r, hrp.trans hpp', hrq.trans hqq'⟩

theorem IsCentered.upperClosure (h : IsCentered s) : IsCentered (upperClosure s : Set P) := by
  classical
  intro u hu hne
  have : Nonempty P := ⟨hne.choose⟩
  -- Choose a member of `s` below each member of `u`.
  choose! g hgs hgu using fun q (hq : q ∈ u) ↦ mem_upperClosure.1 (hu hq)
  obtain ⟨r, hr⟩ := h (u.image g)
    (by rw [Finset.coe_image]; exact image_subset_iff.2 fun q hq ↦ hgs q hq) (hne.image g)
  exact ⟨r, fun q hq ↦ (hr (Finset.mem_coe.2 (Finset.mem_image_of_mem g hq))).trans (hgu q hq)⟩

/-- The preimage of a linked set under a map reflecting compatibility is linked. -/
theorem IsLinked.preimage {f : P → Q} (hf : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    {s : Set Q} (h : IsLinked s) : IsLinked (f ⁻¹' s) :=
  fun p hp q hq ↦ hf p q (h _ hp _ hq)

/-- A finite form of separativity: if every strengthening of `p` is compatible with each member
of a finite set `u`, then `p` has a strengthening below every member of `u`. -/
theorem exists_le_forall_le_of_forall_compatible {u : Finset P}
    (h : ∀ q ∈ u, ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) : ∃ r ≤ p, ∀ q ∈ u, r ≤ q := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | insert a u _ ih =>
    obtain ⟨r, hrp, hru⟩ := ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq)
    obtain ⟨s, hsr, hsa⟩ := h a (Finset.mem_insert_self a u) r hrp
    refine ⟨s, hsr.trans hrp, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hsa
    · exact hsr.trans (hru q hq)

/-- The preimage of a centered set under a monotone map which reflects compatibility and has
dense range is centered. -/
theorem IsCentered.preimage {f : P → Q} (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q)
    {s : Set Q} (h : IsCentered s) : IsCentered (f ⁻¹' s) := by
  classical
  intro u hu hne
  -- The images of the members of `u` have a common strengthening `q`, which lies above some
  -- `f p₀`; every strengthening of `p₀` is then compatible with each member of `u`.
  obtain ⟨q, hq⟩ := h (u.image f) (by rw [Finset.coe_image]; exact image_subset_iff.2 hu)
    (hne.image f)
  obtain ⟨p₀, hp₀⟩ := hd q
  obtain ⟨r, -, hr⟩ := exists_le_forall_le_of_forall_compatible (p := p₀) (u := u)
    fun p' hp' r hr ↦ hc r p' ⟨f r, le_rfl,
      (hf hr).trans (hp₀.trans (hq (Finset.mem_coe.2 (Finset.mem_image_of_mem f hp'))))⟩
  exact ⟨r, hr⟩

end Preorder

/-! ### Countable covers, the Knaster property and the countable chain condition -/

section Preorder

variable [Preorder P] [Preorder Q]

variable (P) in
/-- A preorder is *countably linked* (σ-linked) when it is the union of countably many linked
sets. -/
def IsCountablyLinked : Prop :=
  ∃ s : ℕ → Set P, (∀ n, IsLinked (s n)) ∧ ⋃ n, s n = univ

variable (P) in
/-- A preorder is *countably centered* (σ-centered) when it is the union of countably many centered
sets. -/
def IsCountablyCentered : Prop :=
  ∃ s : ℕ → Set P, (∀ n, IsCentered (s n)) ∧ ⋃ n, s n = univ

variable (P) in
/-- A preorder has the *Knaster property* when every uncountable set of conditions has an
uncountable linked subset. -/
def IsKnaster : Prop :=
  ∀ A : Set P, ¬A.Countable → ∃ B ⊆ A, ¬B.Countable ∧ IsLinked B

variable (P) in
/-- A preorder satisfies the *countable chain condition* (ccc) when every antichain of pairwise
incompatible conditions is countable. -/
def IsCCC : Prop :=
  ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → A.Countable

theorem isCountablyLinked_iff :
    IsCountablyLinked P ↔ ∃ s : ℕ → Set P, (∀ n, IsLinked (s n)) ∧ ⋃ n, s n = univ :=
  Iff.rfl

theorem isCountablyCentered_iff :
    IsCountablyCentered P ↔ ∃ s : ℕ → Set P, (∀ n, IsCentered (s n)) ∧ ⋃ n, s n = univ :=
  Iff.rfl

theorem isKnaster_iff :
    IsKnaster P ↔ ∀ A : Set P, ¬A.Countable → ∃ B ⊆ A, ¬B.Countable ∧ IsLinked B :=
  Iff.rfl

theorem isCCC_iff :
    IsCCC P ↔ ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → A.Countable :=
  Iff.rfl

omit [Preorder P] in
/-- A countable family of sets covering `P` can be reindexed by `ℕ`. -/
private theorem exists_nat_iUnion_eq_univ {ι : Sort*} [Countable ι] {S : Set P → Prop}
    (hS : S ∅) (s : ι → Set P) (hs : ∀ i, S (s i)) (hU : ⋃ i, s i = univ) :
    ∃ s' : ℕ → Set P, (∀ n, S (s' n)) ∧ ⋃ n, s' n = univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ ∅, fun _ ↦ hS, ?_⟩
    rw [iUnion_empty, ← hU, iUnion_of_empty]
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact ⟨s ∘ g, fun n ↦ hs (g n), by rw [← hU]; exact hg.iUnion_comp s⟩

/-- A preorder covered by countably many linked sets is countably linked. -/
theorem isCountablyLinked_of_iUnion_eq_univ {ι : Sort*} [Countable ι] (s : ι → Set P)
    (hs : ∀ i, IsLinked (s i)) (hU : ⋃ i, s i = univ) : IsCountablyLinked P :=
  exists_nat_iUnion_eq_univ isLinked_empty s hs hU

/-- A preorder covered by countably many centered sets is countably centered. -/
theorem isCountablyCentered_of_iUnion_eq_univ {ι : Sort*} [Countable ι] (s : ι → Set P)
    (hs : ∀ i, IsCentered (s i)) (hU : ⋃ i, s i = univ) : IsCountablyCentered P :=
  exists_nat_iUnion_eq_univ isCentered_empty s hs hU

/-- A countable preorder is countably centered. -/
theorem IsCountablyCentered.of_countable [Countable P] : IsCountablyCentered P :=
  isCountablyCentered_of_iUnion_eq_univ (fun p ↦ ({p} : Set P)) isCentered_singleton
    (iUnion_of_singleton P)

/-! ### The implication diagram -/

/-- A countably centered preorder is countably linked. -/
theorem IsCountablyCentered.isCountablyLinked (h : IsCountablyCentered P) :
    IsCountablyLinked P :=
  let ⟨s, hs, hU⟩ := h
  ⟨s, fun n ↦ (hs n).isLinked, hU⟩

/-- A countably linked preorder has the Knaster property. -/
theorem IsCountablyLinked.isKnaster (h : IsCountablyLinked P) : IsKnaster P := by
  obtain ⟨s, hs, hU⟩ := h
  intro A hA
  -- An uncountable set meets one of the countably many linked sets of the cover uncountably.
  obtain ⟨n, hn⟩ : ∃ n, ¬(A ∩ s n).Countable := by
    by_contra! H
    refine hA ((countable_iUnion H).mono fun p hp ↦ ?_)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ p)
    exact mem_iUnion.2 ⟨n, hp, hn⟩
  exact ⟨A ∩ s n, inter_subset_left, hn, (hs n).mono inter_subset_right⟩

/-- A preorder with the Knaster property satisfies the countable chain condition. -/
theorem IsKnaster.isCCC (h : IsKnaster P) : IsCCC P := by
  intro A hA
  by_contra hAc
  -- An uncountable antichain would contain an uncountable linked subset, but a linked antichain
  -- has at most one member.
  obtain ⟨B, hBA, hB, hBl⟩ := h A hAc
  exact hB (hBl.subsingleton_of_isAntichain (hA.subset hBA)).countable

/-- A countably linked preorder satisfies the countable chain condition. -/
theorem IsCountablyLinked.isCCC (h : IsCountablyLinked P) : IsCCC P :=
  h.isKnaster.isCCC

/-! ### Reflection along maps reflecting compatibility -/

/-- Countable linkedness passes back along any map which reflects compatibility. -/
theorem IsCountablyLinked.of_reflect_compatible (h : IsCountablyLinked Q) (f : P → Q)
    (hf : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') : IsCountablyLinked P :=
  let ⟨s, hs, hU⟩ := h
  ⟨fun n ↦ f ⁻¹' s n, fun n ↦ (hs n).preimage hf, by rw [← preimage_iUnion, hU, preimage_univ]⟩

/-- The Knaster property passes back along any map which reflects compatibility. -/
theorem IsKnaster.of_reflect_compatible (h : IsKnaster Q) (f : P → Q)
    (hf : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') : IsKnaster P := by
  intro A hA
  -- It suffices to find a linked set `C` of `Q` whose preimage meets `A` uncountably. If the
  -- image of `A` is countable, then uncountably many members of `A` share an image, and these are
  -- pairwise compatible; otherwise the image of `A` has an uncountable linked subset.
  obtain ⟨C, hC, hAC⟩ : ∃ C : Set Q, IsLinked C ∧ ¬(A ∩ f ⁻¹' C).Countable := by
    by_cases hfA : (f '' A).Countable
    · by_contra! H
      refine hA ((hfA.biUnion fun q _ ↦ H {q} (isLinked_singleton q)).mono fun p hp ↦ ?_)
      exact mem_biUnion (mem_image_of_mem f hp) ⟨hp, mem_singleton _⟩
    · obtain ⟨C, hCA, hC, hCl⟩ := h _ hfA
      refine ⟨C, hCl, fun hc ↦ hC ((hc.image f).mono ?_)⟩
      rintro q hq
      obtain ⟨p, hp, rfl⟩ := hCA hq
      exact ⟨p, ⟨hp, hq⟩, rfl⟩
  exact ⟨A ∩ f ⁻¹' C, inter_subset_left, hAC, (hC.preimage hf).mono inter_subset_right⟩

/-- The countable chain condition passes back along any map which reflects compatibility. -/
theorem IsCCC.of_reflect_compatible (h : IsCCC Q) (f : P → Q)
    (hf : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') : IsCCC P := by
  intro A hA
  -- Such a map is injective on an antichain and sends it to an antichain.
  have hinj : InjOn f A := fun p hp p' hp' hpp' ↦ by
    by_contra hne
    exact hA hp hp' hne (hf p p' ⟨f p, le_rfl, hpp'.le⟩)
  refine countable_of_injective_of_countable_image hinj (h _ ?_)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hne hc
  exact hA hp hp' (fun hpp' ↦ hne (congrArg f hpp')) (hf p p' hc)

/-- Countable centeredness passes back along a monotone map which reflects compatibility and has
dense range. -/
theorem IsCountablyCentered.of_reflect_compatible (h : IsCountablyCentered Q) (f : P → Q)
    (hf : Monotone f) (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : ∀ q, ∃ p, f p ≤ q) : IsCountablyCentered P :=
  let ⟨s, hs, hU⟩ := h
  ⟨fun n ↦ f ⁻¹' s n, fun n ↦ (hs n).preimage hf hc hd,
    by rw [← preimage_iUnion, hU, preimage_univ]⟩

/-! ### Transfer along monotone maps with dense range -/

/-- A choice of a condition below each member of the dense range of a monotone map reflects
compatibility. -/
private theorem reflect_compatible_choose {f : P → Q} (hf : Monotone f)
    (hd : ∀ q, ∃ p, f p ≤ q) (q q' : Q)
    (h : ∃ r, r ≤ (hd q).choose ∧ r ≤ (hd q').choose) : ∃ r, r ≤ q ∧ r ≤ q' :=
  let ⟨r, hr, hr'⟩ := h
  ⟨f r, (hf hr).trans (hd q).choose_spec, (hf hr').trans (hd q').choose_spec⟩

/-- Countable linkedness passes forward along a monotone map with dense range. -/
theorem IsCountablyLinked.of_dense (h : IsCountablyLinked P) (f : P → Q) (hf : Monotone f)
    (hd : ∀ q, ∃ p, f p ≤ q) : IsCountablyLinked Q :=
  h.of_reflect_compatible _ (reflect_compatible_choose hf hd)

/-- Countable centeredness passes forward along a monotone map with dense range. -/
theorem IsCountablyCentered.of_dense (h : IsCountablyCentered P) (f : P → Q) (hf : Monotone f)
    (hd : ∀ q, ∃ p, f p ≤ q) : IsCountablyCentered Q := by
  obtain ⟨s, hs, hU⟩ := h
  -- The upward closures of the images of a centered cover form a centered cover.
  refine ⟨fun n ↦ (upperClosure (f '' s n) : Set Q), fun n ↦ ((hs n).image hf).upperClosure,
    eq_univ_of_forall fun q ↦ ?_⟩
  obtain ⟨p, hp⟩ := hd q
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ p)
  exact mem_iUnion.2 ⟨n, mem_upperClosure.2 ⟨f p, mem_image_of_mem f hn, hp⟩⟩

/-- The Knaster property passes forward along a monotone map with dense range. -/
theorem IsKnaster.of_dense (h : IsKnaster P) (f : P → Q) (hf : Monotone f)
    (hd : ∀ q, ∃ p, f p ≤ q) : IsKnaster Q :=
  h.of_reflect_compatible _ (reflect_compatible_choose hf hd)

/-- The countable chain condition passes forward along a monotone map with dense range. -/
theorem IsCCC.of_dense (h : IsCCC P) (f : P → Q) (hf : Monotone f)
    (hd : ∀ q, ∃ p, f p ≤ q) : IsCCC Q :=
  h.of_reflect_compatible _ (reflect_compatible_choose hf hd)

/-! ### Invariance under dense maps -/

/-- Countable linkedness is invariant under a monotone, compatibility-reflecting map with dense
range. -/
theorem isCountablyLinked_iff_of_dense (f : P → Q) (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q) :
    IsCountablyLinked P ↔ IsCountablyLinked Q :=
  ⟨fun h ↦ h.of_dense f hf hd, fun h ↦ h.of_reflect_compatible f hc⟩

/-- Countable centeredness is invariant under a monotone, compatibility-reflecting map with dense
range. -/
theorem isCountablyCentered_iff_of_dense (f : P → Q) (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q) :
    IsCountablyCentered P ↔ IsCountablyCentered Q :=
  ⟨fun h ↦ h.of_dense f hf hd, fun h ↦ h.of_reflect_compatible f hf hc hd⟩

/-- The Knaster property is invariant under a monotone, compatibility-reflecting map with dense
range. -/
theorem isKnaster_iff_of_dense (f : P → Q) (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q) :
    IsKnaster P ↔ IsKnaster Q :=
  ⟨fun h ↦ h.of_dense f hf hd, fun h ↦ h.of_reflect_compatible f hc⟩

/-- The countable chain condition is invariant under a monotone, compatibility-reflecting map with
dense range. -/
theorem isCCC_iff_of_dense (f : P → Q) (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : ∀ q, ∃ p, f p ≤ q) :
    IsCCC P ↔ IsCCC Q :=
  ⟨fun h ↦ h.of_dense f hf hd, fun h ↦ h.of_reflect_compatible f hc⟩

end Preorder

end TauCeti.Forcing

/-! ### Invariance under order isomorphisms -/

namespace OrderIso

open TauCeti.Forcing

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- An order isomorphism reflects compatibility. -/
private theorem reflect_compatible (e : P ≃o Q) (p p' : P) (h : ∃ r, r ≤ e p ∧ r ≤ e p') :
    ∃ r, r ≤ p ∧ r ≤ p' :=
  let ⟨r, hr, hr'⟩ := h
  ⟨e.symm r, e.symm_apply_le.2 hr, e.symm_apply_le.2 hr'⟩

/-- An order isomorphism has dense range. -/
private theorem exists_apply_le (e : P ≃o Q) (q : Q) : ∃ p, e p ≤ q :=
  ⟨e.symm q, (e.apply_symm_apply q).le⟩

/-- Countable linkedness is invariant under order isomorphisms. -/
theorem isCountablyLinked_iff (e : P ≃o Q) : IsCountablyLinked P ↔ IsCountablyLinked Q :=
  isCountablyLinked_iff_of_dense e e.monotone e.reflect_compatible e.exists_apply_le

/-- Countable centeredness is invariant under order isomorphisms. -/
theorem isCountablyCentered_iff (e : P ≃o Q) : IsCountablyCentered P ↔ IsCountablyCentered Q :=
  isCountablyCentered_iff_of_dense e e.monotone e.reflect_compatible e.exists_apply_le

/-- The Knaster property is invariant under order isomorphisms. -/
theorem isKnaster_iff (e : P ≃o Q) : IsKnaster P ↔ IsKnaster Q :=
  isKnaster_iff_of_dense e e.monotone e.reflect_compatible e.exists_apply_le

/-- The countable chain condition is invariant under order isomorphisms. -/
theorem isCCC_iff (e : P ≃o Q) : IsCCC P ↔ IsCCC Q :=
  isCCC_iff_of_dense e e.monotone e.reflect_compatible e.exists_apply_le

end OrderIso
