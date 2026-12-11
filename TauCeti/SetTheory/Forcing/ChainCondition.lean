/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Finset.Order
public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Data.Set.Countable
public import TauCeti.Order.Cofinal

/-!
# Linked and centered sets, the Knaster property and the countable chain condition

Let `P` be a preorder of forcing conditions, smaller conditions being stronger. Two conditions are
*compatible* when they have a common strengthening, `∃ r, r ≤ p ∧ r ≤ q`. This file develops the
external width properties of `P` which control antichains, and the implications between them:

* a set of conditions is *linked* when any two of its members are compatible, and *centered* when
  every nonempty finite subfamily has a common strengthening;
* `P` is *σ-centered* (respectively *σ-linked*) when it is the union of countably many centered
  (respectively linked) sets;
* `P` has the *Knaster property* when every uncountable set of conditions has an uncountable linked
  subset;
* `P` has the *countable chain condition* (is *ccc*) when every antichain of pairwise incompatible
  conditions is countable.

Then σ-centered implies σ-linked, which implies Knaster, which implies ccc. A countable preorder is
σ-centered, so for an externally countable preorder of conditions all four properties hold. All
sets and cardinalities here are external: these properties say nothing on their own about the
chain conditions a ground model sees.

All four properties transfer along a monotone map `f : P → Q` with dense range, and back along any
map reflecting compatibility (for σ-centeredness, also monotone with dense range). In particular
they are invariant under order isomorphisms and under dense embeddings in the forcing sense, such
as the passage to the separative quotient. The backward transfer of σ-centeredness rests on
`TauCeti.Forcing.exists_le_forall_le_of_forall_le_exists_le`: a condition separatively below
finitely many conditions has a strengthening genuinely below all of them.

## Main declarations

* `Set.IsLinked`, `Set.IsCentered`: linked and centered sets of conditions.
* `Order.PFilter.isCentered`: a filter of conditions is centered.
* `Set.IsLinked.image`, `Set.IsCentered.upperClosure`, `Set.IsCentered.preimage` and their
  analogues: linked and centered sets under monotone maps, upward closures and preimages along
  compatibility-reflecting maps; `OrderIso.isCentered_image` and its analogues.
* `TauCeti.Forcing.IsSigmaCentered`, `TauCeti.Forcing.IsSigmaLinked`, `TauCeti.Forcing.IsKnaster`,
  `TauCeti.Forcing.IsCCC`: the width properties of a preorder.
* `TauCeti.Forcing.IsSigmaCentered.isSigmaLinked`, `TauCeti.Forcing.IsSigmaLinked.isKnaster`,
  `TauCeti.Forcing.IsKnaster.isCCC`: the implication diagram.
* `TauCeti.Forcing.isSigmaCentered_of_countable`: a countable preorder is σ-centered.
* `TauCeti.Forcing.isSigmaCentered_of_iUnion_eq_univ`,
  `TauCeti.Forcing.isSigmaLinked_of_iUnion_eq_univ`: σ-centeredness and σ-linkedness from a cover
  indexed by any countable type.
* `TauCeti.Forcing.IsKnaster.exists_not_countable_subset`,
  `TauCeti.Forcing.IsCCC.countable_of_pairwise`: the Knaster property and the countable chain
  condition for indexed families of conditions.
* `TauCeti.Forcing.IsCCC.forall_isAntichain_small`, `TauCeti.Forcing.forall_isAntichain_small`:
  antichains are small in every universe under the countable chain condition, and in the universe
  `w` when `P` is `w`-small.
* `TauCeti.Forcing.isCCC_iff_of_isCoinitial_range` and its analogues: invariance under dense
  compatibility-reflecting monotone maps, and `OrderIso.isCCC_iff` and its analogues.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter II, §2 (Martin's axiom), and Chapter VII.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 16 (Martin's
  axiom).
-/

public section

open Set

universe u v w

variable {P : Type u} {Q : Type v}

namespace Set

section LE

variable [LE P]

/-- A set of forcing conditions is *linked* when any two of its members are compatible, that is,
have a common strengthening. -/
def IsLinked (A : Set P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∃ r, r ≤ p ∧ r ≤ q

/-- A set of forcing conditions is *centered* when every nonempty finite subfamily has a common
strengthening (in the ambient preorder). The empty set is centered, even in an empty preorder. -/
def IsCentered (A : Set P) : Prop :=
  ∀ s : Finset P, s.Nonempty → (s : Set P) ⊆ A → ∃ p, ∀ q ∈ s, p ≤ q

variable {A B : Set P}

/-- Linkedness, restated. The body of `Set.IsLinked` is not exposed outside this module. -/
theorem isLinked_iff : A.IsLinked ↔ ∀ p ∈ A, ∀ q ∈ A, ∃ r, r ≤ p ∧ r ≤ q :=
  Iff.rfl

/-- Centeredness, restated. The body of `Set.IsCentered` is not exposed outside this module. -/
theorem isCentered_iff :
    A.IsCentered ↔ ∀ s : Finset P, s.Nonempty → (s : Set P) ⊆ A → ∃ p, ∀ q ∈ s, p ≤ q :=
  Iff.rfl

/-- A subset of a linked set is linked. -/
theorem IsLinked.mono (h : B.IsLinked) (hAB : A ⊆ B) : A.IsLinked :=
  fun p hp q hq ↦ h p (hAB hp) q (hAB hq)

/-- A subset of a centered set is centered. -/
theorem IsCentered.mono (h : B.IsCentered) (hAB : A ⊆ B) : A.IsCentered :=
  fun s hs hsA ↦ h s hs (hsA.trans hAB)

/-- A centered set is linked. -/
theorem IsCentered.isLinked (h : A.IsCentered) : A.IsLinked := by
  classical
  intro p hp q hq
  obtain ⟨r, hr⟩ := h {p, q} (Finset.insert_nonempty _ _) (by simp [insert_subset_iff, hp, hq])
  exact ⟨r, hr p (by simp), hr q (by simp)⟩

/-- The empty set of conditions is centered. -/
@[simp]
theorem isCentered_empty : (∅ : Set P).IsCentered :=
  fun _ ⟨_, hp⟩ hsA ↦ (hsA hp).elim

/-- The empty set of conditions is linked. -/
@[simp]
theorem isLinked_empty : (∅ : Set P).IsLinked :=
  isCentered_empty.isLinked

end LE

/-- A set with at most one member is centered. -/
theorem Subsingleton.isCentered [Preorder P] {A : Set P} (h : A.Subsingleton) :
    A.IsCentered := by
  rintro s ⟨p, hp⟩ hsA
  exact ⟨p, fun q hq ↦ (h (hsA hq) (hsA hp)).ge⟩

section Preorder

variable [Preorder P] [Preorder Q] {A : Set P} {p : P}

/-- A set of conditions with a common strengthening is centered. -/
theorem isCentered_of_forall_le (h : ∀ q ∈ A, p ≤ q) : A.IsCentered :=
  fun _ _ hsA ↦ ⟨p, fun _ hq ↦ h _ (hsA hq)⟩

@[simp]
theorem isCentered_singleton (p : P) : ({p} : Set P).IsCentered :=
  subsingleton_singleton.isCentered

@[simp]
theorem isLinked_singleton (p : P) : ({p} : Set P).IsLinked :=
  (isCentered_singleton p).isLinked

/-- The image of a linked set under a monotone map is linked. -/
theorem IsLinked.image {f : P → Q} (hf : Monotone f) (h : A.IsLinked) : (f '' A).IsLinked := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨r, hrp, hrq⟩ := h p hp q hq
  exact ⟨f r, hf hrp, hf hrq⟩

/-- The image of a centered set under a monotone map is centered. -/
theorem IsCentered.image {f : P → Q} (hf : Monotone f) (h : A.IsCentered) :
    (f '' A).IsCentered := by
  classical
  intro s hs hsA
  obtain ⟨u, huA, rfl⟩ := Finset.subset_set_image_iff.1 hsA
  obtain ⟨r, hr⟩ := h u (Finset.image_nonempty.1 hs) huA
  exact ⟨f r, by simpa using fun q hq ↦ hf (hr q hq)⟩

/-- The upward closure of a linked set is linked. -/
theorem IsLinked.upperClosure (h : A.IsLinked) : (upperClosure A : Set P).IsLinked := by
  intro p hp q hq
  obtain ⟨p', hp', hpp'⟩ := mem_upperClosure.1 hp
  obtain ⟨q', hq', hqq'⟩ := mem_upperClosure.1 hq
  obtain ⟨r, hrp, hrq⟩ := h p' hp' q' hq'
  exact ⟨r, hrp.trans hpp', hrq.trans hqq'⟩

/-- The upward closure of a centered set is centered. -/
theorem IsCentered.upperClosure (h : A.IsCentered) : (upperClosure A : Set P).IsCentered := by
  classical
  intro s hs hsA
  have : Nonempty P := ⟨hs.choose⟩
  -- Choose a member of `A` below each member of `s`.
  choose! g hgA hgs using fun q (hq : q ∈ s) ↦ mem_upperClosure.1 (hsA hq)
  obtain ⟨r, hr⟩ := h (s.image g) (hs.image g)
    (by rw [Finset.coe_image]; exact image_subset_iff.2 fun q hq ↦ hgA q hq)
  exact ⟨r, fun q hq ↦ (hr _ (Finset.mem_image_of_mem g hq)).trans (hgs q hq)⟩

@[simp]
theorem isLinked_upperClosure : (upperClosure A : Set P).IsLinked ↔ A.IsLinked :=
  ⟨fun h ↦ h.mono subset_upperClosure, IsLinked.upperClosure⟩

@[simp]
theorem isCentered_upperClosure : (upperClosure A : Set P).IsCentered ↔ A.IsCentered :=
  ⟨fun h ↦ h.mono subset_upperClosure, IsCentered.upperClosure⟩

/-- The preimage of a linked set under a map reflecting compatibility is linked. -/
theorem IsLinked.preimage {f : P → Q}
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') {B : Set Q} (h : B.IsLinked) :
    (f ⁻¹' B).IsLinked :=
  fun p hp q hq ↦ hc p q (h _ hp _ hq)

end Preorder

end Set

/-- A downward directed set of conditions is centered. -/
theorem DirectedOn.isCentered [Preorder P] {A : Set P} (h : DirectedOn (· ≥ ·) A) :
    A.IsCentered := by
  classical
  rintro s ⟨p, hp⟩ hsA
  have : Nonempty A := ⟨⟨p, hsA hp⟩⟩
  obtain ⟨z, hz⟩ := (directedOn_iff_directed.1 h).finset_le (s.subtype (· ∈ A))
  exact ⟨z, fun q hq ↦ hz ⟨q, hsA hq⟩ (Finset.mem_subtype.2 hq)⟩

/-- A filter of conditions is centered. -/
theorem Order.PFilter.isCentered [Preorder P] (G : Order.PFilter P) : (G : Set P).IsCentered :=
  G.directed.isCentered

namespace TauCeti.Forcing

section LE

variable [LE P]

/-! ### The width properties -/

variable (P) in
/-- A preorder of conditions is *σ-centered* when it is the union of countably many centered sets.
-/
def IsSigmaCentered : Prop :=
  ∃ A : ℕ → Set P, (∀ n, (A n).IsCentered) ∧ ∀ p, ∃ n, p ∈ A n

variable (P) in
/-- A preorder of conditions is *σ-linked* when it is the union of countably many linked sets. -/
def IsSigmaLinked : Prop :=
  ∃ A : ℕ → Set P, (∀ n, (A n).IsLinked) ∧ ∀ p, ∃ n, p ∈ A n

variable (P) in
/-- A preorder of conditions has the (`ℵ₁`-)*Knaster property* when every uncountable set of
conditions has an uncountable linked subset. -/
def IsKnaster : Prop :=
  ∀ A : Set P, ¬A.Countable → ∃ B ⊆ A, ¬B.Countable ∧ B.IsLinked

variable (P) in
/-- A preorder of conditions has the *countable chain condition* (is *ccc*) when every antichain
of pairwise incompatible conditions is countable. Countability is external. -/
def IsCCC : Prop :=
  ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → A.Countable

/-- σ-centeredness, restated. The body of `TauCeti.Forcing.IsSigmaCentered` is not exposed outside
this module. -/
theorem isSigmaCentered_iff :
    IsSigmaCentered P ↔ ∃ A : ℕ → Set P, (∀ n, (A n).IsCentered) ∧ ∀ p, ∃ n, p ∈ A n :=
  Iff.rfl

/-- σ-linkedness, restated. The body of `TauCeti.Forcing.IsSigmaLinked` is not exposed outside
this module. -/
theorem isSigmaLinked_iff :
    IsSigmaLinked P ↔ ∃ A : ℕ → Set P, (∀ n, (A n).IsLinked) ∧ ∀ p, ∃ n, p ∈ A n :=
  Iff.rfl

/-- The Knaster property, restated. The body of `TauCeti.Forcing.IsKnaster` is not exposed outside
this module. -/
theorem isKnaster_iff :
    IsKnaster P ↔ ∀ A : Set P, ¬A.Countable → ∃ B ⊆ A, ¬B.Countable ∧ B.IsLinked :=
  Iff.rfl

/-- The countable chain condition, restated. The body of `TauCeti.Forcing.IsCCC` is not exposed
outside this module. -/
theorem isCCC_iff :
    IsCCC P ↔ ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → A.Countable :=
  Iff.rfl

/-! ### The implication diagram -/

/-- A σ-centered preorder is σ-linked. -/
@[grind →]
theorem IsSigmaCentered.isSigmaLinked (h : IsSigmaCentered P) : IsSigmaLinked P :=
  let ⟨A, hA, hcov⟩ := h
  ⟨A, fun n ↦ (hA n).isLinked, hcov⟩

/-- A σ-linked preorder has the Knaster property. -/
@[grind →]
theorem IsSigmaLinked.isKnaster (h : IsSigmaLinked P) : IsKnaster P := by
  obtain ⟨A, hA, hcov⟩ := h
  choose n hn using hcov
  intro B hB
  -- Uncountably many members of `B` lie in the same linked set `A k`.
  obtain ⟨k, hk⟩ := exists_not_countable_inter_preimage_singleton hB n
  exact ⟨_, inter_subset_left, hk, (hA k).mono fun p hp ↦ mem_singleton_iff.1 hp.2 ▸ hn p⟩

/-- A preorder with the Knaster property has the countable chain condition. -/
@[grind →]
theorem IsKnaster.isCCC (h : IsKnaster P) : IsCCC P := by
  intro A hA
  by_contra hc
  obtain ⟨B, hBA, hB, hBl⟩ := h A hc
  -- An uncountable linked subset of an antichain would contain two distinct compatible members.
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.1 fun hs ↦ hB hs.countable
  exact hA (hBA hp) (hBA hq) hpq (hBl p hp q hq)

end LE

variable [Preorder P] [Preorder Q]

/-- A condition `p` which is separatively below each member of a finite set `s` of conditions
(every strengthening of `p` is compatible with each member of `s`) has a strengthening below every
member of `s`. -/
theorem exists_le_forall_le_of_forall_le_exists_le (s : Finset P) {p : P}
    (h : ∀ a ∈ s, ∀ r ≤ p, ∃ t, t ≤ r ∧ t ≤ a) : ∃ u ≤ p, ∀ a ∈ s, u ≤ a := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, htp, hta⟩ := h a (by simp) p le_rfl
    obtain ⟨u, hut, hu⟩ := ih fun b hb r hr ↦ h b (by simp [hb]) r (hr.trans htp)
    exact ⟨u, hut.trans htp, by simpa [hut.trans hta] using hu⟩

/-- A preorder of conditions covered by countably many linked sets is σ-linked. -/
theorem isSigmaLinked_of_iUnion_eq_univ {ι : Sort*} [Countable ι] (A : ι → Set P)
    (hA : ∀ i, (A i).IsLinked) (hU : ⋃ i, A i = univ) : IsSigmaLinked P := by
  obtain ⟨B, hB, hBU⟩ := (exists_seq_cover_iff_countable ⟨∅, isLinked_empty⟩).2
    ⟨range A, countable_range A, forall_mem_range.2 hA, by rwa [sUnion_range]⟩
  exact ⟨B, hB, fun p ↦ mem_iUnion.1 (hBU ▸ mem_univ p)⟩

/-- A preorder of conditions covered by countably many centered sets is σ-centered. -/
theorem isSigmaCentered_of_iUnion_eq_univ {ι : Sort*} [Countable ι] (A : ι → Set P)
    (hA : ∀ i, (A i).IsCentered) (hU : ⋃ i, A i = univ) : IsSigmaCentered P := by
  obtain ⟨B, hB, hBU⟩ := (exists_seq_cover_iff_countable ⟨∅, isCentered_empty⟩).2
    ⟨range A, countable_range A, forall_mem_range.2 hA, by rwa [sUnion_range]⟩
  exact ⟨B, hB, fun p ↦ mem_iUnion.1 (hBU ▸ mem_univ p)⟩

/-- If `f : P → Q` is monotone and `g : Q → P` satisfies `f (g q) ≤ q` for every `q : Q`, then
`g` reflects compatibility: whenever `g q` and `g q'` are compatible in `P`, so are `q` and `q'`.
For a monotone `f` with dense range, choosing for every `q : Q` some `g q` with `f (g q) ≤ q` gives
such a map. -/
theorem reflect_compatible_of_map_le {f : P → Q} (hf : Monotone f) {g : Q → P}
    (hg : ∀ q, f (g q) ≤ q) (q q' : Q) (h : ∃ r, r ≤ g q ∧ r ≤ g q') : ∃ r, r ≤ q ∧ r ≤ q' :=
  let ⟨r, hr, hr'⟩ := h
  ⟨f r, (hf hr).trans (hg q), (hf hr').trans (hg q')⟩

/-- A countable preorder of conditions is σ-centered: it is the union of countably many
singletons. -/
theorem isSigmaCentered_of_countable [Countable P] : IsSigmaCentered P := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat P
  exact ⟨fun n ↦ f ⁻¹' {n}, fun n ↦ (subsingleton_singleton.preimage hf).isCentered,
    fun p ↦ ⟨f p, rfl⟩⟩

/-! ### Indexed families -/

/-- **The Knaster property for indexed families.** Under the Knaster property, every uncountable
family of conditions, possibly with repetitions, has an uncountable subfamily of pairwise
compatible conditions. -/
theorem IsKnaster.exists_not_countable_subset (h : IsKnaster P) {ι : Type*} {s : Set ι}
    (hs : ¬s.Countable) (g : ι → P) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∀ i ∈ t, ∀ j ∈ t, ∃ r, r ≤ g i ∧ r ≤ g j := by
  by_cases hg : (g '' s).Countable
  · -- Only countably many conditions occur, so one of them occurs uncountably often.
    obtain ⟨p, hp⟩ := exists_not_countable_inter_preimage_singleton_of_countable_image hs hg
    refine ⟨s ∩ g ⁻¹' {p}, inter_subset_left, hp, fun i hi j hj ↦ ⟨p, ?_, ?_⟩⟩
    · exact (mem_singleton_iff.1 hi.2).ge
    · exact (mem_singleton_iff.1 hj.2).ge
  · -- Otherwise the set of conditions occurring has an uncountable linked subset, and the indices
    -- of its members form an uncountable subfamily.
    obtain ⟨B, hBs, hB, hBl⟩ := h _ hg
    refine ⟨s ∩ g ⁻¹' B, inter_subset_left, fun hc ↦ hB ?_, fun i hi j hj ↦ hBl _ hi.2 _ hj.2⟩
    rw [← inter_eq_right.2 hBs, ← image_inter_preimage]
    exact hc.image g

/-- **The countable chain condition for indexed families.** Under the countable chain condition,
a family of conditions which are pairwise incompatible at distinct indices has countably many
indices. -/
theorem IsCCC.countable_of_pairwise (h : IsCCC P) {ι : Type*} {s : Set ι} (g : ι → P)
    (hs : s.Pairwise fun i j ↦ ¬∃ r, r ≤ g i ∧ r ≤ g j) : s.Countable := by
  have hinj : InjOn g s := fun i hi j hj hij ↦ by
    by_contra hne
    exact hs hi hj hne (⟨g i, le_rfl, hij.le⟩ : ∃ r, r ≤ g i ∧ r ≤ g j)
  refine countable_of_injective_of_countable_image hinj (h _ ?_)
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
  exact hs hi hj fun hij ↦ hne (congrArg g hij)

/-- Under the countable chain condition, every antichain of conditions is small in every universe.
-/
theorem IsCCC.forall_isAntichain_small (h : IsCCC P) :
    ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → Small.{w} A :=
  fun A hA ↦ have := (h A hA).to_subtype; Countable.toSmall A

open Cardinal in
/-- Under the countable chain condition, every antichain of conditions has cardinality at most
`ℵ₀`, lifted to any universe. -/
theorem IsCCC.lift_mk_le_aleph0 (h : IsCCC P) {A : Set P}
    (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) : lift.{w} #A ≤ ℵ₀ :=
  lift_le_aleph0.2 (le_aleph0_iff_set_countable.2 (h A hA))

/-- When the type of conditions is `w`-small, so is every antichain of conditions. -/
theorem forall_isAntichain_small [Small.{w} P] :
    ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → Small.{w} A :=
  fun _ _ ↦ inferInstance

/-! ### Transfer along dense maps

A monotone map `f : P → Q` with dense (coinitial) range carries each width property from `P` to
`Q`. A map reflecting compatibility carries the countable chain condition, the Knaster property
and σ-linkedness back from `Q` to `P`, and σ-centeredness too when it is also monotone with dense
range. -/

section Transfer

variable {f : P → Q}

omit [Preorder P] in
/-- If the sets `A n` cover `P` and `f` has dense range, then the upward closures of the images
`f '' A n` cover `Q`. -/
private theorem exists_mem_le_of_isCoinitial_range {A : ℕ → Set P}
    (hd : IsCoinitial (range f)) (hcov : ∀ p, ∃ n, p ∈ A n) (q : Q) : ∃ n, ∃ p ∈ A n, f p ≤ q :=
  let ⟨p, hp⟩ := exists_range_iff.1 (hd q)
  let ⟨n, hn⟩ := hcov p
  ⟨n, p, hn, hp⟩

/-- The countable chain condition passes along a monotone map with dense range. -/
theorem IsCCC.of_isCoinitial_range (h : IsCCC P) (hf : Monotone f)
    (hd : IsCoinitial (range f)) : IsCCC Q := by
  intro A hA
  choose g hg using fun q ↦ exists_range_iff.1 (hd q)
  exact h.countable_of_pairwise g fun a ha b hb hab ⟨r, hra, hrb⟩ ↦
    hA ha hb hab ⟨f r, (hf hra).trans (hg a), (hf hrb).trans (hg b)⟩

/-- The countable chain condition passes back along a map reflecting compatibility. -/
theorem IsCCC.of_reflect_compatible (h : IsCCC Q)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q) : IsCCC P :=
  fun _ hA ↦ h.countable_of_pairwise f fun a ha b hb hab hr ↦ hA ha hb hab (hc a b hr)

/-- The Knaster property passes along a monotone map with dense range. -/
theorem IsKnaster.of_isCoinitial_range (h : IsKnaster P) (hf : Monotone f)
    (hd : IsCoinitial (range f)) : IsKnaster Q := by
  intro A hA
  choose g hg using fun q ↦ exists_range_iff.1 (hd q)
  obtain ⟨B, hBA, hB, hBl⟩ := h.exists_not_countable_subset hA g
  refine ⟨B, hBA, hB, fun a ha b hb ↦ ?_⟩
  obtain ⟨r, hra, hrb⟩ := hBl a ha b hb
  exact ⟨f r, (hf hra).trans (hg a), (hf hrb).trans (hg b)⟩

/-- The Knaster property passes back along a map reflecting compatibility. -/
theorem IsKnaster.of_reflect_compatible (h : IsKnaster Q)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q) : IsKnaster P := by
  intro A hA
  obtain ⟨B, hBA, hB, hBl⟩ := h.exists_not_countable_subset hA f
  exact ⟨B, hBA, hB, fun a ha b hb ↦ hc a b (hBl a ha b hb)⟩

/-- σ-linkedness passes along a monotone map with dense range: the conditions above the image
of a linked set form a linked set. -/
theorem IsSigmaLinked.of_isCoinitial_range (h : IsSigmaLinked P) (hf : Monotone f)
    (hd : IsCoinitial (range f)) : IsSigmaLinked Q := by
  obtain ⟨A, hA, hcov⟩ := h
  refine ⟨fun n ↦ {q | ∃ p ∈ A n, f p ≤ q}, fun n ↦ ?_,
    exists_mem_le_of_isCoinitial_range hd hcov⟩
  rintro _ ⟨p, hp, hpq⟩ _ ⟨p', hp', hpq'⟩
  obtain ⟨r, hrp, hrp'⟩ := hA n p hp p' hp'
  exact ⟨f r, (hf hrp).trans hpq, (hf hrp').trans hpq'⟩

/-- σ-linkedness passes back along a map reflecting compatibility: the preimage of a linked set
is linked. -/
theorem IsSigmaLinked.of_reflect_compatible (h : IsSigmaLinked Q)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q) : IsSigmaLinked P :=
  let ⟨A, hA, hcov⟩ := h
  ⟨fun n ↦ f ⁻¹' A n, fun n p hp q hq ↦ hc p q (hA n _ hp _ hq), fun p ↦ hcov (f p)⟩

/-- σ-centeredness passes along a monotone map with dense range: the conditions above the image
of a centered set form a centered set. -/
theorem IsSigmaCentered.of_isCoinitial_range (h : IsSigmaCentered P) (hf : Monotone f)
    (hd : IsCoinitial (range f)) : IsSigmaCentered Q := by
  classical
  obtain ⟨A, hA, hcov⟩ := h
  refine ⟨fun n ↦ {q | ∃ p ∈ A n, f p ≤ q}, fun n s hs hsA ↦ ?_,
    exists_mem_le_of_isCoinitial_range hd hcov⟩
  -- Strengthen each member of `s` to the image of a member of `A n`, and use that `A n` is
  -- centered.
  have : Nonempty P := let ⟨_, hq⟩ := hs; let ⟨p, _⟩ := hsA hq; ⟨p⟩
  choose! g hgA hg using fun q (hq : q ∈ s) ↦ hsA hq
  obtain ⟨r, hr⟩ := hA n (s.image g) (hs.image g) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 fun q hq ↦ hgA q hq)
  exact ⟨f r, fun q hq ↦ (hf (hr _ (Finset.mem_image_of_mem g hq))).trans (hg q hq)⟩

/-- σ-centeredness passes back along a monotone map with dense range which reflects
compatibility: the preimage of a centered set is centered. -/
theorem IsSigmaCentered.of_reflect_compatible (h : IsSigmaCentered Q) (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsSigmaCentered P := by
  classical
  obtain ⟨A, hA, hcov⟩ := h
  refine ⟨fun n ↦ f ⁻¹' A n, fun n s hs hsA ↦ ?_, fun p ↦ hcov (f p)⟩
  -- The images of the members of `s` have a common strengthening `q`, and below `q` there is the
  -- image of a condition `p` separatively below every member of `s`.
  obtain ⟨q, hq⟩ := hA n (s.image f) (hs.image f) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 hsA)
  obtain ⟨p, hp⟩ := exists_range_iff.1 (hd q)
  obtain ⟨u, -, hu⟩ := exists_le_forall_le_of_forall_le_exists_le s (p := p) fun a ha r hr ↦
    hc r a ⟨f r, le_rfl, ((hf hr).trans hp).trans (hq _ (Finset.mem_image_of_mem f ha))⟩
  exact ⟨u, hu⟩

/-- The countable chain condition is invariant under a monotone map with dense range which
reflects compatibility. -/
theorem isCCC_iff_of_isCoinitial_range (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsCCC P ↔ IsCCC Q :=
  ⟨fun h ↦ h.of_isCoinitial_range hf hd, fun h ↦ h.of_reflect_compatible hc⟩

/-- The Knaster property is invariant under a monotone map with dense range which reflects
compatibility. -/
theorem isKnaster_iff_of_isCoinitial_range (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsKnaster P ↔ IsKnaster Q :=
  ⟨fun h ↦ h.of_isCoinitial_range hf hd, fun h ↦ h.of_reflect_compatible hc⟩

/-- σ-linkedness is invariant under a monotone map with dense range which reflects compatibility.
-/
theorem isSigmaLinked_iff_of_isCoinitial_range (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsSigmaLinked P ↔ IsSigmaLinked Q :=
  ⟨fun h ↦ h.of_isCoinitial_range hf hd, fun h ↦ h.of_reflect_compatible hc⟩

/-- σ-centeredness is invariant under a monotone map with dense range which reflects
compatibility. -/
theorem isSigmaCentered_iff_of_isCoinitial_range (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsSigmaCentered P ↔ IsSigmaCentered Q :=
  ⟨fun h ↦ h.of_isCoinitial_range hf hd, fun h ↦ h.of_reflect_compatible hf hc hd⟩

end Transfer

end TauCeti.Forcing

namespace Set

variable [Preorder P] [Preorder Q]

/-- The preimage of a centered set under a monotone map which reflects compatibility and has
dense range is centered. -/
theorem IsCentered.preimage {f : P → Q} (hf : Monotone f)
    (hc : ∀ p p', (∃ r, r ≤ f p ∧ r ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p') (hd : IsCoinitial (range f))
    {B : Set Q} (h : B.IsCentered) : (f ⁻¹' B).IsCentered := by
  classical
  intro s hs hsB
  -- The images of the members of `s` have a common strengthening `q`, which lies above some
  -- `f p`; every strengthening of `p` is then compatible with each member of `s`.
  obtain ⟨q, hq⟩ := h (s.image f) (hs.image f) (by
    rw [Finset.coe_image]; exact image_subset_iff.2 hsB)
  obtain ⟨p, hp⟩ := exists_range_iff.1 (hd q)
  obtain ⟨u, -, hu⟩ := TauCeti.Forcing.exists_le_forall_le_of_forall_le_exists_le s (p := p)
    fun a ha r hr ↦ hc r a
      ⟨f r, le_rfl, ((hf hr).trans hp).trans (hq _ (Finset.mem_image_of_mem f ha))⟩
  exact ⟨u, hu⟩

end Set

/-! ### Invariance under order isomorphisms -/

namespace OrderIso

open TauCeti.Forcing

variable [Preorder P] [Preorder Q]

private theorem reflect_compatible (e : P ≃o Q) (p q : P) (h : ∃ r, r ≤ e p ∧ r ≤ e q) :
    ∃ r, r ≤ p ∧ r ≤ q :=
  let ⟨r, hrp, hrq⟩ := h
  ⟨e.symm r, e.symm_apply_le.2 hrp, e.symm_apply_le.2 hrq⟩

@[simp]
theorem isLinked_image (e : P ≃o Q) {A : Set P} : (e '' A).IsLinked ↔ A.IsLinked :=
  ⟨fun h ↦ e.preimage_image A ▸ h.preimage e.reflect_compatible, (·.image e.monotone)⟩

@[simp]
theorem isLinked_preimage (e : P ≃o Q) {B : Set Q} : (e ⁻¹' B).IsLinked ↔ B.IsLinked :=
  ⟨fun h ↦ e.image_preimage B ▸ h.image e.monotone, (·.preimage e.reflect_compatible)⟩

@[simp]
theorem isCentered_image (e : P ≃o Q) {A : Set P} : (e '' A).IsCentered ↔ A.IsCentered :=
  ⟨fun h ↦ e.preimage_image A ▸ h.preimage e.monotone e.reflect_compatible (e.range_eq ▸ .univ),
    (·.image e.monotone)⟩

@[simp]
theorem isCentered_preimage (e : P ≃o Q) {B : Set Q} : (e ⁻¹' B).IsCentered ↔ B.IsCentered :=
  ⟨fun h ↦ e.image_preimage B ▸ h.image e.monotone,
    (·.preimage e.monotone e.reflect_compatible (e.range_eq ▸ .univ))⟩

/-- The countable chain condition is invariant under order isomorphisms. -/
theorem isCCC_iff (e : P ≃o Q) : IsCCC P ↔ IsCCC Q :=
  isCCC_iff_of_isCoinitial_range e.monotone e.reflect_compatible (e.range_eq ▸ .univ)

/-- The Knaster property is invariant under order isomorphisms. -/
theorem isKnaster_iff (e : P ≃o Q) : IsKnaster P ↔ IsKnaster Q :=
  isKnaster_iff_of_isCoinitial_range e.monotone e.reflect_compatible (e.range_eq ▸ .univ)

/-- σ-linkedness is invariant under order isomorphisms. -/
theorem isSigmaLinked_iff (e : P ≃o Q) : IsSigmaLinked P ↔ IsSigmaLinked Q :=
  isSigmaLinked_iff_of_isCoinitial_range e.monotone e.reflect_compatible (e.range_eq ▸ .univ)

/-- σ-centeredness is invariant under order isomorphisms. -/
theorem isSigmaCentered_iff (e : P ≃o Q) : IsSigmaCentered P ↔ IsSigmaCentered Q :=
  isSigmaCentered_iff_of_isCoinitial_range e.monotone e.reflect_compatible (e.range_eq ▸ .univ)

end OrderIso
