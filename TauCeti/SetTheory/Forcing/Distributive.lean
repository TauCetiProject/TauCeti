/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups
public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.Order.Cofinal
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Closure and distributivity of forcing preorders

For a preorder `P` of forcing conditions (smaller conditions are stronger) and a cardinal `κ`:

* `P` is `<κ`-closed when every nonempty descending sequence of conditions, indexed by a
  well-order of size less than `κ`, has a lower bound;
* `P` is `<κ`-distributive when the intersection of fewer than `κ` dense lower sets is dense.

Distributivity is the property consumed by the extension: a `<κ`-distributive forcing adds no new
sequences of ground objects of length less than `κ`. Closure is the usual way to establish it. The
main theorem, `TauCeti.Forcing.IsLtClosed.isLtDistributive`, proves that closure implies
distributivity by a transfinite construction. It needs choice, but no regularity of `κ`, and holds
for an arbitrary cardinal. The countable case is spelled out with `ℕ`-indexed sequences and
families (`TauCeti.Forcing.IsCountablyClosed`, `TauCeti.Forcing.IsCountablyDistributive`), which
are the `κ = ℵ₁` instances.

Distributivity passes along a monotone map `f : P → Q` with dense range satisfying the local range
condition (every condition below `f p` lies above the image of a strengthening of `p`), and back
along one reflecting the order. So it is invariant under order isomorphisms and under passing to a
dense subset, and a preorder with a dense `<κ`-closed subset is `<κ`-distributive. Closure itself is
a property of the presentation and is not invariant under dense maps.

For a complete Boolean algebra `B` the corresponding notion is the `<κ`-distributive law
`⨅ i, sSup (S i) = ⨆ f, ⨅ i, f i` for fewer than `κ` sets `S i`, the supremum ranging over choice
functions. For any completion map `P → B`, distributivity of `P` gives the law in `B`, and for a
separative `P` the converse holds as well. Separativity cannot be dropped: on `ℕ`, with larger
numbers stronger, the tails are dense lower sets with empty intersection, while any two conditions
are compatible, so the completion is the two-element algebra, which satisfies every distributive
law (`TauCeti.Forcing.isLtDistributiveLaw_of_completelyDistribLattice`).

## Main declarations

* `TauCeti.Forcing.IsLtClosed`, `TauCeti.Forcing.IsLtDistributive`: `<κ`-closure and
  `<κ`-distributivity.
* `TauCeti.Forcing.IsLtClosed.isLtDistributive`: closure implies distributivity.
* `TauCeti.Forcing.isLtClosed_aleph_one_iff`, `TauCeti.Forcing.isLtDistributive_aleph_one_iff`:
  the `<ℵ₁` notions are countable closure and countable distributivity.
* `TauCeti.Forcing.IsLtDistributive.of_isCoinitial_range`,
  `TauCeti.Forcing.IsLtDistributive.of_reflect_le`,
  `TauCeti.Forcing.isLtDistributive_iff_of_isCoinitial_range`: transfer of distributivity along
  dense maps, with the countable analogues and `OrderIso.isLtDistributive_iff`.
* `TauCeti.Forcing.isLtDistributive_of_isCoinitial_of_isLtClosed`: a dense closed subset gives
  distributivity.
* `TauCeti.Forcing.IsLtDistributiveLaw`: the `<κ`-distributive law of a complete lattice.
* `TauCeti.Forcing.CompletionMap.isLtDistributiveLaw`: a distributive preorder has a completion
  satisfying the distributive law.
* `TauCeti.Forcing.CompletionMap.isLtDistributiveLaw_iff_isLtDistributive`: for a separative
  preorder, distributivity is the distributive law of its completion.
* `TauCeti.Forcing.not_isCountablyDistributive_orderDual_nat`: the tails example.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15
  (distributivity and the distributive laws).
* Asaf Karagila, *Forcing and Symmetric Extensions*, §4.1, Definition 4.1 and Theorem 4.2
  (closure implies distributivity).
-/

public section

open Cardinal

universe u v w

namespace TauCeti.Forcing

variable {P : Type u} [Preorder P]

/-! ### Closure and distributivity -/

/-- A preorder `P` of conditions is `<κ`-closed when every nonempty descending sequence of
conditions indexed by a well-order of cardinality less than `κ` has a lower bound. -/
def IsLtClosed (κ : Cardinal.{w}) (P : Type u) [Preorder P] : Prop :=
  ∀ (ι : Type w) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι], #ι < κ →
    ∀ f : ι → P, Antitone f → ∃ q, ∀ i, q ≤ f i

/-- A preorder `P` of conditions is `<κ`-distributive when the intersection of fewer than `κ`
dense lower sets of conditions is dense. -/
def IsLtDistributive (κ : Cardinal.{w}) (P : Type u) [Preorder P] : Prop :=
  ∀ (ι : Type w), #ι < κ → ∀ D : ι → Set P, (∀ i, IsCoinitial (D i)) →
    (∀ i, IsLowerSet (D i)) → IsCoinitial (⋂ i, D i)

/-- A preorder `P` of conditions is countably closed when every descending sequence of conditions
indexed by `ℕ` has a lower bound. -/
def IsCountablyClosed (P : Type u) [Preorder P] : Prop :=
  ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n

/-- A preorder `P` of conditions is countably distributive when the intersection of a sequence of
dense lower sets of conditions is dense. -/
def IsCountablyDistributive (P : Type u) [Preorder P] : Prop :=
  ∀ D : ℕ → Set P, (∀ n, IsCoinitial (D n)) → (∀ n, IsLowerSet (D n)) → IsCoinitial (⋂ n, D n)

variable {κ κ' : Cardinal.{w}}

/-- `<κ`-closure, restated. The body of `TauCeti.Forcing.IsLtClosed` is not exposed outside this
module, so this is the interface through which closure is both proved and used. -/
theorem isLtClosed_iff : IsLtClosed κ P ↔ ∀ (ι : Type w) [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι], #ι < κ → ∀ f : ι → P, Antitone f → ∃ q, ∀ i, q ≤ f i :=
  (Iff.rfl)

/-- `<κ`-distributivity, restated. The body of `TauCeti.Forcing.IsLtDistributive` is not exposed
outside this module, so this is the interface through which distributivity is both proved and
used. -/
theorem isLtDistributive_iff : IsLtDistributive κ P ↔ ∀ (ι : Type w), #ι < κ →
    ∀ D : ι → Set P, (∀ i, IsCoinitial (D i)) → (∀ i, IsLowerSet (D i)) →
      IsCoinitial (⋂ i, D i) :=
  (Iff.rfl)

/-- Countable closure, restated. The body of `TauCeti.Forcing.IsCountablyClosed` is not exposed
outside this module. -/
theorem isCountablyClosed_iff :
    IsCountablyClosed P ↔ ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n :=
  (Iff.rfl)

/-- Countable distributivity, restated. The body of `TauCeti.Forcing.IsCountablyDistributive` is
not exposed outside this module. -/
theorem isCountablyDistributive_iff : IsCountablyDistributive P ↔ ∀ D : ℕ → Set P,
    (∀ n, IsCoinitial (D n)) → (∀ n, IsLowerSet (D n)) → IsCoinitial (⋂ n, D n) :=
  (Iff.rfl)

/-- A descending sequence indexed by a nonempty well-order of size less than `κ` in a `<κ`-closed
preorder has a lower bound. -/
theorem IsLtClosed.exists_le (h : IsLtClosed κ P) {ι : Type w} [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι] (hι : #ι < κ) {f : ι → P} (hf : Antitone f) : ∃ q, ∀ i, q ≤ f i :=
  h ι hι f hf

/-- In a `<κ`-distributive preorder, the intersection of fewer than `κ` dense lower sets is
dense. -/
theorem IsLtDistributive.isCoinitial_iInter (h : IsLtDistributive κ P) {ι : Type w}
    (hι : #ι < κ) {D : ι → Set P} (hD : ∀ i, IsCoinitial (D i)) (hD' : ∀ i, IsLowerSet (D i)) :
    IsCoinitial (⋂ i, D i) :=
  h ι hι D hD hD'

/-- Closure for a larger cardinal implies closure for a smaller one. -/
theorem IsLtClosed.mono (h : IsLtClosed κ P) (hκ : κ' ≤ κ) : IsLtClosed κ' P :=
  fun _ _ _ _ hι ↦ h _ (hι.trans_le hκ)

/-- Distributivity for a larger cardinal implies distributivity for a smaller one. -/
theorem IsLtDistributive.mono (h : IsLtDistributive κ P) (hκ : κ' ≤ κ) : IsLtDistributive κ' P :=
  fun _ hι ↦ h _ (hι.trans_le hκ)

/-- In a `<κ`-closed preorder, every condition has a strengthening lying in each of fewer than `κ`
dense lower sets indexed by a well-order. -/
private theorem IsLtClosed.exists_le_forall_mem (h : IsLtClosed κ P) {ι : Type w} [LinearOrder ι]
    [WellFoundedLT ι] (hι : #ι < κ) {D : ι → Set P} (hD : ∀ i, IsCoinitial (D i))
    (hD' : ∀ i, IsLowerSet (D i)) (p : P) : ∃ q ≤ p, ∀ i, q ∈ D i := by
  classical
  -- A descending sequence is built by well-founded recursion. The step: strengthen a common
  -- lower bound of `p` and the earlier conditions into `D i`.
  let F : ∀ i, (∀ j, j < i → P) → P := fun i s ↦
    if hs : ∃ r ≤ p, ∀ j (hj : j < i), r ≤ s j hj then (hD i hs.choose).choose else p
  let q : ι → P := WellFoundedLT.fix F
  have hq (i : ι) : q i = F i fun j _ ↦ q j := WellFoundedLT.fix_eq F i
  -- By induction, the conditions lie in their sets, below `p`, and form a descending sequence.
  have key (i : ι) : q i ∈ D i ∧ q i ≤ p ∧ ∀ j < i, q i ≤ q j := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
    have hs : ∃ r ≤ p, ∀ j < i, r ≤ q j := by
      rcases isEmpty_or_nonempty (Set.Iio i) with hi | ⟨⟨j₀, hj₀⟩⟩
      · exact ⟨p, le_rfl, fun j hj ↦ (hi.false ⟨j, hj⟩).elim⟩
      · have : Nonempty (Set.Iio i) := ⟨⟨j₀, hj₀⟩⟩
        obtain ⟨r, hr⟩ := h.exists_le ((mk_set_le _).trans_lt hι)
          (f := fun j : Set.Iio i ↦ q j)
          (antitone_iff_forall_lt.2 fun j k hjk ↦ (ih k k.property).2.2 j hjk)
        exact ⟨r, (hr ⟨j₀, hj₀⟩).trans (ih j₀ hj₀).2.1, fun j hj ↦ hr ⟨j, hj⟩⟩
    have hqi : q i = (hD i hs.choose).choose := 
      (hq i).trans (by simp [F, hs])
    have hmem := (hD i hs.choose).choose_spec
    rw [← hqi] at hmem
    exact ⟨hmem.1, hmem.2.trans hs.choose_spec.1,
      fun j hj ↦ hmem.2.trans (hs.choose_spec.2 j hj)⟩
  rcases isEmpty_or_nonempty ι with hι' | hι'
  · exact ⟨p, le_rfl, fun i ↦ hι'.elim i⟩
  · have ⟨i₀⟩ := hι'
    obtain ⟨r, hr⟩ := h.exists_le hι (f := q)
      (antitone_iff_forall_lt.2 fun j k hjk ↦ (key k).2.2 j hjk)
    exact ⟨r, (hr i₀).trans (key i₀).2.1, fun i ↦ hD' i (hr i) (key i).1⟩

/-- **Closure implies distributivity.** In a `<κ`-closed preorder of conditions, the intersection
of fewer than `κ` dense lower sets is dense. No regularity of `κ` is needed. -/
theorem IsLtClosed.isLtDistributive (h : IsLtClosed κ P) : IsLtDistributive κ P := by
  intro ι hι D hD hD' p
  -- Reindex the family by the initial well-order of cardinality `#ι`.
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_ord_toType #ι).symm
  obtain ⟨q, hqp, hq⟩ := h.exists_le_forall_mem (ι := (#ι).ord.ToType)
    ((mk_ord_toType #ι).trans_lt hι) (D := fun j ↦ D (e.symm j)) (fun j ↦ hD _) (fun j ↦ hD' _) p
  exact ⟨q, by rwa [← e.symm.surjective.iInter_comp D, Set.mem_iInter], hqp⟩

/-! ### The countable case -/

/-- `<ℵ₁`-closure is countable closure: a descending sequence indexed by a countable well-order
has a lower bound as soon as every descending `ℕ`-sequence does. -/
theorem isLtClosed_aleph_one_iff : IsLtClosed (ℵ₁ : Cardinal.{w}) P ↔ IsCountablyClosed P := by
  refine ⟨fun h f hf ↦ ?_, fun h ι _ _ _ hι f hf ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h.exists_le (ι := ULift.{w} ℕ) (by simp) (f := fun n ↦ f n.down)
      fun _ _ hmn ↦ hf hmn
    exact ⟨q, fun n ↦ hq ⟨n⟩⟩
  · -- A countable linear order has a cofinal increasing `ℕ`-sequence: the partial maxima of an
    -- enumeration.
    have : Countable ι := mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 hι)
    obtain ⟨g, hg⟩ := exists_surjective_nat ι
    obtain ⟨q, hq⟩ := h (fun n ↦ f (partialSups g n)) fun _ _ hmn ↦ hf ((partialSups g).mono hmn)
    refine ⟨q, fun i ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hg i
    exact (hq n).trans (hf (le_partialSups g n))

/-- `<ℵ₁`-distributivity is countable distributivity. -/
theorem isLtDistributive_aleph_one_iff :
    IsLtDistributive (ℵ₁ : Cardinal.{w}) P ↔ IsCountablyDistributive P := by
  refine ⟨fun h D hD hD' ↦ ?_, fun h ι hι D hD hD' ↦ ?_⟩
  · have := h.isCoinitial_iInter (ι := ULift.{w} ℕ) (by simp) (D := fun n ↦ D n.down)
      (fun n ↦ hD _) fun n ↦ hD' _
    rwa [show ⋂ n : ULift.{w} ℕ, D n.down = ⋂ n, D n from Equiv.ulift.surjective.iInter_comp D]
      at this
  · have : Countable ι := mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 hι)
    rcases isEmpty_or_nonempty ι with hι' | hι'
    · rw [Set.iInter_of_empty]
      exact fun p ↦ ⟨p, Set.mem_univ p, le_rfl⟩
    · obtain ⟨g, hg⟩ := exists_surjective_nat ι
      rw [← hg.iInter_comp D]
      exact h _ (fun n ↦ hD _) fun n ↦ hD' _

/-- Countable closure implies countable distributivity. -/
theorem IsCountablyClosed.isCountablyDistributive (h : IsCountablyClosed P) :
    IsCountablyDistributive P :=
  isLtDistributive_aleph_one_iff.1
    ((isLtClosed_aleph_one_iff.2 h : IsLtClosed (ℵ₁ : Cardinal.{0}) P).isLtDistributive)

/-- The tails example: on `ℕ`, with larger numbers stronger, the tails `{m | n ≤ m}` are dense
lower sets with empty intersection, so this preorder is not countably distributive. Any two of its
conditions are compatible, so its regular completion is the two-element algebra. -/
theorem not_isCountablyDistributive_orderDual_nat : ¬IsCountablyDistributive ℕᵒᵈ := by
  intro h
  obtain ⟨q, hq, -⟩ := h (fun n ↦ {m | n ≤ OrderDual.ofDual m})
    (fun n m ↦ ⟨OrderDual.toDual (max n (OrderDual.ofDual m)), le_max_left n _,
      OrderDual.toDual_le.2 (le_max_right _ _)⟩)
    (fun n _ _ hab hb ↦ hb.trans (OrderDual.ofDual_le_ofDual.2 hab)) (OrderDual.toDual 0)
  exact (Set.mem_iInter.1 hq (OrderDual.ofDual q + 1)).not_gt (Nat.lt_succ_self _)

/-! ### Transfer along dense maps

Let `f : P → Q` be a monotone map with dense (coinitial) range. Distributivity passes from `P` to
`Q` as soon as `f` satisfies the local range condition: everything below an image `f p` lies above
the image of a strengthening of `p`. It passes back from `Q` to `P` when `f` reflects the order,
which also implies the local range condition. The backward transfer fails for maps that only
reflect compatibility: the tails preorder `ℕᵒᵈ` maps densely and compatibility-reflectingly onto
the one-condition order, which is distributive, while `ℕᵒᵈ` is not
(`TauCeti.Forcing.not_isCountablyDistributive_orderDual_nat`). Closure, by contrast, is a property
of the presentation and is not invariant under dense maps; a dense `<κ`-closed subset is enough to
make a preorder `<κ`-distributive. -/

section Transfer

variable {Q : Type v} [Preorder Q] {f : P → Q}

/-- Distributivity passes along a monotone map `f` with dense range which satisfies the local range
condition: every condition below `f p` lies above `f r` for some strengthening `r` of `p`. -/
theorem IsLtDistributive.of_isCoinitial_range (h : IsLtDistributive κ P) (hf : Monotone f)
    (hloc : ∀ p, ∀ q ≤ f p, ∃ r ≤ p, f r ≤ q) (hd : IsCoinitial (Set.range f)) :
    IsLtDistributive κ Q := by
  intro ι hι E hE hE' q
  -- The preimages of the dense lower sets `E i` are dense lower sets of `P`.
  have hD (i : ι) : IsCoinitial (f ⁻¹' E i) := fun p ↦ by
    obtain ⟨e, he, hep⟩ := hE i (f p)
    obtain ⟨r, hrp, hre⟩ := hloc p e hep
    exact ⟨r, hE' i hre he, hrp⟩
  obtain ⟨p, hp⟩ := Set.exists_range_iff.1 (hd q)
  obtain ⟨r, hr, hrp⟩ := h.isCoinitial_iInter hι hD (fun i ↦ (hE' i).preimage hf) p
  rw [← Set.preimage_iInter] at hr
  exact ⟨f r, hr, (hf hrp).trans hp⟩

/-- Distributivity passes back along a monotone map `f` with dense range which reflects the
order. -/
theorem IsLtDistributive.of_reflect_le (h : IsLtDistributive κ Q) (hf : Monotone f)
    (hr : ∀ p p', f p ≤ f p' → p ≤ p') (hd : IsCoinitial (Set.range f)) :
    IsLtDistributive κ P := by
  intro ι hι D hD hD' p
  -- The downward closures of the images `f '' D i` are dense lower sets of `Q`.
  have hE (i : ι) : IsCoinitial (lowerClosure (f '' D i) : Set Q) := fun q ↦ by
    obtain ⟨p, hp⟩ := Set.exists_range_iff.1 (hd q)
    obtain ⟨d, hd, hdp⟩ := hD i p
    exact ⟨f d, subset_lowerClosure (Set.mem_image_of_mem f hd), (hf hdp).trans hp⟩
  obtain ⟨q, hq, hqp⟩ := h.isCoinitial_iInter hι hE (fun i ↦ (lowerClosure _).lower) (f p)
  obtain ⟨r, hrq⟩ := Set.exists_range_iff.1 (hd q)
  refine ⟨r, Set.mem_iInter.2 fun i ↦ ?_, hr r p (hrq.trans hqp)⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hqd⟩ := mem_lowerClosure.1 (Set.mem_iInter.1 hq i)
  exact hD' i (hr r d (hrq.trans hqd)) hd

/-- Distributivity is invariant under a monotone map with dense range which reflects the order. -/
theorem isLtDistributive_iff_of_isCoinitial_range (hf : Monotone f)
    (hr : ∀ p p', f p ≤ f p' → p ≤ p') (hd : IsCoinitial (Set.range f)) :
    IsLtDistributive κ P ↔ IsLtDistributive κ Q := by
  refine ⟨(·.of_isCoinitial_range hf (fun p q hq ↦ ?_) hd), (·.of_reflect_le hf hr hd)⟩
  -- A map with dense range which reflects the order satisfies the local range condition.
  obtain ⟨r, hrq⟩ := Set.exists_range_iff.1 (hd q)
  exact ⟨r, hr r p (hrq.trans hq), hrq⟩

/-- Countable distributivity passes along a monotone map `f` with dense range which satisfies the
local range condition. -/
theorem IsCountablyDistributive.of_isCoinitial_range (h : IsCountablyDistributive P)
    (hf : Monotone f) (hloc : ∀ p, ∀ q ≤ f p, ∃ r ≤ p, f r ≤ q) (hd : IsCoinitial (Set.range f)) :
    IsCountablyDistributive Q :=
  isLtDistributive_aleph_one_iff.1 <|
    (isLtDistributive_aleph_one_iff.2 h : IsLtDistributive (ℵ₁ : Cardinal.{0}) P)
      |>.of_isCoinitial_range hf hloc hd

/-- Countable distributivity passes back along a monotone map with dense range which reflects the
order. -/
theorem IsCountablyDistributive.of_reflect_le (h : IsCountablyDistributive Q) (hf : Monotone f)
    (hr : ∀ p p', f p ≤ f p' → p ≤ p') (hd : IsCoinitial (Set.range f)) :
    IsCountablyDistributive P :=
  isLtDistributive_aleph_one_iff.1 <|
    (isLtDistributive_aleph_one_iff.2 h : IsLtDistributive (ℵ₁ : Cardinal.{0}) Q).of_reflect_le
      hf hr hd

/-- Countable distributivity is invariant under a monotone map with dense range which reflects the
order. -/
theorem isCountablyDistributive_iff_of_isCoinitial_range (hf : Monotone f)
    (hr : ∀ p p', f p ≤ f p' → p ≤ p') (hd : IsCoinitial (Set.range f)) :
    IsCountablyDistributive P ↔ IsCountablyDistributive Q :=
  isLtDistributive_aleph_one_iff.symm.trans <|
    (isLtDistributive_iff_of_isCoinitial_range (κ := (ℵ₁ : Cardinal.{0})) hf hr hd).trans
      isLtDistributive_aleph_one_iff

/-- A preorder of conditions is `<κ`-distributive if and only if a dense subset of it is. -/
theorem isLtDistributive_subtype_iff {S : Set P} (hS : IsCoinitial S) :
    IsLtDistributive κ S ↔ IsLtDistributive κ P :=
  isLtDistributive_iff_of_isCoinitial_range (Subtype.val_monotone _) (fun _ _ h ↦ h)
    (by rwa [Subtype.range_coe])

/-- **A dense closed presentation gives distributivity.** A preorder of conditions with a dense
`<κ`-closed subset is `<κ`-distributive. -/
theorem isLtDistributive_of_isCoinitial_of_isLtClosed {S : Set P} (hS : IsCoinitial S)
    (h : IsLtClosed κ S) : IsLtDistributive κ P :=
  (isLtDistributive_subtype_iff hS).1 h.isLtDistributive

end Transfer

/-! ### The distributive law of the completion -/

/-- A complete lattice `B` satisfies the `<κ`-distributive law when meets of fewer than `κ`
suprema distribute over them: `⨅ i, sSup (S i) = ⨆ f, ⨅ i, f i`, the supremum ranging over choice
functions `f` with `f i ∈ S i`. -/
def IsLtDistributiveLaw (κ : Cardinal.{w}) (B : Type v) [CompleteLattice B] : Prop :=
  ∀ (ι : Type w), #ι < κ → ∀ S : ι → Set B, ⨅ i, sSup (S i) = ⨆ f : ∀ i, S i, ⨅ i, (f i : B)

section Law

variable {B : Type v}

/-- The `<κ`-distributive law, restated. The body of `TauCeti.Forcing.IsLtDistributiveLaw` is not
exposed outside this module. -/
theorem isLtDistributiveLaw_iff [CompleteLattice B] : IsLtDistributiveLaw κ B ↔
    ∀ (ι : Type w), #ι < κ → ∀ S : ι → Set B, ⨅ i, sSup (S i) = ⨆ f : ∀ i, S i, ⨅ i, (f i : B) :=
  (Iff.rfl)

/-- Under the `<κ`-distributive law, a meet of fewer than `κ` suprema is the supremum, over choice
functions, of the corresponding meets. -/
theorem IsLtDistributiveLaw.iInf_sSup_eq [CompleteLattice B] (h : IsLtDistributiveLaw κ B)
    {ι : Type w} (hι : #ι < κ) (S : ι → Set B) :
    ⨅ i, sSup (S i) = ⨆ f : ∀ i, S i, ⨅ i, (f i : B) :=
  h ι hι S

/-- Under the `<κ`-distributive law, a meet of fewer than `κ` indexed suprema is the supremum, over
choice functions, of the corresponding meets. This is the indexed form of
`TauCeti.Forcing.IsLtDistributiveLaw.iInf_sSup_eq`, and the analogue of `iInf_iSup_eq` for
completely distributive lattices. -/
theorem IsLtDistributiveLaw.iInf_iSup_eq [CompleteLattice B] (h : IsLtDistributiveLaw κ B)
    {ι : Type w} (hι : #ι < κ) {β : ι → Sort*} (g : ∀ i, β i → B) :
    ⨅ i, ⨆ j, g i j = ⨆ f : ∀ i, β i, ⨅ i, g i (f i) := by
  refine le_antisymm ?_ le_iInf_iSup
  have hlaw := h.iInf_sSup_eq hι fun i ↦ Set.range (g i)
  simp only [sSup_range] at hlaw
  rw [hlaw]
  -- A choice of a member of each range is the image of a choice of indices.
  refine iSup_le fun f ↦ ?_
  choose j hj using fun i ↦ (f i).property
  exact le_iSup_of_le j (iInf_mono fun i ↦ (hj i).ge)

/-- The distributive law for a larger cardinal implies the law for a smaller one. -/
theorem IsLtDistributiveLaw.mono [CompleteLattice B] (h : IsLtDistributiveLaw κ B)
    (hκ : κ' ≤ κ) : IsLtDistributiveLaw κ' B :=
  fun _ hι ↦ h _ (hι.trans_le hκ)

/-- A completely distributive lattice satisfies every distributive law. -/
theorem isLtDistributiveLaw_of_completelyDistribLattice [CompletelyDistribLattice B] :
    IsLtDistributiveLaw κ B := by
  intro ι _ S
  simp_rw [sSup_eq_iSup']
  exact iInf_iSup_eq

end Law

namespace CompletionMap

variable {B : Type v} [CompleteBooleanAlgebra B]

/-- **A distributive forcing has a distributive completion.** If a preorder of conditions is
`<κ`-distributive, every complete Boolean algebra it has a completion map into satisfies the
`<κ`-distributive law. No separativity is needed. -/
theorem isLtDistributiveLaw (e : CompletionMap P B) (h : IsLtDistributive κ P) :
    IsLtDistributiveLaw κ B := by
  intro ι hι S
  refine le_antisymm (e.le_of_forall_le_imp_le fun p hp ↦ e.le_of_forall_le_exists_le
    fun r hrp ↦ ?_) (iSup_le fun f ↦ le_iInf fun i ↦ (iInf_le _ i).trans (le_sSup (f i).property))
  -- The conditions whose image lies below a member of `S i` or is disjoint from all of `S i`.
  let D (i : ι) : Set P := {s | (∃ x ∈ S i, e s ≤ x) ∨ Disjoint (e s) (sSup (S i))}
  have hD (i : ι) : IsCoinitial (D i) := by
    intro t
    by_cases ht : Disjoint (e t) (sSup (S i))
    · exact ⟨t, Or.inr ht, le_rfl⟩
    · obtain ⟨x, hx, htx⟩ := not_forall₂.1 (mt disjoint_sSup_iff.2 ht)
      obtain ⟨s, hst, hs⟩ := e.exists_le_apply_le_of_inf_ne_bot (_root_.disjoint_iff.not.1 htx)
      exact ⟨s, Or.inl ⟨x, hx, hs⟩, hst⟩
  have hD' (i : ι) : IsLowerSet (D i) := fun s t hts hs ↦ hs.imp
    (fun ⟨x, hx, hsx⟩ ↦ ⟨x, hx, (OrderHomClass.mono e hts).trans hsx⟩)
    (Disjoint.mono_left (OrderHomClass.mono e hts))
  obtain ⟨s, hs, hsr⟩ := h.isCoinitial_iInter hι hD hD' r
  rw [Set.mem_iInter] at hs
  -- Below `p`, the second alternative is impossible, so `s` chooses a member of each `S i`.
  have hsS (i : ι) : ∃ x ∈ S i, e s ≤ x := (hs i).resolve_right fun hdis ↦
    e.ne_bot s (hdis.eq_bot_of_le
      ((OrderHomClass.mono e (hsr.trans hrp)).trans (hp.trans (iInf_le _ i))))
  choose f hfS hf using hsS
  exact ⟨s, hsr, (le_iInf hf).trans (le_iSup_of_le (fun i ↦ ⟨f i, hfS i⟩) le_rfl)⟩

/-- **A separative forcing with a distributive completion is distributive.** If the conditions
form a separative preorder, and some completion map lands in a complete Boolean algebra satisfying
the `<κ`-distributive law, then the conditions are `<κ`-distributive. -/
theorem isLtDistributive_of_isLtDistributiveLaw (e : CompletionMap P B)
    (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) (h : IsLtDistributiveLaw κ B) :
    IsLtDistributive κ P := by
  intro ι hι D hD hD' p
  -- Each dense set has images with supremum `⊤`.
  have htop (i : ι) : sSup (e '' D i) = ⊤ := top_le_iff.1 <| e.le_of_forall_le_imp_le
    fun q _ ↦ e.le_of_forall_le_exists_le fun r _ ↦
      (hD i r).imp fun s hs ↦ ⟨hs.2, le_sSup (Set.mem_image_of_mem e hs.1)⟩
  have hlaw := h.iInf_sSup_eq hι fun i ↦ e '' D i
  simp_rw [htop, iInf_top] at hlaw
  -- So the image of `p` meets the meet of a choice of images, one from each dense set.
  obtain ⟨f, hf⟩ : ∃ f : ∀ i, e '' D i, e p ⊓ ⨅ i, (f i : B) ≠ ⊥ := by
    by_contra! hf
    apply e.ne_bot p
    rw [← inf_top_eq (e p), hlaw, inf_iSup_eq]
    exact iSup_eq_bot.2 hf
  obtain ⟨s, hs⟩ := e.exists_le hf
  refine ⟨s, Set.mem_iInter.2 fun i ↦ ?_,
    (e.apply_le_apply_iff_of_separative hsep).1 (hs.trans inf_le_left)⟩
  obtain ⟨d, hd, hfd⟩ := (f i).property
  exact hD' i ((e.apply_le_apply_iff_of_separative hsep).1 ((hs.trans inf_le_right).trans
    ((iInf_le _ i).trans hfd.ge))) hd

/-- **Distributivity is the distributive law of the completion.** A separative preorder of
conditions is `<κ`-distributive if and only if a complete Boolean algebra it has a completion map
into satisfies the `<κ`-distributive law. -/
theorem isLtDistributiveLaw_iff_isLtDistributive (e : CompletionMap P B)
    (hsep : ∀ p q : P, (∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q) → p ≤ q) :
    IsLtDistributiveLaw κ B ↔ IsLtDistributive κ P :=
  ⟨e.isLtDistributive_of_isLtDistributiveLaw hsep, e.isLtDistributiveLaw⟩

end CompletionMap

end TauCeti.Forcing

/-! ### Invariance under order isomorphisms -/

namespace OrderIso

open TauCeti.Forcing

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {κ : Cardinal.{w}}

/-- `<κ`-distributivity is invariant under order isomorphisms. -/
theorem isLtDistributive_iff (e : P ≃o Q) : IsLtDistributive κ P ↔ IsLtDistributive κ Q :=
  isLtDistributive_iff_of_isCoinitial_range e.monotone (fun _ _ ↦ e.le_iff_le.1)
    (e.range_eq ▸ .univ)

/-- Countable distributivity is invariant under order isomorphisms. -/
theorem isCountablyDistributive_iff (e : P ≃o Q) :
    IsCountablyDistributive P ↔ IsCountablyDistributive Q :=
  isCountablyDistributive_iff_of_isCoinitial_range e.monotone (fun _ _ ↦ e.le_iff_le.1)
    (e.range_eq ▸ .univ)

end OrderIso
