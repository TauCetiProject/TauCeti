/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Specialization
import Mathlib.Topology.LocalAtTarget
import TauCeti.Data.ENat.Monoid
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Sober

/-!
# Krull dimension of topological spaces: open covers and closed points

This file records facts about the topological Krull dimension and the codimension of points.

The Krull dimension of a space is the supremum of the Krull dimensions of the members of an open
cover: an irreducible closed subset meeting an open subset `U` is the closure of its trace on `U`,
so every chain of irreducible closed subsets of the whole space restricts to a chain of the same
length in any open subset containing a point of its smallest member. For schemes this is what
reduces dimension computations to affine opens. Similarly, the preimage of a set under an
embedding has the Krull dimension of the part of the set lying in the range.

For the specialization preorder, defined on any topological space, the codimension
`Order.coheight x` of a point is the supremum of the lengths of the chains of proper
generalizations of `x`. On a T₀ space the specialization preorder is a partial order; there, on a
space all of whose points have codimension at most one, a point of codimension exactly one is
closed, since a proper specialization of such a point would have codimension at least two.

## Main declarations

* `TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding`: the Krull dimension of a space
  covered by the ranges of open embeddings is the supremum of the Krull dimensions of their
  domains.
* `Topology.IsEmbedding.topologicalKrullDim_preimage`: the preimage of a set under an embedding
  has the Krull dimension of the part of the set in the range.
* `TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one`: on a T₀ space all
  of whose points have codimension at most one for the specialization order, a point of
  codimension one is closed.
* `TauCeti.height_pos_of_not_isClosed_singleton`: on a T₀ space, a point that is not closed has
  positive height for the specialization order.
* `TauCeti.eq_genericPoint_of_not_isClosed_of_topologicalKrullDim_le_one`: in a sober
  irreducible space of dimension at most one, every non-closed point is the generic point.
* `TauCeti.coheight_eq_one_iff_notMem_genericPoints`: in a quasi-sober space of dimension at most
  one, the points of codimension one are exactly the points which are not generic points of
  irreducible components.
* `TauCeti.krullDim_specialization_eq`: passing to the type synonym `Specialization` preserves
  the Krull dimension of the specialization preorder.
* `TauCeti.krullDim_le_topologicalKrullDim`: the Krull dimension of the specialization preorder
  is at most the topological Krull dimension.
* `TauCeti.coheight_le_topologicalKrullDim` and `TauCeti.height_le_topologicalKrullDim`: the
  codimension and the height of a point for the specialization preorder are at most the Krull
  dimension of the space.
* `TauCeti.topologicalKrullDim_eq_bot_iff` and `TauCeti.topologicalKrullDim_nonneg_iff`: the
  Krull dimension is `⊥` exactly on the empty space, and nonnegative exactly on nonempty spaces.
* `TauCeti.topologicalKrullDim_lt_of_add_one_le`: if
  `topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`, `Y` is nonempty and
  `topologicalKrullDim X` is finite, then `topologicalKrullDim X < topologicalKrullDim Y`.
* `TauCeti.exists_topologicalKrullDim_eq_natCast`: the Krull dimension of a nonempty space is a
  natural number if it is finite.
* `TauCeti.topologicalKrullDim_eq_zero_of_subsingleton`: a one-point space has Krull dimension
  zero.
* `TauCeti.topologicalKrullDim_fiber_eq`: the fibre `f ⁻¹' {y}` of a map has the Krull dimension
  of the subtype `{x // f x = y}`, empty fibres included.
* `TauCeti.nontrivial_of_topologicalKrullDim_pos`: a space of positive Krull dimension has at
  least two points.
* `Specializes.one_le_topologicalKrullDim_of_ne`: a T₀ space with a proper specialization has
  Krull dimension at least one.
* `TauCeti.topologicalKrullDim_eq_iSup_coheight`: on a quasi-sober space, the Krull dimension is
  the supremum of the codimensions of the points for the specialization preorder.
* `TauCeti.topologicalKrullDim_eq_krullDim_specialization`: on a quasi-sober space, the Krull
  dimension equals the Krull dimension of the specialization preorder.
* `TauCeti.topologicalKrullDim_eq_iSup_height`: the same dimension is the supremum of point heights.
* `TauCeti.topologicalKrullDim_le_of_forall_coheight_le`: on a quasi-sober space all of whose
  points have codimension at most `n`, the Krull dimension is at most `n`.
* `TauCeti.height_eq_topologicalKrullDim_closure_singleton`: on a quasi-sober space, the height
  of a point for the specialization preorder is the Krull dimension of its closure.
* `IsGenericPoint.height_eq_topologicalKrullDim`: on a quasi-sober space, the height of a generic
  point of the whole space is the Krull dimension of the space.
* `TauCeti.topologicalKrullDim_closure_singleton_le_of_not_isMax`: on a quasi-sober space all
  of whose points have codimension at most `d + 1`, the closure of a point that is not a generic
  point of an irreducible component has dimension at most `d`.
* `SpecializingMap.height_apply_le_height`: a specializing map from a T₀ space cannot
  increase point height.
* `Topology.IsInducing.height_apply_eq_height`: an inducing specializing map preserves point
  height; `Topology.IsClosedEmbedding.height_apply_eq_height` is the case of a closed embedding.
* `Topology.IsClosedEmbedding.topologicalKrullDim_closure_singleton`: a closed embedding preserves
  the dimension of the closure of a point.
* `Topology.IsInducing.coheight_apply_eq_coheight`: dually, an inducing generalizing map
  preserves the codimension of a point, with no sobriety or separation axiom;
  `Topology.IsInducing.coheight_subtype_eq` is its version for subsets matched by the map.
* `SpecializingMap.topologicalKrullDim_le_of_surjective`: a surjective specializing map from
  a T₀ space to a quasi-sober space cannot increase dimension; source sobriety is unnecessary.
* `IsClosedMap.topologicalKrullDim_le_of_range_subset`: a subspace of the image of a closed map has
  dimension at most that of the source.
* `GeneralizingMap.coheight_apply_le_coheight`: a continuous generalizing map cannot increase
  the codimension of a point.
* `GeneralizingMap.topologicalKrullDim_le_of_surjective`: the target of a continuous, surjective,
  generalizing map to a quasi-sober space has dimension at most its source.
-/

public section

open Order Topology TopologicalSpace

namespace TauCeti

/-- The Krull dimension of a space covered by the ranges of a family of open embeddings is the
supremum of the Krull dimensions of their domains. -/
theorem topologicalKrullDim_eq_iSup_of_isOpenEmbedding {X ι : Type*} [TopologicalSpace X]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] (f : ∀ i, Y i → X)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hcover : ∀ x, ∃ i, x ∈ Set.range (f i)) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (Y i) := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun i ↦ (hf i).isInducing.topologicalKrullDim_le)
  -- A point `f i y` of the smallest member of the chain `p` lies in every member, so `p` is a
  -- chain of irreducible closed sets meeting the range of `f i`, hence comes from `Y i`.
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨i, y, rfl⟩ := hcover x
  let q : LTSeries {V : IrreducibleCloseds X | ((f i) ⁻¹' V).Nonempty} :=
    ⟨p.length, fun j ↦ ⟨p j, y, p.monotone (Fin.zero_le j) hx⟩, fun j ↦ p.step j⟩
  exact le_iSup_of_le i (q.map _
    (IrreducibleCloseds.orderIsoOfIsOpenEmbedding (f i) (hf i)).symm.strictMono).length_le_krullDim

/-- The dimension of a subset covered by open embeddings is the supremum of the dimensions
of its inverse images in their domains. The embeddings need only cover the given subset. -/
theorem topologicalKrullDim_eq_iSup_preimage_of_isOpenEmbedding {X ι : Type*}
    [TopologicalSpace X] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (Z : Set X) (f : ∀ i, Y i → X) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ∀ x ∈ Z, ∃ i, x ∈ Set.range (f i)) :
    topologicalKrullDim Z = ⨆ i, topologicalKrullDim ((f i) ⁻¹' Z) := by
  apply topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i ↦ Z.restrictPreimage (f i))
    (fun i ↦ (hf i).restrictPreimage Z)
  intro x
  simpa only [Set.range_restrictPreimage, Set.mem_preimage] using hcover x x.property

attribute [local instance] specializationOrder in
/-- On a T₀ topological space all of whose points have codimension at most `n` for the
specialization order, a point of codimension `n` is closed. -/
theorem isClosed_singleton_of_forall_coheight_le_of_coheight_eq {α : Type*}
    [TopologicalSpace α] [T0Space α] {n : ℕ}
    (hdim : ∀ y : α, coheight y ≤ n) {x : α} (hx : coheight x = n) :
    IsClosed ({x} : Set α) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
  -- `y ∈ closure {x}` says `x ⤳ y`, which is exactly `y ≤ x` in the specialization order; a
  -- strict such `y` would be a proper specialization of `x`, hence of codimension above `n`.
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  rcases eq_or_ne y x with rfl | hne
  · exact Set.mem_singleton _
  refine absurd (hdim y) (not_le.mpr ?_)
  simpa [hx] using Order.coheight_strictAnti (lt_of_le_of_ne hyx hne) (by simp [hx])

attribute [local instance] specializationOrder in
/-- On a T₀ topological space all of whose points have codimension at most one for the
specialization order, a point of codimension one is closed. -/
theorem isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one {α : Type*}
    [TopologicalSpace α] [T0Space α]
    (hdim : ∀ y : α, coheight y ≤ 1) {x : α} (hx : coheight x = 1) :
    IsClosed ({x} : Set α) :=
  isClosed_singleton_of_forall_coheight_le_of_coheight_eq (n := 1) (by simpa using hdim)
    (by simpa using hx)

attribute [local instance] specializationOrder in
/-- On a T₀ space, a point that is not closed has a proper specialization, so its height for the
specialization order is positive. -/
theorem height_pos_of_not_isClosed_singleton {α : Type*} [TopologicalSpace α] [T0Space α]
    {x : α} (hx : ¬ IsClosed ({x} : Set α)) : 0 < height x := by
  rw [Order.height_pos]
  intro hmin
  refine hx (closure_eq_iff_isClosed.mp (Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure))
  -- `y ∈ closure {x}` says `y ≤ x` in the specialization order, so `y = x` by minimality.
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact Set.mem_singleton_iff.mpr (le_antisymm hyx (hmin hyx))

attribute [local instance] specializationPreorder in
/-- The Krull dimension of `Specialization α` equals that of `α` with its specialization
preorder. The type synonym carries this preorder by definition. -/
theorem krullDim_specialization_eq (α : Type*) [TopologicalSpace α] :
    krullDim (Specialization α) = krullDim α := (rfl)

attribute [local instance] specializationPreorder in
/-- The Krull dimension of a space for the specialization preorder is at most its topological
Krull dimension. -/
theorem krullDim_le_topologicalKrullDim (α : Type*) [TopologicalSpace α] :
    krullDim α ≤ topologicalKrullDim α := by
  -- A chain of proper specializations `y₀ ⤳ … ⤳ yₙ` gives the chain of irreducible closed sets
  -- `closure {yₙ} ⊆ … ⊆ closure {y₀}`, strictly increasing since the specializations are proper.
  let c : α → IrreducibleCloseds α :=
    fun y ↦ ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hc : StrictMono c := fun y z hyz ↦
    lt_of_le_of_ne (specializes_iff_closure_subset.mp hyz.le) fun h ↦ hyz.not_ge
      (specializes_iff_closure_subset.mpr (congrArg SetLike.coe h).ge)
  exact krullDim_le_of_strictMono c hc

attribute [local instance] specializationPreorder in
/-- The codimension of a point for the specialization preorder is at most the Krull dimension of
the space. -/
theorem coheight_le_topologicalKrullDim {α : Type*} [TopologicalSpace α] (x : α) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim α :=
  (coheight_le_krullDim x).trans (krullDim_le_topologicalKrullDim α)

attribute [local instance] specializationOrder in
/-- In a T₀ space of dimension at most `n`, a point of codimension at least `n` is closed. -/
theorem isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight {α : Type*}
    [TopologicalSpace α] [T0Space α] {n : ℕ}
    (hdim : topologicalKrullDim α ≤ n) {x : α} (hx : n ≤ coheight x) :
    IsClosed ({x} : Set α) := by
  have h (y : α) : coheight y ≤ n :=
    WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim y).trans hdim)
  exact isClosed_singleton_of_forall_coheight_le_of_coheight_eq h (le_antisymm (h x) hx)

attribute [local instance] specializationOrder in
/-- In a sober irreducible space of dimension at most one, every non-closed point is the generic
point. -/
theorem eq_genericPoint_of_not_isClosed_of_topologicalKrullDim_le_one {α : Type*}
    [TopologicalSpace α] [T0Space α] [QuasiSober α] [IrreducibleSpace α]
    (hdim : topologicalKrullDim α ≤ 1) {x : α} (hx : ¬ IsClosed ({x} : Set α)) :
    x = genericPoint α := by
  by_contra hne
  have hge : 1 ≤ coheight x := Order.one_le_iff_pos.mpr
    (coheight_pos.mpr (not_isMax_iff.mpr ⟨genericPoint α,
      lt_of_le_of_ne (genericPoint_specializes x) hne⟩))
  exact hx (isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hdim hge)

attribute [local instance] specializationPreorder in
/-- In a quasi-sober space of dimension at most one, the points of codimension one for the
specialization preorder are exactly the points which are not generic points of irreducible
components. -/
theorem coheight_eq_one_iff_notMem_genericPoints {α : Type*} [TopologicalSpace α] [QuasiSober α]
    (hdim : topologicalKrullDim α ≤ 1) {x : α} :
    coheight x = 1 ↔ x ∉ genericPoints α := by
  have hle : coheight x ≤ 1 := by exact_mod_cast (coheight_le_topologicalKrullDim x).trans hdim
  rw [← hle.ge_iff_eq, one_le_iff_pos, coheight_pos, not_iff_not, isMax_iff_mem_genericPoints]

attribute [local instance] specializationPreorder in
/-- The height of a point for the specialization preorder is at most the Krull dimension of the
space. -/
theorem height_le_topologicalKrullDim {α : Type*} [TopologicalSpace α] (x : α) :
    (height x : WithBot ℕ∞) ≤ topologicalKrullDim α :=
  (height_le_krullDim x).trans (krullDim_le_topologicalKrullDim α)

/-- The Krull dimension of a topological space is `⊥` exactly when the space is empty: a point
`x` gives the irreducible closed subset `closure {x}`, and irreducible sets are nonempty. -/
@[simp]
theorem topologicalKrullDim_eq_bot_iff {α : Type*} [TopologicalSpace α] :
    topologicalKrullDim α = ⊥ ↔ IsEmpty α := by
  rw [topologicalKrullDim, krullDim_eq_bot_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ h.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩,
    fun h ↦ ⟨fun Z ↦ h.false Z.isIrreducible.nonempty.some⟩⟩

/-- The Krull dimension of a topological space is nonnegative exactly when the space is
nonempty. -/
theorem topologicalKrullDim_nonneg_iff {α : Type*} [TopologicalSpace α] :
    0 ≤ topologicalKrullDim α ↔ Nonempty α := by
  rw [topologicalKrullDim, krullDim_nonneg_iff]
  exact ⟨fun ⟨Z⟩ ↦ Z.isIrreducible.nonempty.to_subtype.map Subtype.val,
    fun ⟨x⟩ ↦ ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩⟩

/-- The Krull dimension of a nonempty space is a natural number if it is not `⊤`. -/
theorem exists_topologicalKrullDim_eq_natCast {α : Type*} [TopologicalSpace α] [Nonempty α]
    (h : topologicalKrullDim α ≠ ⊤) : ∃ n : ℕ, topologicalKrullDim α = n := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (topologicalKrullDim_eq_bot_iff.not.mpr (not_isEmpty_of_nonempty α))
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (show d ≠ ⊤ by rintro rfl; exact h hd.symm)
  exact ⟨n, hd.symm⟩

/-- If `topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`, the space `Y` is nonempty and
`topologicalKrullDim X` is finite, then `topologicalKrullDim X < topologicalKrullDim Y`. The
hypotheses `Nonempty Y` and `topologicalKrullDim X ≠ ⊤` are needed: for empty `X` and `Y`, and
for `X = Y` of infinite Krull dimension, the additive bound holds and the strict one fails. -/
theorem topologicalKrullDim_lt_of_add_one_le {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] (hX : topologicalKrullDim X ≠ ⊤)
    (h : topologicalKrullDim X + 1 ≤ topologicalKrullDim Y) :
    topologicalKrullDim X < topologicalKrullDim Y :=
  (ENat.WithBot.add_one_le_iff_of_ne_top hX
    (topologicalKrullDim_eq_bot_iff.not.mpr (not_isEmpty_of_nonempty Y))).mp h

/-- A one-point topological space has Krull dimension zero. -/
@[simp]
theorem topologicalKrullDim_eq_zero_of_subsingleton {α : Type*} [TopologicalSpace α]
    [Nonempty α] [Subsingleton α] : topologicalKrullDim α = 0 :=
  le_antisymm (topologicalKrullDim_zero_of_discreteTopology α)
    (topologicalKrullDim_nonneg_iff.2 ‹_›)

/-- The subtype `{x // f x = y}` has the Krull dimension of the fibre `f ⁻¹' {y}`: the two are
homeomorphic by `Homeomorph.Set.preimageSingleton`, empty fibres included. -/
theorem topologicalKrullDim_fiber_eq {X Y : Type*} [TopologicalSpace X] (f : X → Y) (y : Y) :
    topologicalKrullDim {x // f x = y} = topologicalKrullDim (f ⁻¹' {y}) :=
  ((Homeomorph.Set.preimageSingleton f y).isHomeomorph.topologicalKrullDim_eq).symm

/-- A topological space of positive Krull dimension has at least two points. -/
theorem nontrivial_of_topologicalKrullDim_pos {α : Type*} [TopologicalSpace α]
    (h : 0 < topologicalKrullDim α) : Nontrivial α := by
  by_contra hα
  have : Subsingleton α := not_nontrivial_iff_subsingleton.mp hα
  exact (topologicalKrullDim_zero_of_discreteTopology α).not_gt h

attribute [local instance] specializationOrder in
/-- In a T₀ space, a proper specialization `x ⤳ y` makes `y` a point of positive codimension, so
the Krull dimension is at least one. -/
theorem _root_.Specializes.one_le_topologicalKrullDim_of_ne {α : Type*} [TopologicalSpace α]
    [T0Space α] {x y : α} (h : x ⤳ y) (hne : x ≠ y) : 1 ≤ topologicalKrullDim α := by
  have hpos : 1 ≤ coheight y :=
    Order.one_le_iff_pos.mpr (coheight_pos.mpr (not_isMax_iff.mpr ⟨x, lt_of_le_of_ne h hne.symm⟩))
  exact le_trans (by exact_mod_cast hpos) (coheight_le_topologicalKrullDim y)

attribute [local instance] specializationPreorder in
/-- On a quasi-sober topological space, the Krull dimension is the supremum of the codimensions of
the points for the specialization preorder: generic points of a chain of irreducible closed
subsets form a chain of proper generalizations. -/
theorem topologicalKrullDim_eq_iSup_coheight (α : Type*) [TopologicalSpace α] [QuasiSober α] :
    topologicalKrullDim α = ⨆ x : α, (coheight x : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup_le coheight_le_topologicalKrullDim)
  -- Choosing a generic point of each irreducible closed subset is strictly monotone.
  let g : IrreducibleCloseds α → α := fun s ↦ s.isIrreducible.genericPoint
  have hg (s : IrreducibleCloseds α) : closure {g s} = s :=
    s.isIrreducible.closure_genericPoint s.isClosed
  have hmono : StrictMono g := fun s t hst ↦ lt_of_le_not_ge
    (specializes_iff_closure_subset.mpr (by rw [hg, hg]; exact hst.le)) fun h ↦
      hst.not_ge (by simpa only [hg, SetLike.coe_subset_coe] using
        specializes_iff_closure_subset.mp h)
  rw [← krullDim_eq_iSup_coheight]
  exact krullDim_le_of_strictMono g hmono

attribute [local instance] specializationPreorder in
/-- On a quasi-sober space, the specialization preorder computes the Krull dimension.
For locally spectral spaces this is the dimension in Scholze, *Étale cohomology of diamonds*,
Definition 21.1(i). -/
theorem topologicalKrullDim_eq_krullDim_specialization (α : Type*) [TopologicalSpace α]
    [QuasiSober α] : topologicalKrullDim α = krullDim α := by
  rw [topologicalKrullDim_eq_iSup_coheight, krullDim_eq_iSup_coheight]

attribute [local instance] specializationPreorder in
/-- The Krull dimension of a quasi-sober space is the supremum of the heights of its points
in the specialization preorder. -/
theorem topologicalKrullDim_eq_iSup_height (α : Type*) [TopologicalSpace α] [QuasiSober α] :
    topologicalKrullDim α = ⨆ x : α, (height x : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_krullDim_specialization, krullDim_eq_iSup_height]

attribute [local instance] specializationPreorder in
/-- On a quasi-sober topological space all of whose points have codimension at most `n` for the
specialization preorder, the Krull dimension is at most `n`. -/
theorem topologicalKrullDim_le_of_forall_coheight_le {α : Type*} [TopologicalSpace α]
    [QuasiSober α] {n : ℕ∞} (h : ∀ x : α, coheight x ≤ n) : topologicalKrullDim α ≤ n := by
  rw [topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x ↦ by exact_mod_cast h x

attribute [local instance] specializationPreorder in
/-- On a quasi-sober topological space, the height of a point for the specialization preorder
(`x ≤ y ↔ y ⤳ x`) is the Krull dimension of its closure: the points below `x` are the points of
`closure {x}`, whose Krull dimension for the specialization preorder is the topological one. -/
theorem height_eq_topologicalKrullDim_closure_singleton {α : Type*} [TopologicalSpace α]
    [QuasiSober α] (x : α) :
    (height x : WithBot ℕ∞) = topologicalKrullDim (closure ({x} : Set α)) := by
  have : QuasiSober (closure ({x} : Set α)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
  -- The points of the closure of `x`, ordered by specialization within the closure, are the
  -- points below `x`. The preorder is passed explicitly: the closure also carries the preorder
  -- induced from `α`, which agrees with it only propositionally.
  let P := specializationPreorder (closure ({x} : Set α))
  let e : @OrderIso (closure ({x} : Set α)) (Set.Iic x) P.toLE _ :=
    ⟨Equiv.subtypeEquivRight fun _ ↦ specializes_iff_mem_closure.symm,
      fun {a b} ↦ IsInducing.subtypeVal.specializes_iff (x := b) (y := a)⟩
  rw [height_eq_krullDim_Iic, topologicalKrullDim_eq_iSup_coheight,
    ← @krullDim_eq_iSup_coheight _ P, @krullDim_eq_of_orderIso _ _ P _ e]

attribute [local instance] specializationPreorder in
/-- On a quasi-sober topological space all of whose points have codimension at most `d + 1`
for the specialization preorder, the closure of a point `x` which is not maximal, that is, not
a generic point of an irreducible component, has Krull dimension at most `d`: a chain of
specializations of `x` extends by a proper generalization of `x`. For instance, a prime divisor on
a scheme of dimension at most two is a curve. -/
theorem topologicalKrullDim_closure_singleton_le_of_not_isMax {α : Type*} [TopologicalSpace α]
    [QuasiSober α] {d : ℕ} (hdim : ∀ y : α, coheight y ≤ d + 1) {x : α}
    (hx : ¬IsMax x) : topologicalKrullDim (closure ({x} : Set α)) ≤ d := by
  rw [← height_eq_topologicalKrullDim_closure_singleton]
  obtain ⟨y, hxy⟩ := not_isMax_iff.mp hx
  refine WithBot.coe_le_coe.mpr (height_le_iff'.mpr fun p hp ↦ ?_)
  -- Extending a chain of specializations ending at `x` by `y` gives a longer chain.
  have := (length_le_coheight_head (p := p.snoc y (hp ▸ hxy))).trans (hdim _)
  simp only [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one] at this
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this

end TauCeti

attribute [local instance] specializationPreorder in
/-- On a quasi-sober topological space, the height of a generic point `x` of the whole space for the
specialization preorder is the Krull dimension of the space, the closure of `x`. -/
theorem IsGenericPoint.height_eq_topologicalKrullDim {α : Type*} [TopologicalSpace α]
    [QuasiSober α] {x : α} (hx : IsGenericPoint x ⊤) :
    (height x : WithBot ℕ∞) = topologicalKrullDim α := by
  rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hx.def, Set.top_eq_univ,
    (Homeomorph.Set.univ α).isHomeomorph.topologicalKrullDim_eq]

attribute [local instance] specializationPreorder in
/-- A continuous generalizing map cannot increase the coheight of a point for the specialization
preorders: chains of proper generalizations lift along the map. -/
theorem GeneralizingMap.coheight_apply_le_coheight {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : GeneralizingMap f) (hcont : Continuous f) (x : X) :
    coheight (f x) ≤ coheight x := by
  refine coheight_le_iff'.mpr fun p hp ↦ ?_
  induction p using RelSeries.inductionOn generalizing x with
  | singleton y => simp
  | cons p y hy ih =>
    simp only [RelSeries.head_cons] at hp
    have hlt : f x < p.head := hp ▸ hy
    obtain ⟨x', hx', hfx'⟩ := hf hlt.le
    have hx : x < x' := lt_of_le_not_ge hx' fun h ↦
      hlt.not_ge (by simpa [hfx'] using hcont.specialization_monotone h)
    grw [RelSeries.cons_length, Nat.cast_add, Nat.cast_one, ih x' hfx'.symm]
    exact coheight_add_one_le hx

attribute [local instance] specializationPreorder in
/-- The target of a continuous, surjective, generalizing map to a quasi-sober space has Krull
dimension at most that of the source. -/
theorem GeneralizingMap.topologicalKrullDim_le_of_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober Y]
    {f : X → Y} (hf : GeneralizingMap f) (hcont : Continuous f)
    (hsurj : Function.Surjective f) : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact (WithBot.coe_le_coe.mpr (hf.coheight_apply_le_coheight hcont x)).trans
    (TauCeti.coheight_le_topologicalKrullDim x)

namespace Topology.IsEmbedding

/-- The preimage of a set `Z` under an embedding `e` is homeomorphic to the part of `Z` in the
range of `e`, so the two have the same Krull dimension. -/
theorem topologicalKrullDim_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : Y → X} (he : IsEmbedding e) (Z : Set X) :
    topologicalKrullDim ↥(e ⁻¹' Z) = topologicalKrullDim ↥(Z ∩ Set.range e) := by
  rw [← Set.preimage_inter_range]
  exact (he.homeomorphOfSubsetRange Set.inter_subset_right).isHomeomorph.topologicalKrullDim_eq

end Topology.IsEmbedding

attribute [local instance] specializationPreorder specializationOrder in
/-- A specializing map cannot increase the height of a point in the specialization orders.
Continuity is unnecessary: each strict specialization chain lifts, and its lifted points are
distinct because their images are distinct. -/
theorem SpecializingMap.height_apply_le_height {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space X]
    {f : X → Y} (hf : SpecializingMap f) (x : X) : height (f x) ≤ height x := by
  refine height_le fun p hp ↦ ?_
  induction p using RelSeries.inductionOn' generalizing x with
  | singleton y => simp
  | snoc p y hy ih =>
    simp only [RelSeries.last_snoc] at hp
    have hlt : p.last < f x := hp ▸ hy
    obtain ⟨x', hxx', hx'⟩ := hf hlt.le
    have hx'x : x' < x := lt_of_le_of_ne hxx' (by rintro rfl; exact hlt.ne hx'.symm)
    grw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one, ih x' hx'.symm]
    exact height_add_one_le hx'x

attribute [local instance] specializationPreorder in
/-- An inducing specializing map preserves the height of a point in the specialization preorders:
it reflects specializations, and every specialization of `f x` lifts to one of `x`. No continuity
or separation axiom is needed. -/
theorem Topology.IsInducing.height_apply_eq_height {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) (hs : SpecializingMap f) (x : X) : height (f x) = height x := by
  have hle {a b : X} : f a ≤ f b ↔ a ≤ b := hf.specializes_iff
  have hlt {a b : X} : f a < f b ↔ a < b := lt_iff_lt_of_le_iff_le' hle hle
  refine (height_eq_of_strictMono f (fun _ _ ↦ hlt.mpr) (fun a b hb ↦ ?_) x).symm
  obtain ⟨a', -, rfl⟩ := hs hb.le
  exact ⟨a', hlt.mp hb, rfl⟩

attribute [local instance] specializationPreorder in
/-- An inducing generalizing map preserves the codimension of a point in the specialization
preorders: it reflects specializations, and every generalization of `f x` lifts to one of `x`.
Unlike `Topology.IsOpenEmbedding.coheight_eq`, no sobriety or separation axiom is needed. -/
theorem Topology.IsInducing.coheight_apply_eq_coheight {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) (hg : GeneralizingMap f) (x : X) : coheight (f x) = coheight x := by
  have hle {a b : X} : f a ≤ f b ↔ a ≤ b := hf.specializes_iff
  have hlt {a b : X} : f a < f b ↔ a < b := lt_iff_lt_of_le_iff_le' hle hle
  refine (coheight_eq_of_strictMono f (fun _ _ ↦ hlt.mpr) (fun a b hb ↦ ?_) x).symm
  obtain ⟨a', -, rfl⟩ := hg hb.le
  exact ⟨a', hlt.mp hb, rfl⟩

attribute [local instance] specializationPreorder in
/-- Along an inducing generalizing map `f`, the coheight of a point `x` of a subset `T` of the
source, in the specialization order of `T`, is the coheight of `f x` in a subset `F` of the target
with `v ∈ T ↔ f v ∈ F`: the restriction `T → F` of `f` is again inducing and generalizing. For
`T = f ⁻¹' F` and an open embedding `f` this is the subset version of
`Topology.IsOpenEmbedding.coheight_eq`. -/
theorem Topology.IsInducing.coheight_subtype_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) (hg : GeneralizingMap f) {T : Set X}
    {F : Set Y} (hTF : ∀ v, v ∈ T ↔ f v ∈ F) {x : X} (hx : x ∈ T) :
    coheight (⟨x, hx⟩ : T) = coheight (⟨f x, (hTF x).1 hx⟩ : F) := by
  obtain rfl : T = f ⁻¹' F := Set.ext hTF
  rw [← specializationPreorder_subtype, ← specializationPreorder_subtype]
  exact ((hf.restrictPreimage F).coheight_apply_eq_coheight (hg.restrictPreimage F) ⟨x, hx⟩).symm

attribute [local instance] specializationPreorder in
/-- A closed embedding preserves the height of a point in the specialization preorders: the
specializations of `f x` lie in the closed range of `f`. On quasi-sober spaces this height is the
dimension of the closure of the point (`TauCeti.height_eq_topologicalKrullDim_closure_singleton`).
-/
theorem Topology.IsClosedEmbedding.height_apply_eq_height {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) (x : X) : height (f x) = height x :=
  hf.isInducing.height_apply_eq_height hf.isClosedMap.specializingMap x

/-- A closed embedding preserves the dimension of the closure of a point. -/
theorem Topology.IsClosedEmbedding.topologicalKrullDim_closure_singleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f)
    (x : X) : topologicalKrullDim (closure {f x}) = topologicalKrullDim (closure {x}) := by
  rw [← Set.image_singleton, hf.isClosedMap.closure_image_eq_of_continuous hf.continuous]
  exact (hf.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq.symm

attribute [local instance] specializationPreorder specializationOrder in
/-- A surjective specializing map from a T₀ space to a quasi-sober space cannot increase
Krull dimension. No continuity or sobriety of the source is required. -/
theorem SpecializingMap.topologicalKrullDim_le_of_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [QuasiSober Y]
    {f : X → Y} (hf : SpecializingMap f) (hsurj : Function.Surjective f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_height]
  refine iSup_le fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact (WithBot.coe_le_coe.mpr (hf.height_apply_le_height x)).trans
    (TauCeti.height_le_topologicalKrullDim x)

/-- **The dimension of a subspace of a closed image.** If `a : X → Y` is a closed map from a T₀
space to a quasi-sober space, then every space `Z` with an inducing map to `Y` whose range lies in
the range of `a` has Krull dimension at most that of `X`. -/
theorem IsClosedMap.topologicalKrullDim_le_of_range_subset {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T0Space X] [QuasiSober Y]
    {a : X → Y} (ha : IsClosedMap a) {i : Z → Y} (hi : IsInducing i)
    (h : Set.range i ⊆ Set.range a) : topologicalKrullDim Z ≤ topologicalKrullDim X := by
  have := ha.isClosed_range.isClosedEmbedding_subtypeVal.quasiSober
  have ha' : IsClosedMap (Set.rangeFactorization a) := ha.codRestrict Set.mem_range_self
  exact (hi.codRestrict fun z ↦ h ⟨z, rfl⟩).topologicalKrullDim_le.trans
    (ha'.specializingMap.topologicalKrullDim_le_of_surjective Set.rangeFactorization_surjective)
