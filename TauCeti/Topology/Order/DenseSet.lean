/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.WithTop
public import TauCeti.Data.Finset.Ceil

/-!
# A countable dense set of times and its finite meshes

On a second-countable linear order `ι` with the order topology, a right-continuous function is
not determined by its values on an arbitrary dense set: right-continuity says nothing at a point
isolated from the right, such as a top element or a point with a successor. `TauCeti.denseSet ι`
is a countable dense set which contains all the points isolated from the right or from the left;
on `ℕ` it is all of `ℕ`, and on `[0, 1]` it contains `1`. Two right-continuous functions which
agree on it agree everywhere, a right-continuous function which is monotone on it is monotone,
and the supremum of a right-continuous function over the times before some `s : WithTop ι` is its
supremum over the times of `denseSet ι` before `s`. Monotone functions converging on such a dense
set converge, in the sense of `limsup` and `liminf`, at the continuity points of the limit.

If `ι` has a least element, `TauCeti.denseFinset ι n` is the set of the first `n` points of an
enumeration of `denseSet ι`, and `TauCeti.mesh ι n` adds the least and greatest elements to it
when `ι` is bounded. Rounding up to finite sets `D n` which eventually contain every point of
`denseSet ι` converges: `(D n).ceil t → t`. This is how a stopping time on such an index is
approximated by stopping times with finite range.

## Main definitions

* `TauCeti.denseSet ι`: a countable dense set containing the points isolated from the right or
  the left.
* `TauCeti.denseFinset ι n`, `TauCeti.mesh ι n`: finite sets increasing to `denseSet ι`.

## Main statements

* `Dense.eq_of_isRightContinuous`, `Dense.monotone_of_isRightContinuous`: right-continuous
  functions are determined by their values on a dense set containing the points isolated from the
  right.
* `TauCeti.limsup_le_of_eventually_monotone_of_tendsto_on_dense`,
  `TauCeti.leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense`: if monotone functions
  `F i` converge to `f` on a dense set, then `limsup F i a ≤ f a` if `f` is right-continuous at
  `a`, and `f.leftLim a ≤ liminf F i a`.
* `Finset.tendsto_ceil`, `Finset.tendsto_untopA_ceil`: convergence of the ceilings in finite sets
  increasing to `denseSet ι`.
* `TauCeti.iSup_coe_lt_eq_iSup_denseSet`: the supremum of a right-continuous function before `s`
  is its supremum over the times of `denseSet ι` before `s`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne, declarations
`denseCountable`, `denseSet` and their API, `exists_mem_denseSet_Ico`, `exists_mem_denseSet_Ioc`,
`exists_mem_denseSet_coe_Ico`, `Dense.comap_val_nhdsWithin_Ioi_neBot`,
`Dense.exists_mem_of_mem_nhdsGT`, `Dense.comap_val_nhdsWithin_Iio_neBot`,
`Dense.eq_of_isRightContinuous`, `Dense.monotone_of_isRightContinuous`,
`eq_of_forall_mem_denseSet`, `limsup_le_of_eventually_monotone_of_tendsto_on_dense` and its three
variants, `denseFinset`, `mesh` and their API, `Finset.tendsto_ceil`, `Finset.tendsto_untopA_ceil`,
`iSup_coe_lt_eq_iSup_denseSet`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- A countable dense subset of a second-countable topological space, chosen once and for all. -/
noncomputable def denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    Set T :=
  (TopologicalSpace.exists_countable_dense T).choose

lemma dense_denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.2

lemma countable_denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.1

/-- The countable dense set `denseCountable ι`, with the points that are isolated from the right or
from the left. Those points are not limits of other points from the corresponding side, hence the
values of a right-continuous (or left-continuous) function at these times are not controlled by its
values on a set which is merely dense. If `ι` is densely ordered, the only such points are its least
and greatest elements, if any. -/
noncomputable def denseSet (ι : Type*) [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : Set ι :=
  denseCountable ι ∪ {t | 𝓝[>] t = ⊥} ∪ {t | 𝓝[<] t = ⊥}

lemma denseSet_countable (ι : Type*) [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] : (denseSet ι).Countable :=
  ((countable_denseCountable ι).union countable_setOfPred_isolated_right).union
    countable_setOfPred_isolated_left

lemma denseSet_dense (ι : Type*) [Preorder ι] [TopologicalSpace ι] [SecondCountableTopology ι] :
    Dense (denseSet ι) :=
  (dense_denseCountable ι).mono fun _ h ↦ .inl (.inl h)

/-- The points that are isolated from the right belong to the dense set. -/
lemma mem_denseSet_of_nhdsGT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] {t : ι} (ht : 𝓝[>] t = ⊥) : t ∈ denseSet ι :=
  .inl (.inr ht)

/-- The points that are isolated from the left belong to the dense set. -/
lemma mem_denseSet_of_nhdsLT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] {t : ι} (ht : 𝓝[<] t = ⊥) : t ∈ denseSet ι :=
  .inr ht

lemma bot_mem_denseSet (ι : Type*) [Preorder ι] [OrderBot ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : ⊥ ∈ denseSet ι :=
  mem_denseSet_of_nhdsLT_eq_bot (by rw [isMin_bot.Iio_eq, nhdsWithin_empty])

lemma top_mem_denseSet (ι : Type*) [Preorder ι] [OrderTop ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : ⊤ ∈ denseSet ι :=
  mem_denseSet_of_nhdsGT_eq_bot (by rw [isMax_top.Ioi_eq, nhdsWithin_empty])

/-- On `ℕ`, every point is isolated, so the dense set is everything. -/
@[simp]
lemma denseSet_nat : denseSet ℕ = univ :=
  eq_univ_of_forall fun n ↦
    mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨n + 1, Order.covBy_add_one n⟩))

/-! ### Points of the dense set in an interval -/

section Interval

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- Between two times `a < b` there is a point `d` of the dense set with `a ≤ d < b`: a point of
the open interval `(a, b)` if that interval is nonempty, and `a` itself otherwise since `a` is
then isolated from the right. -/
lemma exists_mem_denseSet_Ico {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ d < b := by
  by_cases h : (Ioo a b).Nonempty
  · obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h
    exact ⟨d, hd_mem, hd.1.le, hd.2⟩
  · exact ⟨a, mem_denseSet_of_nhdsGT_eq_bot
      (nhdsGT_eq_bot_iff.2 (.inr ⟨b, hab, fun c hac hcb ↦ h ⟨c, hac, hcb⟩⟩)), le_rfl, hab⟩

/-- Between two times `a < b` there is a point `d` of the dense set with `a < d ≤ b`: a point of
the open interval `(a, b)` if that interval is nonempty, and `b` itself otherwise since `b` is
then isolated from the left. -/
lemma exists_mem_denseSet_Ioc {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a < d ∧ d ≤ b := by
  by_cases h : (Ioo a b).Nonempty
  · obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h
    exact ⟨d, hd_mem, hd.1, hd.2.le⟩
  · exact ⟨b, mem_denseSet_of_nhdsLT_eq_bot
      (nhdsLT_eq_bot_iff.2 (.inr ⟨a, hab, fun c hac hcb ↦ h ⟨c, hac, hcb⟩⟩)), hab, le_rfl⟩

/-- For `a < b` in `WithTop ι`, there is a point `d` of the dense set of `ι` with `a ≤ d < b`. -/
lemma exists_mem_denseSet_coe_Ico {a b : WithTop ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ (d : WithTop ι) < b := by
  lift a to ι using hab.ne_top
  cases b with
  | top =>
    by_cases ha : IsMax a
    · exact ⟨a, mem_denseSet_of_nhdsGT_eq_bot (by rw [ha.Ioi_eq, nhdsWithin_empty]), le_rfl,
        WithTop.coe_lt_top a⟩
    · obtain ⟨b, hab⟩ := not_isMax_iff.mp ha
      obtain ⟨d, hd, had, -⟩ := exists_mem_denseSet_Ico hab
      exact ⟨d, hd, mod_cast had, WithTop.coe_lt_top d⟩
  | coe b =>
    obtain ⟨d, hd, had, hdb⟩ := exists_mem_denseSet_Ico (WithTop.coe_lt_coe.mp hab)
    exact ⟨d, hd, mod_cast had, mod_cast hdb⟩

end Interval

end TauCeti

/-! ### Right-continuous functions on a dense set -/

section RightContinuous

/-- If `D` is a dense set and `a` is not isolated from the right, then the comap of `𝓝[>] a`
under the inclusion `D → α` is nontrivial. -/
lemma Dense.comap_val_nhdsWithin_Ioi_neBot {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} (ha : (𝓝[>] a).NeBot) :
    ((𝓝[>] a).comap ((↑) : D → α)).NeBot := by
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨u, hu, hau, hut⟩ := mem_nhdsWithin.1 ht
  have hmem : u ∩ Ioi a ∈ 𝓝[>] a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hau)) self_mem_nhdsWithin
  obtain ⟨d, hd⟩ := hD.inter_open_nonempty (u ∩ Ioi a) (hu.inter isOpen_Ioi)
    (ha.nonempty_of_mem hmem)
  exact ⟨⟨d, hd.2⟩, hut hd.1⟩

/-- A neighbourhood of `a` at its right, when `a` is not isolated from the right, contains points
of a dense set strictly above `a`. -/
lemma Dense.exists_mem_of_mem_nhdsGT {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} [ha : (𝓝[>] a).NeBot] {S : Set α}
    (hS : S ∈ 𝓝[>] a) :
    ∃ d ∈ D, d ∈ S ∧ a < d := by
  obtain ⟨d, hdS, hda⟩ := (hD.comap_val_nhdsWithin_Ioi_neBot ha).nonempty_of_mem
    (preimage_mem_comap (inter_mem hS self_mem_nhdsWithin))
  exact ⟨d, d.property, hdS, hda⟩

/-- This is the dual of `Dense.comap_val_nhdsWithin_Ioi_neBot`. -/
lemma Dense.comap_val_nhdsWithin_Iio_neBot {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} (ha : (𝓝[<] a).NeBot) :
    ((𝓝[<] a).comap ((↑) : D → α)).NeBot :=
  hD.comap_val_nhdsWithin_Ioi_neBot (α := αᵒᵈ) ha

/-- This is the dual of `Dense.exists_mem_of_mem_nhdsGT`. -/
lemma Dense.exists_mem_of_mem_nhdsLT {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} [(𝓝[<] a).NeBot] {S : Set α}
    (hS : S ∈ 𝓝[<] a) :
    ∃ d ∈ D, d ∈ S ∧ d < a := by
  obtain ⟨d, hdS, hda⟩ := (hD.comap_val_nhdsWithin_Iio_neBot ‹_›).nonempty_of_mem
    (preimage_mem_comap (inter_mem hS self_mem_nhdsWithin))
  exact ⟨d, d.property, hdS, hda⟩

/-- Two right-continuous functions which agree on a dense set containing the points isolated on
their right (for example `⊤`) are equal. Right-continuity gives no information at those points. -/
lemma Dense.eq_of_isRightContinuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [T2Space β] {f g : α → β} {D : Set α} (hD : Dense D)
    (hD_iso : ∀ a, 𝓝[>] a = ⊥ → a ∈ D) (h : ∀ d ∈ D, f d = g d)
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) :
    f = g := by
  ext a
  rcases eq_or_neBot (𝓝[>] a) with ha | ha
  · exact h a (hD_iso a ha)
  · have : (comap ((↑) : D → α) (𝓝[>] a)).NeBot := hD.comap_val_nhdsWithin_Ioi_neBot ha
    have hf' := (hf a).tendsto.comp (tendsto_comap (f := ((↑) : D → α)))
    have hg' := (hg a).tendsto.comp (tendsto_comap (f := ((↑) : D → α)))
    exact tendsto_nhds_unique hf' (hg'.congr fun d ↦ (h d d.property).symm)

/-- If `f` is right continuous and is monotone on a dense set `D` which contains the points that
are isolated from the right, then `f` is monotone. The assumption on `D` is necessary since
right-continuity gives no information at the points that are isolated from the right, for example
at a top element. -/
lemma Dense.monotone_of_isRightContinuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [Preorder β] [OrderClosedTopology β] {f : α → β}
    {D : Set α} (hD : Dense D) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hm : Monotone (f ∘ (↑) : D → β)) (hf : IsRightContinuous f) :
    Monotone f := by
  -- we first compare `f a` to the values of `f` at the points of `D` after `a`
  have key {a d : α} (hd : d ∈ D) (had : a < d) : f a ≤ f d := by
    by_cases ha : 𝓝[>] a = ⊥
    · exact hm (a := ⟨a, hiso a ha⟩) (b := ⟨d, hd⟩) had.le
    · have := hD.comap_val_nhdsWithin_Ioi_neBot ⟨ha⟩
      refine le_of_tendsto (Tendsto.comp (hf a) (tendsto_comap (f := ((↑) : D → α)))) ?_
      rw [eventually_comap]
      filter_upwards [Ioo_mem_nhdsGT had] with z hz x rfl
      exact hm (a := x) (b := ⟨d, hd⟩) hz.2.le
  refine monotone_iff_forall_lt.2 fun a b hab => ?_
  by_cases hb : 𝓝[>] b = ⊥
  · exact key (hiso b hb) hab
  · have := hD.comap_val_nhdsWithin_Ioi_neBot ⟨hb⟩
    refine ge_of_tendsto (Tendsto.comp (hf b) (tendsto_comap (f := ((↑) : D → α)))) ?_
    rw [eventually_comap]
    filter_upwards [self_mem_nhdsWithin] with z hz x rfl
    exact key x.property (hab.trans hz)

end RightContinuous

namespace TauCeti

section RightContinuous

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- **Two right-continuous functions which agree on the dense set `denseSet ι` agree.** -/
lemma eq_of_forall_mem_denseSet {M : Type*} [TopologicalSpace M] [T2Space M] {f g : ι → M}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) (h : ∀ d ∈ denseSet ι, f d = g d)
    (t : ι) :
    f t = g t :=
  congrFun ((denseSet_dense ι).eq_of_isRightContinuous (fun _ ↦ mem_denseSet_of_nhdsGT_eq_bot) h
    hf hg) t

/-- **A right-continuous function which is monotone on `denseSet ι` is monotone.** -/
lemma monotone_of_monotoneOn_denseSet {β : Type*} [TopologicalSpace β] [Preorder β]
    [OrderClosedTopology β] {f : ι → β} (hf : IsRightContinuous f)
    (hm : MonotoneOn f (denseSet ι)) :
    Monotone f :=
  (denseSet_dense ι).monotone_of_isRightContinuous (fun _ ↦ mem_denseSet_of_nhdsGT_eq_bot)
    (fun a b hab ↦ hm a.property b.property hab) hf

/-- For a right-continuous function `f`, the supremum of `f` over the times `t < s` is its
supremum over the times `t < s` of the countable set `denseSet ι`. -/
lemma iSup_coe_lt_eq_iSup_denseSet {β : Type*} [CompleteLattice β] [TopologicalSpace β]
    [ClosedIicTopology β] {f : ι → β} (hf : IsRightContinuous f) (s : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < s), f t =
      ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < s), f t := by
  refine le_antisymm (iSup₂_le fun t hts ↦ ?_) (iSup_mono fun t ↦ iSup_le fun _ ↦ le_rfl)
  rcases eq_or_neBot (𝓝[>] t) with h | h
  · exact le_iSup₂_of_le t (mem_denseSet_of_nhdsGT_eq_bot h) (le_iSup_of_le hts le_rfl)
  -- `f t` is the limit of `f` along the points of `denseSet ι` in `(t, s)`
  obtain ⟨w, htw, hws⟩ : ∃ w, t < w ∧ (w : WithTop ι) ≤ s := by
    cases s with
    | top =>
      obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
      exact ⟨w, hw, le_top⟩
    | coe s => exact ⟨s, WithTop.coe_lt_coe.1 hts, le_rfl⟩
  have hne : (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s}).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU ↦ ?_
    obtain ⟨d, hd, hdU, -⟩ :=
      (denseSet_dense ι).exists_mem_of_mem_nhdsGT (inter_mem hU (Ioo_mem_nhdsGT htw))
    exact ⟨d, hdU.1, hd, (WithTop.coe_lt_coe.2 hdU.2.2).trans_le hws⟩
  have h_tendsto : Tendsto f (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s})
      (𝓝 (f t)) := (hf t).mono_left inf_le_left
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
  exact le_iSup₂_of_le u hu.1 (le_iSup_of_le hu.2 le_rfl)

end RightContinuous

/-! ### Limits of monotone functions converging on a dense set -/

section MonotoneLim

variable {ι α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
  [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β}

/-- Convergence on a dense set of a collection of monotone functions controls the `limsup` at a
point `a` where `f` is right continuous. The dense set has to contain the points that are isolated
from the right, at which right-continuity gives no information. We prove this under the assumption
that `α` has a bottom element which belongs to the dense set, because otherwise `limsup` may have a
junk value which breaks the inequality. -/
lemma limsup_le_of_eventually_monotone_of_tendsto_on_dense [OrderBot α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hbot : ⊥ ∈ D) {a : α} (hfa : ContinuousWithinAt f (Set.Ioi a) a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    limsup (F · a) l ≤ f a := by
  by_cases ha : 𝓝[>] a = ⊥
  · rw [(hlim a (hiso a ha)).limsup_eq]
  have : (comap ((↑) : D → α) (𝓝[>] a)).NeBot := hD.comap_val_nhdsWithin_Ioi_neBot ⟨ha⟩
  -- the values `F i a` are eventually bounded below, by a lower bound of the `F i ⊥`
  obtain ⟨b, hb⟩ := (hlim ⊥ hbot).isBoundedUnder_ge
  have hcobdd : IsCoboundedUnder (· ≤ ·) l (F · a) := by
    refine isCoboundedUnder_le_of_eventually_le l (x := b) ?_
    filter_upwards [hb, hF] with i hi hFi using hi.trans (hFi bot_le)
  refine (isClosed_Ici (a := limsup (F · a) l)).mem_of_tendsto (Tendsto.comp hfa
    (tendsto_comap (f := ((↑) : D → α)))) ?_
  rw [eventually_comap, eventually_nhdsWithin_iff]
  filter_upwards with z hz d rfl
  simp only [Function.comp_apply, Set.mem_Ici, ← (hlim d d.property).limsup_eq]
  refine limsup_le_limsup ?_ hcobdd (hlim d d.property).isBoundedUnder_le
  filter_upwards [hF] with i hi using hi hz.le

/-- This is the dual of `limsup_le_of_eventually_monotone_of_tendsto_on_dense`. -/
lemma le_liminf_of_eventually_monotone_of_tendsto_on_dense [OrderTop α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D)
    (htop : ⊤ ∈ D) {a : α} (hfa : ContinuousWithinAt f (Set.Iio a) a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f a ≤ liminf (F · a) l :=
  limsup_le_of_eventually_monotone_of_tendsto_on_dense (α := αᵒᵈ) (β := βᵒᵈ) (D := D)
    (F := fun i t ↦ F i (OrderDual.ofDual t))
    (hF.mono fun _ h ↦ h.dual) hD hiso htop hfa hlim

/-- We combine `limsup_le_of_eventually_monotone_of_tendsto_on_dense` and
`le_liminf_of_eventually_monotone_of_tendsto_on_dense` to prove that `F · a` converges to `f a`
if `f` is continuous at `a`. -/
lemma tendsto_of_eventually_monotone_of_tendsto_on_dense [BoundedOrder α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso_right : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hiso_left : ∀ t, 𝓝[<] t = ⊥ → t ∈ D) (htop : ⊤ ∈ D) (hbot : ⊥ ∈ D) {a : α}
    (hfa : ContinuousAt f a) (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    Tendsto (F · a) l (𝓝 (f a)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ ?_ ?_
  · exact le_liminf_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_left htop
      hfa.continuousWithinAt hlim
  · exact limsup_le_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_right hbot
      hfa.continuousWithinAt hlim
  · refine (hlim ⊤ htop).isBoundedUnder_le.mono_le ?_
    filter_upwards [hF] with i hi using hi le_top
  · refine (hlim ⊥ hbot).isBoundedUnder_ge.mono_ge ?_
    filter_upwards [hF] with i hi using hi bot_le

/-- A variant of `le_liminf_of_eventually_monotone_of_tendsto_on_dense` in which `f` is only
assumed to have a left limit at `a`: that left limit is at most the `liminf` of `F · a`. At a point
`a` which is isolated from the left, `f.leftLim a = f a` and the inequality follows from the
convergence at `a`, which belongs to `D`. -/
lemma leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense [OrderTop α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D)
    (htop : ⊤ ∈ D) {a : α} (hfa : ∃ c, Tendsto f (𝓝[<] a) (𝓝 c))
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f.leftLim a ≤ liminf (F · a) l := by
  by_cases ha : 𝓝[<] a = ⊥
  · rw [(hlim a (hiso a ha)).liminf_eq, leftLim_eq_of_eq_bot f ha]
  have : (comap ((↑) : D → α) (𝓝[<] a)).NeBot := hD.comap_val_nhdsWithin_Iio_neBot ⟨ha⟩
  -- the values `F i a` are eventually bounded above, by an upper bound of the `F i ⊤`
  obtain ⟨b, hb⟩ := (hlim ⊤ htop).isBoundedUnder_le
  have hcobdd : IsCoboundedUnder (· ≥ ·) l (F · a) := by
    refine isCoboundedUnder_ge_of_eventually_le l (x := b) ?_
    filter_upwards [hb, hF] with i hi hFi using (hFi le_top).trans hi
  refine (isClosed_Iic (a := liminf (F · a) l)).mem_of_tendsto
    (Tendsto.comp (tendsto_leftLim_of_tendsto hfa)
      (tendsto_comap (f := ((↑) : D → α)))) ?_
  rw [eventually_comap, eventually_nhdsWithin_iff]
  filter_upwards with z hz d rfl
  simp only [Function.comp_apply, Set.mem_Iic, ← (hlim d d.property).liminf_eq]
  refine liminf_le_liminf ?_ (hlim d d.property).isBoundedUnder_ge hcobdd
  filter_upwards [hF] with i hi using hi hz.le

end MonotoneLim

/-! ### Finite sets increasing to the dense set -/

section DenseFinset

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

variable (ι) in
/-- The finite set of the first `n` elements of an enumeration of the countable dense set
`denseSet ι`. -/
noncomputable def denseFinset (n : ℕ) : Finset ι :=
  (Finset.range n).image (enumerateCountable (denseSet_countable ι) ⊥)

lemma denseFinset_subset_denseSet (n : ℕ) : ↑(denseFinset ι n) ⊆ denseSet ι := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
  exact enumerateCountable_mem _ (bot_mem_denseSet ι) k

variable (ι) in
lemma denseFinset_mono : Monotone (denseFinset ι) :=
  fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)

/-- A point of `denseSet ι` belongs to the sets `denseFinset ι n` of large enough index. -/
lemma eventually_mem_denseFinset {d : ι} (hd : d ∈ denseSet ι) :
    ∀ᶠ n in atTop, d ∈ denseFinset ι n := by
  obtain ⟨k, hk⟩ := mem_range.mp (subset_range_enumerate (denseSet_countable ι) ⊥ hd)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩

variable [OrderTop ι]

variable (ι) in
/-- The `n`-th finite mesh: the set `denseFinset ι n`, with the endpoints `⊥` and `⊤`. -/
noncomputable def mesh (n : ℕ) : Finset ι :=
  insert ⊥ (insert ⊤ (denseFinset ι n))

variable (ι) in
lemma bot_mem_mesh (n : ℕ) : (⊥ : ι) ∈ mesh ι n := Finset.mem_insert_self _ _

variable (ι) in
lemma top_mem_mesh (n : ℕ) : (⊤ : ι) ∈ mesh ι n :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma mesh_subset_denseSet (n : ℕ) : ↑(mesh ι n) ⊆ denseSet ι := by
  simp only [mesh, Finset.coe_insert, insert_subset_iff]
  exact ⟨bot_mem_denseSet ι, top_mem_denseSet ι, denseFinset_subset_denseSet n⟩

variable (ι) in
/-- The meshes are increasing. -/
lemma mesh_mono : Monotone (mesh ι) := fun _ _ hmn ↦
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (denseFinset_mono ι hmn))

/-- A point of `denseSet ι` belongs to the meshes `mesh ι n` of large enough index. -/
lemma eventually_mem_mesh {d : ι} (hd : d ∈ denseSet ι) : ∀ᶠ n in atTop, d ∈ mesh ι n :=
  (eventually_mem_denseFinset hd).mono fun _ hn ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hn)

end DenseFinset

end TauCeti

/-! ### Convergence of the ceilings in finite sets increasing to the dense set -/

namespace Finset

variable {ι α : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {l : Filter α} {D : α → Finset ι}

open TauCeti

/-- If every point of `denseSet ι` eventually belongs to `D n`, the ceilings of `t` in the finite
sets `D n` converge to `t`. -/
lemma tendsto_ceil (hD : ∀ d ∈ denseSet ι, ∀ᶠ n in l, d ∈ D n) (t : WithTop ι) :
    Tendsto (fun n ↦ (D n).ceil t) l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (le_ceil _ t), fun b hb ↦ ?_⟩
  obtain ⟨d, hd, htd, hdb⟩ := exists_mem_denseSet_coe_Ico hb
  filter_upwards [hD d hd] with n hn using (ceil_le hn htd).trans_lt hdb

/-- If every point of `denseSet ι` eventually belongs to `D n`, the ceilings of `t : ι` in the
finite sets `D n` converge to `t` from the right. -/
lemma tendsto_untopA_ceil [Nonempty ι] (hD : ∀ d ∈ denseSet ι, ∀ᶠ n in l, d ∈ D n) (t : ι) :
    Tendsto (fun n ↦ ((D n).ceil t).untopA) l (𝓝[≥] t) := by
  obtain ⟨d, hd, htd, -⟩ := exists_mem_denseSet_coe_Ico (WithTop.coe_lt_top t)
  refine tendsto_nhdsWithin_iff.2
    ⟨(WithTop.tendsto_untopA WithTop.coe_ne_top).comp (tendsto_ceil hD t), ?_⟩
  filter_upwards [hD d hd] with n hn using le_untopA_ceil hn (WithTop.coe_le_coe.1 htd)

end Finset
