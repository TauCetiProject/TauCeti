/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.WithTop
public import TauCeti.Data.Finset.Ceil
public import TauCeti.Topology.Bases
import TauCeti.Topology.Closure
import TauCeti.Topology.Order.LeftRight

/-!
# A countable dense set of times and its finite meshes

On a second-countable linear order `ι` with the order topology, a right-continuous function is
not determined by its values on an arbitrary dense set: right-continuity says nothing at a point
isolated from the right, such as a top element or a point with a successor. `TauCeti.denseSet ι`
is a countable dense set which contains all the points isolated from the right or from the left;
on `ℕ` it is all of `ℕ`, and on `[0, 1]` it contains `1`. Two right-continuous functions which
agree on it agree everywhere, a right-continuous function which is monotone on it is monotone,
and the supremum of a right-continuous function over the times before some `s : WithTop ι` is its
supremum over the times of `denseSet ι` before `s`.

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

* `IsRightContinuous.eq_of_forall_mem_denseSet`,
  `IsRightContinuous.monotone_of_monotoneOn_denseSet`: right-continuous functions are determined
  by their values on `denseSet ι`, and are monotone if they are monotone on it.
* `Finset.tendsto_ceil`, `Finset.tendsto_untopA_ceil`: convergence of the ceilings in finite sets
  increasing to `denseSet ι`.
* `IsRightContinuous.iSup_coe_lt_eq_iSup_denseSet`: the supremum of a right-continuous function
  before `s` is its supremum over the times of `denseSet ι` before `s`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne, declarations
`denseSet` and its API, `exists_mem_denseSet_Ico`, `exists_mem_denseSet_Ioc`,
`exists_mem_denseSet_coe_Ico`, `eq_of_forall_mem_denseSet`, `denseFinset`, `mesh` and their API,
`Finset.tendsto_ceil`, `Finset.tendsto_untopA_ceil`, `iSup_coe_lt_eq_iSup_denseSet`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace TauCeti

/-- The countable dense set `denseCountable ι`, with the points that are isolated from the right or
from the left. Those points are not limits of other points from the corresponding side, hence the
values of a right-continuous (or left-continuous) function at these times are not controlled by its
values on a set which is merely dense. If `ι` is densely ordered, the only such points are its least
and greatest elements, if any. -/
noncomputable def denseSet (ι : Type*) [Preorder ι] [TopologicalSpace ι] [SeparableSpace ι] :
    Set ι :=
  denseCountable ι ∪ {t | 𝓝[>] t = ⊥} ∪ {t | 𝓝[<] t = ⊥}

lemma mem_denseSet_iff {ι : Type*} [Preorder ι] [TopologicalSpace ι] [SeparableSpace ι] {t : ι} :
    t ∈ denseSet ι ↔ t ∈ denseCountable ι ∨ 𝓝[>] t = ⊥ ∨ 𝓝[<] t = ⊥ := by
  simp only [denseSet, mem_union, mem_ofPred_eq, or_assoc]

lemma denseSet_countable (ι : Type*) [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] : (denseSet ι).Countable :=
  ((countable_denseCountable ι).union countable_setOfPred_isolated_right).union
    countable_setOfPred_isolated_left

lemma denseSet_dense (ι : Type*) [Preorder ι] [TopologicalSpace ι] [SeparableSpace ι] :
    Dense (denseSet ι) :=
  (dense_denseCountable ι).mono fun _ h ↦ .inl (.inl h)

/-- The points that are isolated from the right belong to the dense set. -/
lemma mem_denseSet_of_nhdsGT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SeparableSpace ι] {t : ι} (ht : 𝓝[>] t = ⊥) : t ∈ denseSet ι :=
  .inl (.inr ht)

/-- The points that are isolated from the left belong to the dense set. -/
lemma mem_denseSet_of_nhdsLT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SeparableSpace ι] {t : ι} (ht : 𝓝[<] t = ⊥) : t ∈ denseSet ι :=
  .inr ht

@[simp]
lemma bot_mem_denseSet (ι : Type*) [Preorder ι] [OrderBot ι] [TopologicalSpace ι]
    [SeparableSpace ι] : ⊥ ∈ denseSet ι :=
  mem_denseSet_of_nhdsLT_eq_bot (by rw [isMin_bot.Iio_eq, nhdsWithin_empty])

@[simp]
lemma top_mem_denseSet (ι : Type*) [Preorder ι] [OrderTop ι] [TopologicalSpace ι]
    [SeparableSpace ι] : ⊤ ∈ denseSet ι :=
  mem_denseSet_of_nhdsGT_eq_bot (by rw [isMax_top.Ioi_eq, nhdsWithin_empty])

/-- On `ℕ`, every point is isolated, so the dense set is everything. -/
@[simp]
lemma denseSet_nat : denseSet ℕ = univ :=
  eq_univ_of_forall fun n ↦
    mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨n + 1, Order.covBy_add_one n⟩))

/-! ### Points of the dense set in an interval -/

section Interval

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SeparableSpace ι]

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

/-! ### Right-continuous functions on the dense set -/

namespace IsRightContinuous

open TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SeparableSpace ι]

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
  have hne : (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s}).NeBot :=
    frequently_mem_iff_neBot.1 <|
      (((denseSet_dense ι).frequently_mem_nhdsWithin isOpen_Ioi).and_eventually
        (Ioo_mem_nhdsGT htw)).mono fun u hu ↦ ⟨hu.1, (WithTop.coe_lt_coe.2 hu.2.2).trans_le hws⟩
  have h_tendsto : Tendsto f (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s})
      (𝓝 (f t)) := (hf t).mono_left inf_le_left
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
  exact le_iSup₂_of_le u hu.1 (le_iSup_of_le hu.2 le_rfl)

end IsRightContinuous

namespace TauCeti

/-! ### Finite sets increasing to the dense set -/

section DenseFinset

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

variable (ι) in
/-- The finite set of the first `n` elements of an enumeration of the countable dense set
`denseSet ι`. -/
noncomputable def denseFinset (n : ℕ) : Finset ι :=
  (Finset.range n).image (enumerateCountable (denseSet_countable ι) ⊥)

lemma mem_denseFinset_iff {n : ℕ} {t : ι} :
    t ∈ denseFinset ι n ↔ ∃ k < n, enumerateCountable (denseSet_countable ι) ⊥ k = t := by
  simp [denseFinset]

lemma denseFinset_subset_denseSet (n : ℕ) : ↑(denseFinset ι n) ⊆ denseSet ι := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := mem_denseFinset_iff.1 ht
  exact enumerateCountable_mem _ (bot_mem_denseSet ι) k

variable (ι) in
lemma denseFinset_mono : Monotone (denseFinset ι) :=
  fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)

/-- A point of `denseSet ι` belongs to the sets `denseFinset ι n` of large enough index. -/
lemma eventually_mem_denseFinset {d : ι} (hd : d ∈ denseSet ι) :
    ∀ᶠ n in atTop, d ∈ denseFinset ι n := by
  obtain ⟨k, hk⟩ := mem_range.mp (subset_range_enumerate (denseSet_countable ι) ⊥ hd)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact mem_denseFinset_iff.2 ⟨k, hn, hk⟩

variable [OrderTop ι]

variable (ι) in
/-- The `n`-th finite mesh: the set `denseFinset ι n`, with the endpoints `⊥` and `⊤`. -/
noncomputable def mesh (n : ℕ) : Finset ι :=
  insert ⊥ (insert ⊤ (denseFinset ι n))

@[simp]
lemma mem_mesh_iff {n : ℕ} {t : ι} : t ∈ mesh ι n ↔ t = ⊥ ∨ t = ⊤ ∨ t ∈ denseFinset ι n := by
  simp only [mesh, Finset.mem_insert]

variable (ι) in
lemma bot_mem_mesh (n : ℕ) : (⊥ : ι) ∈ mesh ι n := mem_mesh_iff.2 (.inl rfl)

variable (ι) in
lemma top_mem_mesh (n : ℕ) : (⊤ : ι) ∈ mesh ι n := mem_mesh_iff.2 (.inr (.inl rfl))

lemma mesh_subset_denseSet (n : ℕ) : ↑(mesh ι n) ⊆ denseSet ι := by
  simp only [mesh, Finset.coe_insert, insert_subset_iff]
  exact ⟨bot_mem_denseSet ι, top_mem_denseSet ι, denseFinset_subset_denseSet n⟩

variable (ι) in
/-- The meshes are increasing. -/
lemma mesh_mono : Monotone (mesh ι) := fun _ _ hmn ↦
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (denseFinset_mono ι hmn))

/-- A point of `denseSet ι` belongs to the meshes `mesh ι n` of large enough index. -/
lemma eventually_mem_mesh {d : ι} (hd : d ∈ denseSet ι) : ∀ᶠ n in atTop, d ∈ mesh ι n :=
  (eventually_mem_denseFinset hd).mono fun _ hn ↦ mem_mesh_iff.2 (.inr (.inr hn))

end DenseFinset

end TauCeti

/-! ### Convergence of the ceilings in finite sets increasing to the dense set -/

namespace Finset

variable {ι α : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SeparableSpace ι]
  {l : Filter α} {D : α → Finset ι}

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
