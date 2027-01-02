/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.WithTop
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Topology.Order.Basic
import Mathlib.Order.SuccPred.Limit
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sequences announcing a point from strictly below

A sequence `u` in an order with a least element *announces* a point `t` if it is nondecreasing, lies
below `t`, strictly below if `t` is not the least element, and eventually reaches every `v < t`,
i.e. `v ≤ u n` for large `n` (`TauCeti.Announces`). This is the pointwise notion behind the
announcing sequences of the general theory of processes, where `t` is the value in `WithTop ι` of a
random time.

In a linear order with the order topology, if `t` covers no other point, as at every point of a
densely ordered space, then announcing `t` amounts to being nondecreasing and converging to `t`,
strictly from below if `⊥ < t` (`TauCeti.announces_iff_tendsto`). The order-theoretic definition
also makes sense at points isolated from the left: if `t` covers `a`, the constant sequence `a`
announces `t` (`CovBy.announces_const`), although it does not converge to `t`. Announcing sequences
compute left values. If `t` has a predecessor `a`, a function evaluated along an announcing sequence
of `t` is eventually equal to its value at `a` (`TauCeti.Announces.eventually_eq_of_covBy`). If
`t ≠ ⊥` has no predecessor, an announcing sequence converges to `t` from strictly below
(`TauCeti.Announces.tendsto_nhdsLT`), so a function which has a left limit at `t` converges to it
along the sequence.

## Main definitions

* `TauCeti.Announces u t`: the sequence `u` announces the point `t`.

## Main statements

* `TauCeti.Announces.le_iff`: in a linear order, if `u` announces `t`, then `t ≤ s` iff `t = ⊥` or
  `u n < s` for all `n`.
* `TauCeti.Announces.isLUB`: in a meet-semilattice, a point which covers no other point is the least
  upper bound of any sequence announcing it.
* `TauCeti.Announces.tendsto`: in a linear order with the order topology, a point which covers no
  other point is the limit of any sequence announcing it.
* `TauCeti.Announces.inf`, `TauCeti.Announces.sup`: in a linear order, minima and maxima of
  announcing sequences announce the minimum and the maximum.
* `TauCeti.Announces.ite_lt_sup`: in a linear order, switching from an announcing sequence of `s` to
  one of `t ≥ s`, when the first reaches a level `a < s`, gives an announcing sequence of `t`.
* `TauCeti.announces_of_isLUB`: in a linear order, if `u i` announces `t i` for every `i : ℕ`, the
  diagonal maxima `n ↦ max_{i ≤ n} u i n` announce the least upper bound of the `t i`.
* `TauCeti.exists_announces`: in a linear order with the order topology and a least element, every
  point with a countable neighborhood basis is announced by some sequence.
* `TauCeti.announces_min_sub_one`: on `WithTop ℕ`, the sequence `n ↦ min (t - 1) n` announces `t`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §2.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {α : Type*}

/-- The sequence `u` *announces* the point `t`: it is nondecreasing, bounded above by `t`, strictly
below `t` unless `t` is the least element, and it eventually reaches every `v < t`, i.e. `v ≤ u n`
for large `n`. Neither convergence to `t` nor a topology is involved: if `t` covers `a`, the
constant sequence `a` announces `t`. -/
structure Announces [Preorder α] [OrderBot α] (u : ℕ → α) (t : α) : Prop where
  /-- An announcing sequence is nondecreasing. -/
  monotone : Monotone u
  /-- An announcing sequence stays below the announced point. -/
  le : ∀ n, u n ≤ t
  /-- An announcing sequence stays strictly below an announced point `t` with `⊥ < t`. -/
  lt : ⊥ < t → ∀ n, u n < t
  /-- An announcing sequence reaches every point strictly below the announced one. -/
  exists_le : ∀ v < t, ∃ n, v ≤ u n

section Preorder

variable [Preorder α] [OrderBot α] {u : ℕ → α} {t v : α}

/-- An announcing sequence of `t` eventually reaches every `v < t`. -/
theorem Announces.eventually_le (h : Announces u t) (hv : v < t) : ∀ᶠ n in atTop, v ≤ u n := by
  obtain ⟨n, hn⟩ := h.exists_le v hv
  filter_upwards [eventually_ge_atTop n] with m hm using hn.trans (h.monotone hm)

/-- The constant sequence `⊥` announces `⊥`. -/
theorem announces_bot : Announces (fun _ ↦ (⊥ : α)) ⊥ :=
  ⟨monotone_const, fun _ ↦ le_rfl, fun h ↦ (lt_irrefl _ h).elim, fun _ hv ↦ ⟨0, hv.le⟩⟩

end Preorder

/-- The only sequence announcing `⊥` is the constant sequence `⊥`. -/
@[simp]
theorem announces_bot_iff [PartialOrder α] [OrderBot α] {u : ℕ → α} :
    Announces u ⊥ ↔ ∀ n, u n = ⊥ :=
  ⟨fun h n ↦ le_bot_iff.1 (h.le n), fun h ↦ funext h ▸ announces_bot⟩

/-- A point which covers no other point is the least upper bound of any sequence announcing it. -/
theorem Announces.isLUB [SemilatticeInf α] [OrderBot α] {u : ℕ → α} {t : α} (h : Announces u t)
    (hcov : ∀ a, ¬ a ⋖ t) : IsLUB (range u) t := by
  refine ⟨forall_mem_range.2 h.le, fun b hb ↦ by_contra fun hbt ↦ ?_⟩
  have hlt : b ⊓ t < t := inf_le_right.lt_of_ne fun he ↦ hbt (he ▸ inf_le_left)
  obtain ⟨v, hbv, hvt⟩ := (not_covBy_iff hlt).1 (hcov _)
  obtain ⟨n, hn⟩ := h.exists_le v hvt
  exact (le_inf (hn.trans (hb (mem_range_self n))) hvt.le).not_gt hbv

section LinearOrder

variable [LinearOrder α] [OrderBot α] {u v : ℕ → α} {s t a : α}

/-- If `t` covers `a`, the constant sequence `a` announces `t`. For instance, on `ℕ` the constant
sequence `n` announces `n + 1`. -/
theorem _root_.CovBy.announces_const (h : a ⋖ t) : Announces (fun _ ↦ a) t :=
  ⟨monotone_const, fun _ ↦ h.le, fun _ _ ↦ h.lt, fun _ hv ↦ ⟨0, h.le_of_lt hv⟩⟩

namespace Announces

/-- A point announced by `u` lies below `s` iff it is the least element or every `u n` lies strictly
below `s`. -/
theorem le_iff (h : Announces u t) : t ≤ s ↔ t = ⊥ ∨ ∀ n, u n < s := by
  refine ⟨fun hts ↦ (eq_bot_or_bot_lt t).imp_right fun ht n ↦ (h.lt ht n).trans_le hts, ?_⟩
  rintro (rfl | hs)
  · exact bot_le
  · by_contra! hst
    obtain ⟨n, hn⟩ := h.exists_le s hst
    exact (hs n).not_ge hn

/-- The minima of two announcing sequences announce the minimum of the announced points. -/
protected theorem inf (hu : Announces u s) (hv : Announces v t) :
    Announces (fun n ↦ u n ⊓ v n) (s ⊓ t) where
  monotone := hu.monotone.min hv.monotone
  le n := inf_le_inf (hu.le n) (hv.le n)
  lt h n := by
    obtain ⟨hs, ht⟩ := lt_inf_iff.1 h
    exact min_lt_min (hu.lt hs n) (hv.lt ht n)
  exists_le w hw := by
    obtain ⟨hs, ht⟩ := lt_inf_iff.1 hw
    exact ((hu.eventually_le hs).and (hv.eventually_le ht)).exists.imp fun _ h ↦ le_inf h.1 h.2

/-- The maxima of two announcing sequences announce the maximum of the announced points. -/
protected theorem sup (hu : Announces u s) (hv : Announces v t) :
    Announces (fun n ↦ u n ⊔ v n) (s ⊔ t) where
  monotone := hu.monotone.max hv.monotone
  le n := sup_le_sup (hu.le n) (hv.le n)
  lt h n := by
    refine max_lt ?_ ?_
    · rcases eq_bot_or_bot_lt s with hs | hs
      · exact (hu.le n).trans_lt (hs ▸ h)
      · exact (hu.lt hs n).trans_le le_sup_left
    · rcases eq_bot_or_bot_lt t with ht | ht
      · exact (hv.le n).trans_lt (ht ▸ h)
      · exact (hv.lt ht n).trans_le le_sup_right
  exists_le w hw := by
    rcases lt_sup_iff.1 hw with hs | ht
    · exact (hu.exists_le w hs).imp fun _ h ↦ h.trans le_sup_left
    · exact (hv.exists_le w ht).imp fun _ h ↦ h.trans le_sup_right

/-- Raising an announcing sequence of `t` to a level `a < t` gives an announcing sequence of `t`. -/
theorem const_sup (h : Announces u t) (ha : a < t) : Announces (fun n ↦ a ⊔ u n) t where
  monotone := monotone_const.max h.monotone
  le n := sup_le ha.le (h.le n)
  lt ht n := max_lt ha (h.lt ht n)
  exists_le w hw := (h.exists_le w hw).imp fun _ hn ↦ hn.trans le_sup_right

/-- Switching between announcing sequences. Let `u` announce `s` and `v` announce `t ≥ s`, and let
`a < s`. The sequence which follows `u` as long as it is strictly below `a`, and then the maximum of
`u` and `v`, announces `t`. -/
theorem ite_lt_sup (hu : Announces u s) (hv : Announces v t) (hst : s ≤ t) (ha : a < s) :
    Announces (fun n ↦ if u n < a then u n else u n ⊔ v n) t where
  monotone n m hnm := by
    have h := hu.monotone hnm
    dsimp only
    split_ifs with hn hm hm
    · exact h
    · exact h.trans le_sup_left
    · exact (hn (h.trans_lt hm)).elim
    · exact sup_le_sup h (hv.monotone hnm)
  le n := by
    have h := (hu.le n).trans hst
    split_ifs
    exacts [h, sup_le h (hv.le n)]
  lt ht n := by
    have h := (hu.lt (bot_le.trans_lt ha) n).trans_le hst
    split_ifs
    exacts [h, max_lt h (hv.lt ht n)]
  exists_le w hw := by
    obtain ⟨n, hn, hwn⟩ := ((hu.eventually_le ha).and (hv.eventually_le hw)).exists
    exact ⟨n, by simpa [hn.not_gt] using Or.inr hwn⟩

/-- If `t` covers `a`, every announcing sequence of `t` is eventually equal to `a`: the left value
at `t` of a function `f` is then `f a`. -/
theorem eventually_eq_of_covBy (h : Announces u t) (ha : a ⋖ t) : ∀ᶠ n in atTop, u n = a :=
  (h.eventually_le ha.lt).mono fun n hn ↦
    le_antisymm (ha.le_of_lt (h.lt (bot_le.trans_lt ha.lt) n)) hn

variable [TopologicalSpace α] [OrderTopology α]

/-- An announcing sequence of a point `t ≠ ⊥` without predecessor converges to `t` from strictly
below. Hence a function with a left limit at `t` converges to it along the sequence. -/
theorem tendsto_nhdsLT (h : Announces u t) (ht : ⊥ < t) (hcov : ∀ a, ¬ a ⋖ t) :
    Tendsto u atTop (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    .of_forall fun n ↦ h.lt ht n⟩
  · obtain ⟨b, hab, hbt⟩ := (not_covBy_iff ha).1 (hcov a)
    exact (h.eventually_le hbt).mono fun n hn ↦ hab.trans_le hn
  · exact .of_forall fun n ↦ (h.le n).trans_lt ha

/-- An announcing sequence of a point which covers no other point converges to it. -/
theorem tendsto (h : Announces u t) (hcov : ∀ a, ¬ a ⋖ t) : Tendsto u atTop (𝓝 t) := by
  rcases eq_bot_or_bot_lt t with rfl | ht
  · exact tendsto_const_nhds.congr fun n ↦ (announces_bot_iff.1 h n).symm
  · exact (h.tendsto_nhdsLT ht hcov).mono_right nhdsWithin_le_nhds

end Announces

/-- If the sequences `u i` announce `t i` for every `i : ℕ`, the diagonal maxima
`n ↦ max_{i ≤ n} u i n` announce the least upper bound of the `t i`. The pointwise suprema
`⨆ i, u i n` need not: on `WithTop ℕ`, the sequences `u i n = i + n` announce `⊤`, and
`⨆ i, u i n = ⊤` for every `n`. -/
theorem announces_of_isLUB {u : ℕ → ℕ → α} {t : ℕ → α}
    (h : ∀ i, Announces (u i) (t i)) (hs : IsLUB (range t) s) :
    Announces (fun n ↦ (Finset.range (n + 1)).sup fun i ↦ u i n) s where
  monotone n m hnm := Finset.sup_le fun i hi ↦ ((h i).monotone hnm).trans <|
    Finset.le_sup (f := fun i ↦ u i m) (Finset.range_mono (by lia) hi)
  le n := Finset.sup_le fun i _ ↦ ((h i).le n).trans (hs.1 (mem_range_self i))
  lt hpos n := (Finset.sup_lt_iff hpos).2 fun i _ ↦ by
    rcases eq_bot_or_bot_lt (t i) with hi | hi
    · exact ((h i).le n).trans_lt (hi ▸ hpos)
    · exact ((h i).lt hi n).trans_le (hs.1 (mem_range_self i))
  exists_le w hw := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (lt_isLUB_iff hs).1 hw
    obtain ⟨n, hn, hin⟩ := (((h i).eventually_le hi).and (eventually_ge_atTop i)).exists
    exact ⟨n, hn.trans (Finset.le_sup (f := fun i ↦ u i n) (Finset.mem_range.2 (by lia)))⟩

/-- In a linear order with the order topology, a sequence announces a point `t` which covers no
other point iff it is nondecreasing, converges to `t` and is strictly below `t` when `⊥ < t`. The
covering condition cannot be dropped: if `t` covers `a`, the constant sequence `a` announces `t`. -/
theorem announces_iff_tendsto [TopologicalSpace α] [OrderTopology α] (hcov : ∀ a, ¬ a ⋖ t) :
    Announces u t ↔ Monotone u ∧ Tendsto u atTop (𝓝 t) ∧ (⊥ < t → ∀ n, u n < t) := by
  refine ⟨fun h ↦ ⟨h.monotone, h.tendsto hcov, h.lt⟩,
    fun ⟨hmono, hlim, hlt⟩ ↦ ⟨hmono, hmono.ge_of_tendsto hlim, hlt, fun v hv ↦ ?_⟩⟩
  exact ((hlim.eventually_const_lt hv).exists).imp fun _ hn ↦ hn.le

variable (t) in
/-- In a linear order with the order topology and a least element, every point with a countable
neighborhood basis is announced by some sequence. In particular, every point of a first-countable
order is. -/
theorem exists_announces [TopologicalSpace α] [OrderTopology α] [(𝓝 t).IsCountablyGenerated] :
    ∃ u : ℕ → α, Announces u t := by
  rcases eq_bot_or_bot_lt t with rfl | ht
  · exact ⟨_, announces_bot⟩
  by_cases hcov : ∃ a, a ⋖ t
  · obtain ⟨a, ha⟩ := hcov
    exact ⟨_, ha.announces_const⟩
  -- A point other than `⊥` without predecessor is the limit of a strictly increasing sequence.
  have hlub : IsLUB (Iio t) t := Order.IsSuccPrelimit.isLUB_Iio (not_exists.1 hcov)
  obtain ⟨u, hu, hut, hlim, -⟩ :=
    hlub.exists_seq_strictMono_tendsto_of_notMem self_notMem_Iio ⟨⊥, ht⟩
  exact ⟨u, hu.monotone, fun n ↦ (hut n).le, fun _ ↦ hut,
    fun v hv ↦ (hlim.eventually_const_lt hv).exists.imp fun _ hn ↦ hn.le⟩

end LinearOrder

/-- A nondecreasing sequence of times tending to infinity announces `⊤`. For instance, on `ℕ` the
sequence `n` announces `⊤`. -/
theorem announces_top_of_tendsto_atTop [Preorder α] [OrderBot α] {u : ℕ → α} (hu : Monotone u)
    (hlim : Tendsto u atTop atTop) : Announces (fun n ↦ (u n : WithTop α)) ⊤ where
  monotone := WithTop.coe_mono.comp hu
  le _ := le_top
  lt _ _ := WithTop.coe_lt_top _
  exists_le v hv := by
    lift v to α using hv.ne
    exact (hlim.eventually_ge_atTop v).exists.imp fun _ ↦ WithTop.coe_le_coe.2

/-- On `WithTop ℕ`, the sequence `n ↦ min (t - 1) n` announces `t`. -/
theorem announces_min_sub_one (t : WithTop ℕ) :
    Announces (fun n : ℕ ↦ min (t - 1) (WithTop.some n)) t := by
  cases t with
  | top =>
    rw [← WithTop.coe_one, WithTop.top_sub_coe]
    simpa only [top_inf_eq, id] using announces_top_of_tendsto_atTop monotone_id tendsto_id
  | coe k =>
    rw [← WithTop.coe_one, ← WithTop.coe_sub]
    refine ⟨fun n m hnm ↦ min_le_min_left _ (WithTop.coe_le_coe.2 hnm),
      fun n ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.2 (Nat.sub_le k 1)),
      fun hk n ↦ (min_le_left _ _).trans_lt
        (WithTop.coe_lt_coe.2 (Nat.sub_one_lt (WithTop.coe_lt_coe.1 hk).ne')),
      fun v hv ↦ ?_⟩
    lift v to ℕ using hv.ne_top
    exact ⟨v, le_min (WithTop.coe_le_coe.2 (Nat.le_sub_one_of_lt (WithTop.coe_lt_coe.1 hv))) le_rfl⟩

end TauCeti
