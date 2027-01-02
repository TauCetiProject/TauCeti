/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.Order.LeftRightNhds
public import TauCeti.Order.LeftStep
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Set.FiniteExhaustion

/-!
# Fine grids in a linear order

In a second countable linear order with the order topology, a set `J` with least element `r` has a
sequence of finite grids `r = u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)` which approaches every point of `J`
from the right (`IsLeast.exists_seq_monotone_grid`). The order may have gaps and a greatest element.

A grid of `[⊥, t]` can also be given as a finite set `D` of times, whose cells are the intervals
from `D.leftStep d` to `d` for `d ∈ D`. If finer and finer finite sets eventually contain `t`, then
the sums over their cells of a function `φ` of the two endpoints with `φ ⊥ ⊥ = 0` are sums over the
cells of monotone grids which start at `⊥` and approach every point of `[⊥, t]` from the right
(`TauCeti.exists_monotone_grid_sum_leftStep_eq`). The finite sets need not contain points close to
`⊥`, since the grids start at `⊥`. If the left steps of the finite sets at every time `b ≤ t` are
eventually above each `a < b`, then cutting them at `t` gives such grids from `⊥` to `t`
(`TauCeti.exists_monotone_grid_sum_insert_filter_leftStep_eq`).

A family of sets `S k` in a linear order becomes fine on `[a, b]` along a filter `l` if every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a point of `S k`. On the real line, the grids
whose mesh tends to `0` have this property.

In a second countable order, countably many intervals `[c, d)` suffice to test this condition.
Hence a family which becomes fine along `l` already becomes fine along a coarser, countably
generated filter (`TauCeti.exists_isCountablyGenerated_eventually_inter_Ico_nonempty`). This reduces
convergence statements for arbitrary families of grids to the countably generated case, in which
the dominated convergence theorem applies.
-/

public section

open Filter Set
open scoped Topology

/-- **Fine grids.** Let `J` be a subset of a second countable linear order with least element `r`.
There are grids `r = u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)` in `J` such that every right neighbourhood
of a point `s ∈ J` within `J` contains a point `u k i ≥ s` of the grid for `k` large. If `s` is
isolated on the right in `J`, for instance if it is the greatest element of `J`, this says that `s`
itself belongs to the grid for `k` large. -/
theorem IsLeast.exists_seq_monotone_grid {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] {J : Set ι} {r : ι} (hr : IsLeast J r) :
    ∃ (N : ℕ → ℕ) (u : ℕ → ℕ → ι), (∀ k, Monotone (u k)) ∧ (∀ k i, u k i ∈ J) ∧
      (∀ k, u k 0 = r) ∧
      ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in atTop, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U := by
  classical
  obtain ⟨Q, hQJ, hQc, hQ⟩ := exists_countable_subset_mem_closure_inter_Ici J
  obtain ⟨D, hDmono, hDQ, hD⟩ := hQc.exists_monotone_finset_exhaustion
  have hDJ (k : ℕ) (d : ι) (hd : d ∈ insert r (D k)) : d ∈ J := by
    obtain rfl | hd := Finset.mem_insert.1 hd
    exacts [hr.1, hQJ (hDQ k hd)]
  choose u hu _ huD huN hu0 _ using fun k ↦
    (insert r (D k)).exists_strictMonoOn_Iic_surj (Finset.insert_nonempty r (D k))
  refine ⟨fun k ↦ (insert r (D k)).card - 1, u, hu, fun k i ↦ hDJ k _ (huD k i), fun k ↦ ?_,
    fun s hs U hU ↦ ?_⟩
  · rw [hu0]
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self r (D k)))
      (hr.2 (hDJ k _ (Finset.min'_mem _ _)))
  · obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨q, hqV, hqQ, hsq⟩ := mem_closure_iff_nhds.1 (hQ s hs) V hV
    obtain ⟨k₀, hk₀⟩ := hD q hqQ
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨i, hi, rfl⟩ := (huN k).ge
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hDmono hk hk₀)))
    exact ⟨i, hi, hsq, hVU ⟨hqV, hQJ hqQ, hsq⟩⟩

namespace TauCeti

/-- **Finite sets of times as grids.** Let `D k` be finite sets of times in `[⊥, t]` which
eventually contain `t` and a point of `[s, b)`, for all `s ∈ (⊥, t)` and `b > s`. Such sets exist in
a second countable order by `TauCeti.exists_grids`. There are monotone grids in `[⊥, t]` which
approach every point of `[⊥, t]` from the right, such that the sum over `d ∈ D k` of any function of
`(D k).leftStep d` and `d` which vanishes at `(⊥, ⊥)` is its sum over the consecutive points of the
grid. -/
theorem exists_monotone_grid_sum_leftStep_eq {ι κ M : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [AddCommMonoid M] {l : Filter κ} {D : κ → Finset ι}
    {t : ι} (hDt : ∀ k, ∀ d ∈ D k, d ≤ t) (ht : ∀ᶠ k in l, t ∈ D k)
    (hfine : ∀ s ∈ Ioo ⊥ t, ∀ b, s < b → ∀ᶠ k in l, ∃ d ∈ D k, d ∈ Ico s b) :
    ∃ (N : κ → ℕ) (u : κ → ℕ → ι), (∀ k, Monotone (u k)) ∧ (∀ k i, u k i ∈ Icc ⊥ t) ∧
      (∀ k, u k 0 = ⊥) ∧ (∀ k, t ∈ D k → u k (N k) = t) ∧
      (∀ s ∈ Icc ⊥ t, ∀ U ∈ 𝓝[Icc ⊥ t ∩ Ici s] s,
        ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) ∧
      ∀ (k : κ) (φ : ι → ι → M), φ ⊥ ⊥ = 0 →
        ∑ d ∈ D k, φ ((D k).leftStep d) d = ∑ i ∈ Finset.range (N k), φ (u k i) (u k (i + 1)) := by
  classical
  choose u hu hus huD huN hu0 huN' using fun k ↦
    (insert ⊥ (D k)).exists_strictMonoOn_Iic_surj (Finset.insert_nonempty ⊥ (D k))
  have hle (k : κ) (d : ι) (hd : d ∈ insert ⊥ (D k)) : d ≤ t := by
    obtain h | h := Finset.mem_insert.1 hd
    exacts [h ▸ bot_le, hDt k _ h]
  refine ⟨fun k ↦ (insert ⊥ (D k)).card - 1, u, hu, fun k i ↦ ⟨bot_le, hle k _ (huD k i)⟩,
    fun k ↦ ?_, fun k hk ↦ ?_, fun s hs U hU ↦ ?_,
    fun k φ hφ ↦ (D k).sum_leftStep_eq_sum_range (hus k)
      ((huN k).trans (Finset.coe_insert _ _)) hφ⟩
  · exact le_bot_iff.1 ((hu0 k).trans_le (Finset.min'_le _ _ (Finset.mem_insert_self ⊥ (D k))))
  · refine le_antisymm (hle k _ (huD k _)) ?_
    exact (Finset.le_max' _ _ (Finset.mem_insert_of_mem hk)).trans_eq (huN' k).symm
  · have hD : ∀ᶠ k in l, ∃ d ∈ insert ⊥ (D k), s ≤ d ∧ d ∈ U := by
      have hsU : s ∈ U := mem_of_mem_nhdsWithin (mem_inter hs self_mem_Ici) hU
      obtain rfl | hs0 := hs.1.eq_or_lt
      · exact .of_forall fun k ↦ ⟨⊥, Finset.mem_insert_self _ _, le_rfl, hsU⟩
      obtain rfl | hst := hs.2.eq_or_lt
      · exact ht.mono fun k hk ↦ ⟨s, Finset.mem_insert_of_mem hk, le_rfl, hsU⟩
      rw [Icc_bot, inter_comm, Ici_inter_Iic, nhdsWithin_Icc_eq_nhdsGE hst] at hU
      obtain ⟨b, hb, hbU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hst).1 hU
      exact (hfine s ⟨hs0, hst⟩ b hb).mono fun k ⟨d, hd, hdb⟩ ↦
        ⟨d, Finset.mem_insert_of_mem hd, hdb.1, hbU hdb⟩
    filter_upwards [hD] with k ⟨d, hd, hsd, hdU⟩
    obtain ⟨i, hi, rfl⟩ := (huN k).ge (Finset.mem_coe.2 hd)
    exact ⟨i, hi, hsd, hdU⟩

/-- **Partitions of `[⊥, t]` as grids.** Let `D k` be finite sets of times whose left steps at every
time `b ≤ t` are eventually above each `a < b`. The partitions of `[⊥, t]` cut out by the `D k` are
the cells of monotone grids from `⊥` to `t` which approach every point of `[⊥, t]` from the right.
The same grids compute the sums with values in two given monoids `M` and `M'`. -/
theorem exists_monotone_grid_sum_insert_filter_leftStep_eq {ι κ M M' : Type*} [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [AddCommMonoid M] [AddCommMonoid M']
    {l : Filter κ} {D : κ → Finset ι} (t : ι)
    (hD : ∀ b ≤ t, ∀ a < b, ∀ᶠ k in l, a ≤ (D k).leftStep b) :
    ∃ (N : κ → ℕ) (u : κ → ℕ → ι), (∀ k, Monotone (u k)) ∧ (∀ k i, u k i ∈ Icc ⊥ t) ∧
      (∀ k, u k 0 = ⊥) ∧ (∀ k, u k (N k) = t) ∧
      (∀ s ∈ Icc ⊥ t, ∀ U ∈ 𝓝[Icc ⊥ t ∩ Ici s] s,
        ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) ∧
      (∀ (k : κ) (φ : ι → ι → M), φ ⊥ ⊥ = 0 →
        ∑ d ∈ insert t ((D k).filter (· < t)), φ ((D k).leftStep d) d =
          ∑ i ∈ Finset.range (N k), φ (u k i) (u k (i + 1))) ∧
      ∀ (k : κ) (ψ : ι → ι → M'), ψ ⊥ ⊥ = 0 →
        ∑ d ∈ insert t ((D k).filter (· < t)), ψ ((D k).leftStep d) d =
          ∑ i ∈ Finset.range (N k), ψ (u k i) (u k (i + 1)) := by
  classical
  have hle (k : κ) (d : ι) (hd : d ∈ insert t ((D k).filter (· < t))) : d ≤ t := by
    obtain h | h := Finset.mem_insert.1 hd
    exacts [h.le, (Finset.mem_filter.1 h).2.le]
  -- The left step of `D k` just after `s` is a point of the partition close to `s`.
  have hfine : ∀ s ∈ Ioo ⊥ t, ∀ b, s < b →
      ∀ᶠ k in l, ∃ d ∈ insert t ((D k).filter (· < t)), d ∈ Ico s b := by
    intro s hs b hb
    have hsb : s < min b t := lt_min hb hs.2
    filter_upwards [hD _ (min_le_right _ _) s hsb] with k hk
    have hlt : (D k).leftStep (min b t) < min b t := Finset.leftStep_lt (bot_le.trans_lt hsb).ne'
    have hmem : (D k).leftStep (min b t) ∈ D k :=
      (Finset.mem_insert.1 ((D k).leftStep_mem_insert_bot _)).resolve_left
        (hs.1.trans_le hk).ne'
    exact ⟨_, Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hmem, hlt.trans_le (min_le_right _ _)⟩),
      hk, hlt.trans_le (min_le_left _ _)⟩
  obtain ⟨N, u, hu, huJ, hu0, huN, hufine, hsum⟩ :=
    exists_monotone_grid_sum_leftStep_eq (M := M × M') (l := l) hle
      (.of_forall fun k ↦ Finset.mem_insert_self _ _) hfine
  have hsum' (k : κ) (χ : ι → ι → M × M') (hχ : χ ⊥ ⊥ = 0) :
      ∑ d ∈ insert t ((D k).filter (· < t)), χ ((D k).leftStep d) d =
        ∑ i ∈ Finset.range (N k), χ (u k i) (u k (i + 1)) :=
    (Finset.sum_congr rfl fun d hd ↦ by
      rw [(D k).leftStep_insert_filter_lt (hle k d hd)]).trans (hsum k χ hχ)
  refine ⟨N, u, hu, huJ, hu0, fun k ↦ huN k (Finset.mem_insert_self _ _), hufine,
    fun k φ hφ ↦ ?_, fun k ψ hψ ↦ ?_⟩
  · simpa only [Prod.fst_sum] using
      congrArg Prod.fst (hsum' k (fun a b ↦ (φ a b, 0)) (by simp [hφ]))
  · simpa only [Prod.snd_sum] using
      congrArg Prod.snd (hsum' k (fun a b ↦ (0, ψ a b)) (by simp [hψ]))

/-- In a second countable order, a family of sets which becomes fine on `[a, b]` along a filter `l`
becomes fine along a coarser, countably generated filter. -/
theorem exists_isCountablyGenerated_eventually_inter_Ico_nonempty {κ X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [SecondCountableTopology X] {l : Filter κ}
    {S : κ → Set X} {a b : X}
    (hS : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, (S k ∩ Ico c d).Nonempty) :
    ∃ l' : Filter κ, l ≤ l' ∧ l'.IsCountablyGenerated ∧
      ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l', (S k ∩ Ico c d).Nonempty := by
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set X)
  obtain ⟨D', -, hDc', hD'⟩ := exists_countable_subset_mem_closure_inter_Iic (univ : Set X)
  let P : Set (X × X) := {p ∈ D ×ˢ D' | a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have : Countable P := ((hDc.prod hDc').mono (sep_subset _ _)).to_subtype
  refine ⟨⨅ p : P, 𝓟 {k | (S k ∩ Ico p.val.1 p.val.2).Nonempty}, ?_, inferInstance, ?_⟩
  · exact le_iInf fun ⟨p, _, hap, hp, hpb⟩ ↦ le_principal_iff.2 (hS _ _ hap hp hpb)
  intro c d hac hcd hdb
  obtain ⟨x, hxd, hxD, hcx⟩ := mem_closure_iff.1 (hD c (mem_univ c)) _ isOpen_Iio hcd
  obtain ⟨y, hxy, hyD, hyd⟩ := mem_closure_iff.1 (hD' d (mem_univ d)) _ isOpen_Ioi hxd
  filter_upwards [mem_iInf_of_mem (⟨(x, y), ⟨hxD, hyD⟩, hac.trans hcx, hxy, hyd.trans hdb⟩ : P)
    (mem_principal_self _)] with k hk
  exact hk.mono (inter_subset_inter_right _ (Ico_subset_Ico hcx hyd))

end TauCeti
