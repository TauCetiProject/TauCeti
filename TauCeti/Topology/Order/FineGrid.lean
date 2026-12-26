/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Set.FiniteExhaustion

/-!
# Fine grids in a linear order

In a second countable linear order with the order topology, a set `J` with least element `r` has a
sequence of finite grids `r = u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)` which approaches every point of `J`
from the right (`IsLeast.exists_seq_monotone_grid`). The order may have gaps and a greatest element.

A family of sets `S k` in a linear order becomes fine on `[a, b]` along a filter `l` if every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a point of `S k`. On the real line, the grids
whose mesh tends to `0` have this property.

In a second countable order, countably many intervals `[c, d)` suffice to test this condition.
Hence a family which becomes fine along `l` already becomes fine along a coarser, countably
generated filter (`TauCeti.exists_isCountablyGenerated_eventually_inter_Ico_nonempty`). This reduces
convergence statements for arbitrary families of grids to the countably generated case, in which
the dominated convergence theorem applies.

Along a family which becomes fine before `s`, the values of `f` at the last points of the family
before `s` tend to the left value of `f` at `s`, that is, to its limit along `atTop` on `Iio s`
(`TauCeti.tendsto_comp_of_isGreatest_inter_Iio`).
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

/-- Let the sets `S k` become fine before `s`: every `[c, s)` with `a ≤ c < s` eventually contains a
point of `S k`. If `v k` is the last point of `S k` before `s`, then `f (v k)` has the same limit as
`f x` when `x` increases through the points `x < s`. -/
theorem tendsto_comp_of_isGreatest_inter_Iio {κ X Y : Type*} [LinearOrder X] {l : Filter κ}
    {m : Filter Y} {f : X → Y} {S : κ → Set X} {v : κ → X} {a s : X} (has : a < s)
    (hf : Tendsto (fun x : Iio s ↦ f x) atTop m)
    (hS : ∀ c, a ≤ c → c < s → ∀ᶠ k in l, (S k ∩ Ico c s).Nonempty)
    (hv : ∀ᶠ k in l, IsGreatest (S k ∩ Iio s) (v k)) :
    Tendsto (fun k ↦ f (v k)) l m := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hf hU)
  filter_upwards [hv, hS (max a c) (le_max_left _ _) (max_lt has c.property)]
    with k hk ⟨x, hxS, hcx, hxs⟩
  exact hc ⟨_, hk.1.2⟩ (((le_max_right _ _).trans hcx).trans (hk.2 ⟨hxS, hxs⟩))

end TauCeti
