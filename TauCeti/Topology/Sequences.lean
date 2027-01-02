/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compactness by sequences

## Relative compactness

A subset of a pseudometrizable space has compact closure as soon as each of its sequences has a
convergent subsequence, whose limit need not lie in the subset
(`TauCeti.isCompact_closure_of_forall_exists_tendsto_subseq`).

## Compactness from subsequences that converge or escape

Let `N i` be filters on a space. If every sequence has a subsequence that converges or tends to one
of the `N i`, then removing an open member of every `N i` leaves a sequentially compact set
(`TauCeti.isSeqCompact_compl_of_forall_exists_subseq`), which is compact if the space is
pseudometrizable (`TauCeti.isCompact_compl_of_forall_exists_subseq`). If in that case each `N i`
contains the interiors of its members and is disjoint from the neighbourhood filters, the `N i`
together are the filter `cocompact` (`TauCeti.iSup_eq_cocompact_of_forall_exists_subseq`).

## Blow-up of a sequence of functions on a compact set

Let `g k` take values in a directed preorder. If each function is bounded above on a
sequentially compact set `C` and the values are strictly cofinal there
(`∀ M, ∃ k, ∃ y ∈ C, M < g k y`), then there are a strictly increasing `φ` and points `z n ∈ C`
converging to `z₀ ∈ C` with `g (φ n) (z n) → atTop`. The indices of large values cannot stay
bounded, because finitely many functions have a common upper bound; sequential compactness
then gives a convergent subsequence of points.

No topology or arithmetic on the value space is used. Compactness of `C` suffices when its
ambient space is first countable. Strict cofinality is stronger than failure of uniform
boundedness for general preorders; they coincide for linear orders.

This is how blow-up points are located in compactness arguments for sequences of maps, with
`g k` the norm of the differential of the `k`-th map.

## Main results

* `TauCeti.isCompact_closure_of_forall_exists_tendsto_subseq`: a sequential criterion for relative
  compactness.
* `TauCeti.isSeqCompact_compl_of_forall_exists_subseq`,
  `TauCeti.isCompact_compl_of_forall_exists_subseq`,
  `TauCeti.iSup_eq_cocompact_of_forall_exists_subseq`: sequential compactness, compactness, and the
  filter `cocompact`, from subsequences that converge or tend to one of the given filters.
* `IsSeqCompact.exists_strictMono_tendsto_atTop`: sequentially compact blow-up extraction.
* `IsCompact.exists_strictMono_tendsto_atTop`: on a compact set in a first-countable space,
  functions with values in a directed preorder, each bounded above and with strictly cofinal
  values on the set, blow up along a convergent sequence of points and a subsequence.

## References

* Related public formalizations:
  [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- In a pseudometrizable space, a set in which every sequence has a convergent subsequence, with a
limit that need not lie in the set, has compact closure. -/
theorem TauCeti.isCompact_closure_of_forall_exists_tendsto_subseq
    [TopologicalSpace.PseudoMetrizableSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)) :
    IsCompact (closure s) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  -- Approximate each `y n` by a point of `s`, up to `1 / (n + 1)`.
  have (n : ℕ) : ∃ b ∈ s, dist (y n) b < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
  choose u hu hdist using this
  obtain ⟨a, φ, hφ, ha⟩ := h u hu
  refine ⟨a, mem_closure_of_tendsto ha (Eventually.of_forall fun n ↦ hu (φ n)), φ, hφ,
    ha.congr_dist ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hdist (φ n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)

section Escape

variable {ι : Type*} {N : ι → Filter X}
  (hseq : ∀ w : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ x, Tendsto (w ∘ φ) atTop (𝓝 x)) ∨ ∃ i, Tendsto (w ∘ φ) atTop (N i)))
include hseq

/-- If every sequence has a subsequence that converges or tends to one of the filters `N i`, the
complement of an open set that belongs to every `N i` is sequentially compact. -/
theorem TauCeti.isSeqCompact_compl_of_forall_exists_subseq {U : Set X} (hU : IsOpen U)
    (hUN : ∀ i, U ∈ N i) : IsSeqCompact Uᶜ := by
  intro w hw
  obtain ⟨φ, hφ, ⟨x, hx⟩ | ⟨i, hi⟩⟩ := hseq w
  · exact ⟨x, hU.isClosed_compl.mem_of_tendsto hx (.of_forall fun n ↦ hw (φ n)), φ, hφ, hx⟩
  · obtain ⟨n, hn⟩ := (hi.eventually (hUN i)).exists
    exact absurd hn (hw (φ n))

variable [TopologicalSpace.PseudoMetrizableSpace X]

/-- If every sequence in a pseudometrizable space has a subsequence that converges or tends to one
of the filters `N i`, the complement of an open set that belongs to every `N i` is compact. -/
theorem TauCeti.isCompact_compl_of_forall_exists_subseq {U : Set X} (hU : IsOpen U)
    (hUN : ∀ i, U ∈ N i) : IsCompact Uᶜ :=
  (isSeqCompact_compl_of_forall_exists_subseq hseq hU hUN).isCompact

/-- **The filters `N i` are the ends of the space.** Let `X` be pseudometrizable, let each `N i`
contain the interiors of its members and be disjoint from the neighbourhood filters of `X`, and
suppose that every sequence in `X` has a subsequence that converges or tends to one of the `N i`.
Then a set contains the complement of a compact set if and only if it belongs to every `N i`. -/
theorem TauCeti.iSup_eq_cocompact_of_forall_exists_subseq (hN : ∀ i, ∀ s ∈ N i, interior s ∈ N i)
    (hnhds : ∀ i x, Disjoint (N i) (𝓝 x)) : ⨆ i, N i = cocompact X := by
  refine le_antisymm (iSup_le fun i ↦ ?_) fun S hS ↦ mem_cocompact.2 ⟨(interior S)ᶜ,
    isCompact_compl_of_forall_exists_subseq hseq isOpen_interior fun i ↦ hN i S (mem_iSup.1 hS i),
    by simpa using interior_subset⟩
  refine fun S hS ↦ ?_
  obtain ⟨C, hC, hCS⟩ := mem_cocompact.1 hS
  exact mem_of_superset (disjoint_principal_left.1 ((hC.disjoint_nhdsSet_left.2 fun x _ ↦
    (hnhds i x).symm).mono_left principal_le_nhdsSet)) hCS

end Escape

/-- **Blow-up along a subsequence.** Let `g k` be functions each bounded above on a sequentially
compact set `C`, with values in a directed preorder and strictly cofinal values on `C`.
Then there are a strictly increasing `φ`, points `z n ∈ C` converging to some `z₀ ∈ C`, and
`g (φ n) (z n) → ∞`. -/
theorem IsSeqCompact.exists_strictMono_tendsto_atTop
    {α : Type*} [Preorder α] [IsDirectedOrder α]
    {g : ℕ → X → α} {C : Set X}
    (hC : IsSeqCompact C) (hg : ∀ k, BddAbove (g k '' C))
    (hunb : ∀ M, ∃ k, ∃ y ∈ C, M < g k y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → X, (∀ n, z n ∈ C) ∧ ∃ z₀ ∈ C,
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦ g (φ n) (z n)) atTop atTop := by
  choose M hM using hg
  have : Nonempty α := ⟨M 0⟩
  -- The bounds `M k` are cofinal, so `atTop` is countably generated and some sequence tends to it.
  have hbasis : (atTop : Filter α).HasBasis (fun _ : ℕ ↦ True) (Ici ∘ M) := by
    refine atTop_basis.to_hasBasis (fun a _ ↦ ?_) fun k _ ↦ ⟨M k, trivial, subset_rfl⟩
    obtain ⟨k, y, hy, hk⟩ := hunb a
    exact ⟨k, trivial, Ici_subset_Ici.2 (hk.le.trans (hM k (mem_image_of_mem _ hy)))⟩
  have := hbasis.isCountablyGenerated
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter α)
  -- The first `N` functions and the threshold `u j` have a common bound `u n`, so values above
  -- each threshold occur at arbitrarily large indices.
  have hfreq (j : ℕ) : ∃ᶠ k in atTop, ∃ y ∈ C, u j ≤ g k y := by
    refine frequently_atTop.2 fun N ↦ ?_
    obtain ⟨n, hjn, hMn⟩ := ((hu.eventually_ge_atTop (u j)).and
      ((Set.finite_lt_nat N).eventually_all.2 fun k _ ↦ hu.eventually_ge_atTop (M k))).exists
    obtain ⟨k, y, hy, hk⟩ := hunb (u n)
    refine ⟨k, ?_, y, hy, (hjn.trans_lt hk).le⟩
    by_contra! hkN
    exact ((hM k (mem_image_of_mem _ hy)).trans (hMn k hkN)).not_gt hk
  obtain ⟨ψ, hψ, hψC⟩ := extraction_forall_of_frequently hfreq
  choose y hyC hy using hψC
  obtain ⟨z₀, hz₀, χ, hχ, hlim⟩ := hC hyC
  refine ⟨ψ ∘ χ, hψ.comp hχ, y ∘ χ, fun n ↦ hyC (χ n), z₀, hz₀, hlim, ?_⟩
  exact tendsto_atTop_mono (fun n ↦ hy (χ n)) (hu.comp hχ.tendsto_atTop)

/-- Functions individually bounded above on a compact set of a first-countable space, with
strictly cofinal values in a directed preorder, blow up along a convergent subsequence. -/
theorem IsCompact.exists_strictMono_tendsto_atTop [FirstCountableTopology X]
    {α : Type*} [Preorder α] [IsDirectedOrder α] {g : ℕ → X → α} {C : Set X}
    (hC : IsCompact C) (hg : ∀ k, BddAbove (g k '' C))
    (hunb : ∀ M, ∃ k, ∃ y ∈ C, M < g k y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → X, (∀ n, z n ∈ C) ∧ ∃ z₀ ∈ C,
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦ g (φ n) (z n)) atTop atTop :=
  hC.isSeqCompact.exists_strictMono_tendsto_atTop hg hunb
