/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Totally bounded sets and Cauchy nets from sequences

The product of two totally bounded sets is totally bounded (`TotallyBounded.prod`).

A subset `s` of a uniform space is totally bounded as soon as every sequence in `s` has a Cauchy
subsequence (`TauCeti.totallyBounded_of_forall_exists_cauchySeq`). In a complete space this gives a
sequential criterion for relative compactness in which the limits of the subsequences need not lie
in `s`; compare `IsSeqCompact.totallyBounded`, which asks for subsequences converging in `s`.

It is also enough that `s` be approximated by totally bounded sets: for every entourage `V`, some
totally bounded set has a point `V`-close to each point of `s`
(`TauCeti.totallyBounded_of_forall_exists_totallyBounded`).

A function on a nonempty directed preorder is Cauchy at infinity as soon as it is Cauchy along every
monotone sequence (`TauCeti.cauchySeq_of_forall_monotone_seq`). The filter `atTop` need not be
countably generated, and the sequences need not tend to infinity.
-/

public section

open Filter Set
open scoped Uniformity

/-- The product of two totally bounded sets is totally bounded. -/
theorem TotallyBounded.prod {α β : Type*} [UniformSpace α] [UniformSpace β] {s : Set α}
    {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) : TotallyBounded (s ×ˢ t) := by
  refine totallyBounded_iff_ultrafilter.2 fun f hf ↦ ?_
  rw [← prod_principal_principal, le_prod] at hf
  exact ((totallyBounded_iff_ultrafilter.1 hs (f.map Prod.fst) hf.1).prod
    (totallyBounded_iff_ultrafilter.1 ht (f.map Prod.snd) hf.2)).mono
      (le_prod.2 ⟨tendsto_map, tendsto_map⟩)

namespace TauCeti

variable {α : Type*} [UniformSpace α] {s : Set α}

/-- A set in which every sequence has a Cauchy subsequence is totally bounded. -/
theorem totallyBounded_of_forall_exists_cauchySeq
    (h : ∀ u : ℕ → α, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    TotallyBounded s := by
  intro V hV
  by_contra! hcov
  -- A sequence in `s` whose terms avoid the `V`-balls around all earlier terms.
  obtain ⟨u, hus, hu⟩ :
      ∃ u : ℕ → α, (∀ n, u n ∈ s) ∧ ∀ n m, m < n → u n ∉ SetRel.ball V (u m) := by
    have hcov' : ∀ t : Set α, t.Finite → ∃ a ∈ s, ∀ b ∈ t, a ∉ SetRel.ball V b := fun t ht ↦ by
      obtain ⟨a, has, ha⟩ := not_subset.1 (hcov t ht)
      exact ⟨a, has, fun b hb hab ↦ ha (mem_iUnion₂.2 ⟨b, hb, hab⟩)⟩
    simpa only [forall_and, forall_mem_image, not_and, mem_Iio] using
      seq_of_forall_finite_exists hcov'
  obtain ⟨φ, hφ, hcauchy⟩ := h u hus
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    hcauchy.mem_entourage hV
  exact hu (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N)) (hN (N + 1) N N.le_succ le_rfl)

/-- A set that is approximated by totally bounded sets, uniformly up to any entourage, is totally
bounded. The approximating sets need not be subsets of `s`. -/
theorem totallyBounded_of_forall_exists_totallyBounded
    (h : ∀ V ∈ 𝓤 α, ∃ t, TotallyBounded t ∧ ∀ x ∈ s, ∃ y ∈ t, (x, y) ∈ V) :
    TotallyBounded s := by
  intro V hV
  obtain ⟨W, hW, hWV⟩ := comp_mem_uniformity_sets hV
  obtain ⟨t, ht, hst⟩ := h W hW
  obtain ⟨F, hF, htF⟩ := ht W hW
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hst x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htF hy)
  exact mem_iUnion₂.2 ⟨z, hz, hWV ⟨y, hxy, hyz⟩⟩

/-- A function `f` on a nonempty directed preorder is a Cauchy net if `f ∘ u` is a Cauchy sequence
for every monotone sequence `u`. -/
theorem cauchySeq_of_forall_monotone_seq {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → α} (h : ∀ u : ℕ → ι, Monotone u → CauchySeq (f ∘ u)) : CauchySeq f := by
  -- It suffices that, for every entourage `V`, the values after some index are `V`-close to the
  -- value at that index.
  suffices H : ∀ V ∈ uniformity α, ∃ i, ∀ j ≥ i, (f j, f i) ∈ V by
    refine cauchy_map_iff.2 ⟨inferInstance, fun V hV ↦ ?_⟩
    obtain ⟨W, hW, hWsymm, hWV⟩ := comp_symm_mem_uniformity_sets hV
    obtain ⟨i, hi⟩ := H W hW
    refine mem_map.2 ?_
    filter_upwards [prod_mem_prod (Ici_mem_atTop i) (Ici_mem_atTop i)] with p hp
    exact hWV ⟨f i, hi _ hp.1, hWsymm.symm _ _ (hi _ hp.2)⟩
  by_contra! H
  obtain ⟨V, hV, hstep⟩ := H
  choose g hg hgV using hstep
  -- Otherwise iterating a step out of `V` gives a monotone sequence along which `f` is not Cauchy.
  let u : ℕ → ι := fun n ↦ g^[n] (Classical.arbitrary ι)
  have hsucc (n : ℕ) : u (n + 1) = g (u n) := Function.iterate_succ_apply' g n _
  have hu : Monotone u := monotone_nat_of_le_succ fun n ↦ (hg (u n)).trans_eq (hsucc n).symm
  obtain ⟨N, hN⟩ := cauchySeq_iff.1 (h u hu) V hV
  have hmem := hN (N + 1) N.le_succ N le_rfl
  simp only [Function.comp_apply, hsucc] at hmem
  exact hgV (u N) hmem

end TauCeti
