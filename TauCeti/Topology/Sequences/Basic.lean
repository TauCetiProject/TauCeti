/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Push
import TauCeti.Order.Filter.AtTopBot

/-!
# Sequential closedness under equivalences and sequential compactness

For any bijection `e : X ≃ Y` into a topological space `Y`, sequential closedness of an image
`e '' s` translates directly to closure of `s` under sequences whose images under `e` converge
(`Equiv.isSeqClosed_image_iff`), without requiring a topology on `X`. In a Hausdorff space, every
sequentially compact set is sequentially closed (`IsSeqCompact.isSeqClosed`).

A sequence of maps with values in a compact subset of a first-countable space at every point of a
countable set has a subsequence converging at every point of that set
(`Set.Countable.exists_strictMono_forall_tendsto`), by Tychonoff's theorem for the countable
product, which is first countable; this is the diagonal argument.

A sequence bounded below in a first-countable linear order whose closed intervals are compact, such
as `ℝ`, either tends to infinity or has a convergent subsequence
(`TauCeti.tendsto_atTop_or_exists_tendsto_subseq`), and finitely many such sequences have a common
subsequence along which each of them converges or tends to infinity
(`TauCeti.exists_subseq_forall_tendsto_or_tendsto_atTop`).
-/

public section

open Filter Set Topology

/-- Sequential closedness of `e '' s` under an equivalence `e : X ≃ Y` into a topological space
`Y` is equivalent to closure of `s` under limits of sequences whose images under `e` converge. -/
theorem Equiv.isSeqClosed_image_iff {X Y : Type*} [TopologicalSpace Y] (e : X ≃ Y) {s : Set X} :
    IsSeqClosed (e '' s) ↔
      ∀ ⦃u : ℕ → X⦄ ⦃v : X⦄, (∀ n, u n ∈ s) →
        Tendsto (fun n ↦ e (u n)) atTop (𝓝 (e v)) → v ∈ s := by
  refine ⟨fun hs u v hu hlim ↦ ?_, fun hs x p hx hlim ↦ ?_⟩
  · obtain ⟨w, hw, hwv⟩ := hs (fun n ↦ mem_image_of_mem e (hu n)) hlim
    rwa [← e.injective hwv]
  · choose u hu hux using hx
    refine ⟨e.symm p, hs hu ?_, e.apply_symm_apply p⟩
    simpa only [hux, Equiv.apply_symm_apply] using hlim

/-- In a Hausdorff space, every sequentially compact set is sequentially closed. -/
protected theorem IsSeqCompact.isSeqClosed {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : IsSeqCompact s) : IsSeqClosed s := fun _ _ hu hlim ↦ by
  obtain ⟨w, hw, σ, hσ, hlim'⟩ := hs hu
  exact tendsto_nhds_unique (hlim.comp hσ.tendsto_atTop) hlim' ▸ hw

/-- **Diagonal extraction.** If the maps `g n : α → X` take values in a compact set `K` of a
first-countable space at every point of a countable set `S`, then a subsequence of `g n`
converges at every point of `S`, to a limit in `K`. -/
theorem Set.Countable.exists_strictMono_forall_tendsto {α X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : Set α} (hS : S.Countable) {K : Set X} (hK : IsCompact K)
    {g : ℕ → α → X} (hg : ∀ n, ∀ x ∈ S, g n x ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ S, ∃ l ∈ K, Tendsto (fun n ↦ g (φ n) x) atTop (𝓝 l) := by
  have := hS.to_subtype
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : S ↦ hK).tendsto_subseq
    (x := fun n (x : S) ↦ g n x) fun n x _ ↦ hg n x x.property
  exact ⟨φ, hφ, fun x hx ↦ ⟨a ⟨x, hx⟩, ha ⟨x, hx⟩ (mem_univ _), tendsto_pi_nhds.1 hlim ⟨x, hx⟩⟩⟩

namespace TauCeti

/-- A sequence bounded below in a first-countable linear order whose closed intervals are compact,
such as `ℝ`, either tends to infinity or has a convergent subsequence. -/
theorem tendsto_atTop_or_exists_tendsto_subseq {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [CompactIccSpace α] [FirstCountableTopology α] {x : ℕ → α} (hx : BddBelow (range x)) :
    Tendsto x atTop atTop ∨ ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  -- Otherwise the sequence is frequently in a compact interval `[b, N]`.
  obtain ⟨b, hb⟩ := hx
  simp only [tendsto_atTop, not_forall, not_eventually, not_le] at h
  obtain ⟨N, hN⟩ := h
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_Icc (a := b) (b := N)).tendsto_subseq'
    (hN.mono fun n hn ↦ ⟨hb (mem_range_self n), hn.le⟩)
  exact ⟨a, φ, hφ, ha⟩

/-- Finitely many sequences, each bounded below in a first-countable linear order whose closed
intervals are compact, such as `ℝ`, have a common subsequence along which each of them converges or
tends to infinity. -/
theorem exists_subseq_forall_tendsto_or_tendsto_atTop {ι α : Type*} [Finite ι] [LinearOrder α]
    [TopologicalSpace α] [CompactIccSpace α] [FirstCountableTopology α] {x : ι → ℕ → α}
    (hx : ∀ i, BddBelow (range (x i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, (∃ a, Tendsto (x i ∘ φ) atTop (𝓝 a)) ∨ Tendsto (x i ∘ φ) atTop atTop := by
  have := Fintype.ofFinite ι
  obtain ⟨φ, hφ, h⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun i φ ↦ (∃ a, Tendsto (x i ∘ φ) atTop (𝓝 a)) ∨ Tendsto (x i ∘ φ) atTop atTop)
    (fun i _ ψ _ ↦ (tendsto_atTop_or_exists_tendsto_subseq
      (BddBelow.mono (range_comp_subset_range ψ (x i)) (hx i))).elim
        (fun h ↦ ⟨id, strictMono_id, Or.inr h⟩) fun ⟨a, ψ', hψ', ha⟩ ↦ ⟨ψ', hψ', Or.inl ⟨a, ha⟩⟩)
    fun i _ ψ ψ' hψ' h ↦ h.imp (fun ⟨a, ha⟩ ↦ ⟨a, ha.comp hψ'.tendsto_atTop⟩)
      fun h ↦ h.comp hψ'.tendsto_atTop
  exact ⟨φ, hφ, fun i ↦ h i (Finset.mem_univ i)⟩

end TauCeti


/-- A real sequence that fails to tend to zero has a subsequence bounded away from zero
on one side. -/
theorem TauCeti.exists_strictMono_le_or_le_neg_of_not_tendsto_zero {a : ℕ → ℝ}
    (h : ¬Tendsto a atTop (𝓝 0)) :
    ∃ ε > 0, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ k, ε ≤ a (σ k)) ∨ (∀ k, a (σ k) ≤ -ε)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ a n ∨ a n ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hn, (le_abs'.1 hdist).symm⟩
  rcases frequently_or_distrib.1 hfr with h | h
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inl hσ'⟩
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inr hσ'⟩
