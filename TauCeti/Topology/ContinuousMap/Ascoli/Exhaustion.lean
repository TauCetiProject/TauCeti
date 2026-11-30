/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Arzelà–Ascoli with eventual local hypotheses

For maps on exhausting domains, equicontinuity on a fixed open set may hold only for a tail.
The pointwise compact bounds may start at a different index at each point.
We apply Arzelà–Ascoli to these tails
and extract one subsequence by a diagonal argument.
-/

public section

open Filter Set Topology Uniformity

namespace TauCeti

/-- A pointwise eventual compact bound gives a compact bound for the whole sequence
by adjoining its finitely many earlier values. -/
private theorem compact_range_bound_of_eventually_mem {Y : Type*} [TopologicalSpace Y]
    {u : ℕ → Y} {K : Set Y} (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K) :
    ∃ B : Set Y, IsCompact B ∧ ∀ n, u n ∈ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  refine ⟨u '' Iio N ∪ K, ((finite_Iio N).image u).isCompact.union hK, fun n ↦ ?_⟩
  rcases lt_or_ge n N with h | h
  · exact Or.inl (mem_image_of_mem u h)
  · exact Or.inr (hN n h)

/-- **Arzelà–Ascoli on a countable union with eventual hypotheses.** Suppose that on each open
set `G j`, a tail of `u` is equicontinuous, and at every point of their union the values
eventually lie in a compact set. Then a subsequence of `u` converges locally uniformly
on the union to a continuous limit. The equicontinuity starts may depend on the open set,
and the compact bounds may depend on the point. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [UniformSpace Y] [T2Space Y] [(𝓤 Y).IsCountablyGenerated] {G : ℕ → Set X}
    (hG : ∀ j, IsOpen (G j)) {u : ℕ → X → Y}
    (hequi : ∀ j, ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) (G j))
    (himage : ∀ x ∈ ⋃ j, G j, ∃ B : Set Y, IsCompact B ∧ ∀ᶠ n in atTop, u n x ∈ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContinuousOn v (⋃ j, G j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (⋃ j, G j) := by
  obtain ⟨φ, hφ, hφG⟩ := extraction_forall_of_antitone
    (P := fun j l ↦ ∃ v : X → Y, ContinuousOn v (G j) ∧
      TendstoLocallyUniformlyOn u v l (G j))
    (fun _ _ _ hl ⟨v, hc, hconv⟩ ↦ ⟨v, hc, hconv.comp_tendsto (tendsto_id'.2 hl)⟩)
    fun j ψ hψ ↦ by
      obtain ⟨a, ha⟩ := hequi j
      let τ : ℕ → ℕ := fun n ↦ a + n
      have hτ : StrictMono τ := fun _ _ h ↦ Nat.add_lt_add_left h a
      have hindex (n : ℕ) : a ≤ ψ (τ n) := (Nat.le_add_right a n).trans (hψ.id_le (τ n))
      have hshift (n : ℕ) : a + (ψ (τ n) - a) = ψ (τ n) := Nat.add_sub_of_le (hindex n)
      have he : EquicontinuousOn (fun n ↦ u (ψ (τ n))) (G j) := by
        simpa only [Function.comp_def, hshift] using ha.comp (fun n ↦ ψ (τ n) - a)
      obtain ⟨σ, hσ, v, hv⟩ := he.exists_strictMono_tendstoLocallyUniformlyOn (hG j) fun x hx ↦ by
        obtain ⟨K, hK, hKu⟩ := himage x (mem_iUnion.2 ⟨j, hx⟩)
        obtain ⟨B, hB, hBu⟩ := compact_range_bound_of_eventually_mem hK hKu
        exact ⟨B, hB, fun n ↦ hBu (ψ (τ n))⟩
      exact ⟨τ ∘ σ, hτ.comp hσ, v,
        hv.continuousOn (Eventually.of_forall fun n ↦ he.continuousOn (σ n)).frequently,
        tendstoLocallyUniformlyOn_map_iff.2 hv⟩
  choose v hvC hv using hφG
  obtain ⟨w, hw, hconv⟩ := exists_tendstoLocallyUniformlyOn_iUnion hG hv
  refine ⟨φ, hφ, w, (continuousOn_iUnion_iff_of_isOpen hG).2 fun j ↦
    (hvC j).congr (hw j), tendstoLocallyUniformlyOn_map_iff.1 hconv⟩

/-- **Arzelà–Ascoli with eventual bounds on compact sets.** A sequence of maps on a
second-countable locally compact space has a locally uniformly convergent subsequence whenever,
on each compact set, a tail is equicontinuous, and at each point the values eventually
lie in a compact set. The limit is continuous. For maps on exhausting domains, use any
extensions to the full space and impose the hypotheses only on tails containing the given
compact set in their domains. -/
theorem exists_strictMono_tendstoLocallyUniformly_of_eventually_equicontinuousOn
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [UniformSpace Y] [T2Space Y] [(𝓤 Y).IsCountablyGenerated] {u : ℕ → X → Y}
    (hequi : ∀ Q : Set X, IsCompact Q → ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) Q)
    (himage : ∀ x, ∃ B : Set Y, IsCompact B ∧ ∀ᶠ n in atTop, u n x ∈ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, Continuous v ∧
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop := by
  let K := CompactExhaustion.choice X
  have hcover : ⋃ j, interior (K j) = univ := by
    refine iUnion_eq_univ_iff.2 fun x ↦ ?_
    obtain ⟨j, hj⟩ := K.exists_mem x
    exact ⟨j + 1, K.subset_interior_succ j hj⟩
  have he (j : ℕ) : ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) (interior (K j)) :=
    (hequi (K j) (K.isCompact j)).imp fun _ h ↦ h.mono interior_subset
  simpa only [hcover, continuousOn_univ, tendstoLocallyUniformlyOn_univ] using
    exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
      (fun j ↦ isOpen_interior (s := K j)) he (fun x _ ↦ himage x)

end TauCeti
