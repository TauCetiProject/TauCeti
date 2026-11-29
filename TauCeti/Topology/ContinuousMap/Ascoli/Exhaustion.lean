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

For maps on exhausting domains, equicontinuity and compact image bounds on a fixed open set may
only hold after an index depending on that set. We apply Arzelà–Ascoli to these tails and extract
one subsequence by a diagonal argument. In particular, eventual equicontinuity and compact image
bounds on every compact subset give locally uniform convergence to a continuous limit.
-/

public section

open Filter Set Topology Uniformity

namespace TauCeti

/-- **Arzelà–Ascoli on a countable union with eventual hypotheses.** Suppose that on each open
set `G j`, a tail of `u` is equicontinuous and the images of `G j` eventually lie in a compact
set. Then a subsequence of `u` converges locally uniformly on the union of the `G j` to a
continuous limit. The indices at which the hypotheses start may depend on `j`. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [UniformSpace Y] [T2Space Y] [(𝓤 Y).IsCountablyGenerated] {G : ℕ → Set X}
    (hG : ∀ j, IsOpen (G j)) {u : ℕ → X → Y}
    (hequi : ∀ j, ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) (G j))
    (himage : ∀ j, ∃ B : Set Y, IsCompact B ∧ ∀ᶠ n in atTop, MapsTo (u n) (G j) B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContinuousOn v (⋃ j, G j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (⋃ j, G j) := by
  obtain ⟨φ, hφ, hφG⟩ := extraction_forall_of_antitone
    (P := fun j l ↦ ∃ v : X → Y, ContinuousOn v (G j) ∧
      TendstoLocallyUniformlyOn u v l (G j))
    (fun _ _ _ hl ⟨v, hc, hconv⟩ ↦ ⟨v, hc, hconv.comp_tendsto (tendsto_id'.2 hl)⟩)
    fun j ψ hψ ↦ by
      obtain ⟨a, ha⟩ := hequi j
      obtain ⟨B, hB, hBu⟩ := himage j
      obtain ⟨b, hb⟩ := eventually_atTop.1 hBu
      let N := max a b
      let τ : ℕ → ℕ := fun n ↦ N + n
      have hτ : StrictMono τ := fun _ _ h ↦ Nat.add_lt_add_left h N
      have hindex (n : ℕ) : N ≤ ψ (τ n) := (Nat.le_add_right N n).trans (hψ.id_le (τ n))
      have hshift (n : ℕ) : a + (ψ (τ n) - a) = ψ (τ n) :=
        Nat.add_sub_of_le ((le_max_left a b).trans (hindex n))
      have he : EquicontinuousOn (fun n ↦ u (ψ (τ n))) (G j) := by
        simpa only [Function.comp_def, hshift] using ha.comp (fun n ↦ ψ (τ n) - a)
      obtain ⟨σ, hσ, v, hv⟩ := he.exists_strictMono_tendstoLocallyUniformlyOn (hG j)
        fun x hx ↦ ⟨B, hB, fun n ↦ hb _ ((le_max_right a b).trans (hindex n)) hx⟩
      exact ⟨τ ∘ σ, hτ.comp hσ, v,
        hv.continuousOn (Eventually.of_forall fun n ↦ he.continuousOn (σ n)).frequently,
        tendstoLocallyUniformlyOn_map_iff.2 hv⟩
  choose v hvC hv using hφG
  obtain ⟨w, hw, hconv⟩ := exists_tendstoLocallyUniformlyOn_iUnion hG hv
  refine ⟨φ, hφ, w, (continuousOn_iUnion_iff_of_isOpen hG).2 fun j ↦
    (hvC j).congr (hw j), tendstoLocallyUniformlyOn_map_iff.1 hconv⟩

/-- **Arzelà–Ascoli with eventual bounds on compact sets.** A sequence of maps on a
second-countable locally compact space has a locally uniformly convergent subsequence whenever,
on each compact set, a tail is equicontinuous and all sufficiently late images lie in a common
compact set. The limit is continuous. In applications to maps on exhausting domains, use any
extensions to the full space and impose the hypotheses only on tails containing the given
compact set in their domains. -/
theorem exists_strictMono_tendstoLocallyUniformly_of_eventually_equicontinuousOn
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [UniformSpace Y] [T2Space Y] [(𝓤 Y).IsCountablyGenerated] {u : ℕ → X → Y}
    (hequi : ∀ Q : Set X, IsCompact Q → ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) Q)
    (himage : ∀ Q : Set X, IsCompact Q →
      ∃ B : Set Y, IsCompact B ∧ ∀ᶠ n in atTop, MapsTo (u n) Q B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, Continuous v ∧
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop := by
  let K := CompactExhaustion.choice X
  have hcover : ⋃ j, interior (K j) = univ := by
    refine iUnion_eq_univ_iff.2 fun x ↦ ?_
    obtain ⟨j, hj⟩ := K.exists_mem x
    exact ⟨j + 1, K.subset_interior_succ j hj⟩
  have he (j : ℕ) : ∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) (interior (K j)) :=
    (hequi (K j) (K.isCompact j)).imp fun _ h ↦ h.mono interior_subset
  have hi (j : ℕ) :
      ∃ B : Set Y, IsCompact B ∧ ∀ᶠ n in atTop, MapsTo (u n) (interior (K j)) B := by
    obtain ⟨B, hB, hBu⟩ := himage (K j) (K.isCompact j)
    exact ⟨B, hB, hBu.mono fun _ hn _ hx ↦ hn (interior_subset hx)⟩
  simpa only [hcover, continuousOn_univ, tendstoLocallyUniformlyOn_univ] using
    exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
      (fun j ↦ isOpen_interior (s := K j)) he hi

end TauCeti
