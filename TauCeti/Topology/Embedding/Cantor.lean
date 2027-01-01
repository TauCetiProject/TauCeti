/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.InductiveDimension.Functions
import TauCeti.Topology.Bases.Pi

/-!
# Embeddings into Cantor space

A topological space embeds into `ℕ → Bool` precisely when it is T₀, second countable,
and zero dimensional. Empty spaces are included.

The construction uses a countable clopen basis and its Boolean indicator coordinates.
The clopen-coordinate embedding argument also appears in Mathlib's `Nobeling.isClosedEmbedding`.

The spaces with a closed embedding into `ℕ → Bool` are exactly the compact Hausdorff second
countable totally disconnected spaces (`TauCeti.exists_isClosedEmbedding_nat_bool_iff`). Second
countability cannot be dropped: a power `ι → Bool` embeds only when `ι` is countable
(`TauCeti.exists_isEmbedding_pi_bool_nat_bool_iff`), so `ℝ → Bool` is a compact Hausdorff totally
disconnected space that does not embed.

## References

* M. Francis, *Two topological uniqueness theorems for spaces of real numbers*, Proposition 3.
* A. Tserunyan, *Introduction to descriptive set theory*, Theorem 5.6.
-/

public section

open Set Filter Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A second countable zero dimensional space has a sequence of clopens forming a basis. -/
theorem exists_seq_clopen_basis [SecondCountableTopology X] [ZeroDimensionalSpace X] :
    ∃ b : ℕ → Set X, (∀ n, IsClopen (b n)) ∧ IsTopologicalBasis (range b) := by
  obtain ⟨s, hs, hsc, hsb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  have hb := hsb.insert_empty
  obtain ⟨b, hbr⟩ := (hsc.insert ∅).exists_eq_range (by simp)
  rw [hbr] at hb
  refine ⟨b, ?_, hb⟩
  intro n
  have hn : b n ∈ insert ∅ s := by
    rw [hbr]
    exact mem_range_self n
  rcases mem_insert_iff.mp hn with h | h
  · simpa [h] using (isClopen_empty : IsClopen (∅ : Set X))
  · exact hs h

/-- Clopen basis coordinates induce the original topology. -/
theorem isInducing_boolIndicator_of_isTopologicalBasis {ι : Type*} {b : ι → Set X}
    (hc : ∀ i, IsClopen (b i))
    (hb : IsTopologicalBasis (range b)) :
    IsInducing (fun x i ↦ (b i).boolIndicator x) := by
  let f : X → (ι → Bool) := fun x i ↦ (b i).boolIndicator x
  have hf : Continuous f :=
    continuous_pi fun i ↦ (continuous_boolIndicator_iff_isClopen (b i)).mpr (hc i)
  refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm (hf.tendsto x).le_comap ?_
  refine hb.nhds_hasBasis.ge_iff.mpr ?_
  rintro U ⟨⟨i, rfl⟩, hx⟩
  have ho : IsOpen ((fun z : ι → Bool ↦ z i) ⁻¹' {true}) :=
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply i)
  have hn : (fun z : ι → Bool ↦ z i) ⁻¹' {true} ∈ 𝓝 (f x) :=
    ho.mem_nhds (Set.mem_singleton_iff.mpr ((b i).mem_iff_boolIndicator x |>.mp hx))
  have hp : f ⁻¹' ((fun z : ι → Bool ↦ z i) ⁻¹' {true}) ∈ comap f (𝓝 (f x)) :=
    preimage_mem_comap hn
  -- Unfolding `f` combines the cylinder pullback by preimage composition and beta reduction.
  -- Expose the indicator preimage so `Set.preimage_boolIndicator_true` can rewrite `hp`.
  change (b i).boolIndicator ⁻¹' {true} ∈ comap f (𝓝 (f x)) at hp
  rw [Set.preimage_boolIndicator_true] at hp
  exact hp

/-- Every second countable zero dimensional space has a map inducing its topology from Cantor. -/
theorem exists_isInducing_nat_bool [SecondCountableTopology X] [ZeroDimensionalSpace X] :
    ∃ f : X → (ℕ → Bool), IsInducing f := by
  obtain ⟨b, hc, hb⟩ := exists_seq_clopen_basis (X := X)
  exact ⟨_, isInducing_boolIndicator_of_isTopologicalBasis hc hb⟩

/-- A space embeds into Cantor space iff it is T₀, second countable, and zero dimensional. -/
theorem exists_isEmbedding_nat_bool_iff :
    (∃ f : X → (ℕ → Bool), IsEmbedding f) ↔
      T0Space X ∧ SecondCountableTopology X ∧ ZeroDimensionalSpace X := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨hf.t0Space, hf.secondCountableTopology,
      hf.isInducing.hasSmallInductiveDimensionLT
        (inferInstance : ZeroDimensionalSpace (ℕ → Bool))⟩
  · rintro ⟨h0, h2, hz⟩
    obtain ⟨f, hf⟩ := exists_isInducing_nat_bool (X := X)
    exact ⟨f, hf.isEmbedding⟩

/-- A space admits a closed embedding into Cantor space `ℕ → Bool` if and only if it is compact,
Hausdorff, second countable and totally disconnected, that is, compact, metrizable and totally
disconnected. For instance the middle-thirds Cantor set and the `p`-adic integers do. -/
theorem exists_isClosedEmbedding_nat_bool_iff :
    (∃ f : X → (ℕ → Bool), IsClosedEmbedding f) ↔
      CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧ TotallyDisconnectedSpace X := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨hf.compactSpace, hf.isEmbedding.t2Space, hf.isEmbedding.secondCountableTopology,
      hf.isEmbedding.isTotallyDisconnected_range.1
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  · rintro ⟨_, _, _, _⟩
    obtain ⟨f, hf⟩ := (exists_isEmbedding_nat_bool_iff (X := X)).2
      ⟨inferInstance, inferInstance, inferInstance⟩
    exact ⟨f, hf.continuous.isClosedEmbedding hf.injective⟩

/-- A power `ι → Bool` of the two-point discrete space embeds into Cantor space `ℕ → Bool` if and
only if the index type `ι` is countable. So `ℝ → Bool` does not embed, although it is compact,
Hausdorff and totally disconnected: it is not first countable. -/
theorem exists_isEmbedding_pi_bool_nat_bool_iff {ι : Type*} :
    (∃ f : (ι → Bool) → (ℕ → Bool), IsEmbedding f) ↔ Countable ι := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have := hf.secondCountableTopology
    simpa [countable_univ_iff, (inferInstance : NontrivialTopology Bool)] using
      (firstCountableTopology_pi_iff (π := fun _ : ι ↦ Bool)).1 inferInstance |>.2
  · exact exists_isEmbedding_nat_bool_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩

end TauCeti
