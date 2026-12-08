/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Embeddings into Cantor space

A topological space embeds into `ℕ → Bool` precisely when it is T₀, second countable,
and zero dimensional. Empty spaces are included.
-/

public section

open Set Filter Topology TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Zero dimensionality pulls back along a topology inducing map. -/
theorem zeroDimensionalSpace_of_isInducing [ZeroDimensionalSpace Y] {f : X → Y}
    (hf : IsInducing f) : ZeroDimensionalSpace X := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (hf.isTopologicalBasis (isTopologicalBasis_isClopen (X := Y)))
  rintro _ ⟨s, hs, rfl⟩
  exact hs.preimage hf.continuous

/-- A second countable zero dimensional space has a sequence of clopens forming a basis. -/
theorem exists_seq_clopen_basis [SecondCountableTopology X] [ZeroDimensionalSpace X] :
    ∃ b : ℕ → Set X, (∀ n, IsClopen (b n)) ∧ IsTopologicalBasis (range b) := by
  classical
  obtain ⟨s, hs, hsc, hsb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  have hb : IsTopologicalBasis (insert ∅ s) :=
    hsb.of_isOpen_of_subset (by
      intro U hU
      rcases mem_insert_iff.mp hU with rfl | hU
      · exact isOpen_empty
      · exact (hs hU).isOpen) (subset_insert _ _)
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

open Classical in
/-- Clopen basis coordinates induce the original topology. -/
theorem isInducing_clopen_basis {b : ℕ → Set X} (hc : ∀ n, IsClopen (b n))
    (hb : IsTopologicalBasis (range b)) :
    IsInducing (fun x n ↦ decide (x ∈ b n)) := by
  classical
  let f : X → (ℕ → Bool) := fun x n ↦ decide (x ∈ b n)
  have hf : Continuous f := by
    refine continuous_pi fun n ↦ ?_
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_isOpen_fiber]
    rintro ⟨⟩
    · convert (hc n).compl.isOpen using 1
      ext x
      simp [f]
    · convert (hc n).isOpen using 1
      ext x
      simp [f]
  refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm (hf.tendsto x).le_comap ?_
  refine hb.nhds_hasBasis.ge_iff.mpr ?_
  rintro U ⟨⟨n, rfl⟩, hx⟩
  have ho : IsOpen {z : ℕ → Bool | z n = true} := by
    convert (isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply n : Continuous (fun z : ℕ → Bool ↦ z n)) using 1
    ext z
    simp
  have hn : {z : ℕ → Bool | z n = true} ∈ 𝓝 (f x) :=
    ho.mem_nhds (by simpa [f] using hx)
  have hp : f ⁻¹' {z : ℕ → Bool | z n = true} ∈ comap f (𝓝 (f x)) :=
    preimage_mem_comap hn
  simpa [f] using hp

/-- Every second countable zero dimensional space has a map inducing its topology from Cantor. -/
theorem exists_isInducing_cantor [SecondCountableTopology X] [ZeroDimensionalSpace X] :
    ∃ f : X → (ℕ → Bool), IsInducing f := by
  obtain ⟨b, hc, hb⟩ := exists_seq_clopen_basis (X := X)
  exact ⟨_, isInducing_clopen_basis hc hb⟩

/-- A space embeds into Cantor space iff it is T₀, second countable, and zero dimensional. -/
theorem exists_isEmbedding_cantor_iff :
    (∃ f : X → (ℕ → Bool), IsEmbedding f) ↔
      T0Space X ∧ SecondCountableTopology X ∧ ZeroDimensionalSpace X := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨hf.t0Space, hf.secondCountableTopology,
      zeroDimensionalSpace_of_isInducing hf.isInducing⟩
  · rintro ⟨h0, h2, hz⟩
    let := h0
    let := h2
    let := hz
    obtain ⟨f, hf⟩ := exists_isInducing_cantor (X := X)
    exact ⟨f, hf.isEmbedding⟩

end TauCeti
