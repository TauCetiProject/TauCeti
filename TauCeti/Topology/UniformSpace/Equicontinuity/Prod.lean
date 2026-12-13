/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs

/-!
# Uniform equicontinuity of pairs, differences and slices

This file records three ways of producing uniformly equicontinuous families.

* Two uniformly equicontinuous families `F` and `G` with the same index set give the uniformly
  equicontinuous family of pairs `i ↦ (b ↦ (F i b, G i b))` (`UniformEquicontinuous.prodMk`), and,
  in a uniform group, the family of quotients `i ↦ F i / G i` (`UniformEquicontinuous.div`), or of
  differences `i ↦ F i - G i` in a uniform additive group (`UniformEquicontinuous.sub`).
* The slices `a ↦ (b ↦ f (a, b))` of a uniformly continuous map `f` on a product form a uniformly
  equicontinuous family (`UniformContinuous.uniformEquicontinuous_curry`): two points of the second
  factor that are close stay close after pairing them with the same point of the first factor,
  whatever that point is. A continuous map with compact support on a product of metric spaces,
  for instance, is uniformly continuous.
-/

public section

open Filter Set

open scoped Uniformity

variable {ι α β γ : Type*} [UniformSpace α] [UniformSpace β] [UniformSpace γ]

/-- **Pairs of uniformly equicontinuous families.** If `F` and `G` are uniformly equicontinuous
families indexed by the same set, so is the family of pairs `b ↦ (F i b, G i b)`. -/
theorem UniformEquicontinuous.prodMk {F : ι → β → α} {G : ι → β → γ}
    (hF : UniformEquicontinuous F) (hG : UniformEquicontinuous G) :
    UniformEquicontinuous fun i b ↦ (F i b, G i b) := by
  intro U hU
  rw [uniformity_prod, mem_inf_iff] at hU
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hU
  obtain ⟨A, hA, hAt⟩ := mem_comap.1 ht₁
  obtain ⟨B, hB, hBt⟩ := mem_comap.1 ht₂
  filter_upwards [hF A hA, hG B hB] with xy h₁ h₂ i
  exact ⟨hAt (h₁ i), hBt (h₂ i)⟩

/-- **Quotients of uniformly equicontinuous families.** In a uniform group, the quotient
`b ↦ F i b / G i b` of two uniformly equicontinuous families is uniformly equicontinuous. -/
@[to_additive /-- **Differences of uniformly equicontinuous families.** In a uniform additive
group, the difference `b ↦ F i b - G i b` of two uniformly equicontinuous families is uniformly
equicontinuous. -/]
theorem UniformEquicontinuous.div {E : Type*} [UniformSpace E] [Group E] [IsUniformGroup E]
    {F G : ι → β → E} (hF : UniformEquicontinuous F) (hG : UniformEquicontinuous G) :
    UniformEquicontinuous fun i b ↦ F i b / G i b :=
  fun _ hU ↦ hF.prodMk hG _ (uniformContinuous_div hU)

/-- **The slices of a uniformly continuous map are uniformly equicontinuous.** If `f` is
uniformly continuous on `α × β`, then the maps `b ↦ f (a, b)`, for `a ∈ α`, form a uniformly
equicontinuous family. -/
theorem UniformContinuous.uniformEquicontinuous_curry {f : α × β → γ} (hf : UniformContinuous f) :
    UniformEquicontinuous (Function.curry f) := by
  intro U hU
  have hS : {p : (α × β) × α × β | (f p.1, f p.2) ∈ U} ∈ 𝓤 (α × β) := hf hU
  rw [uniformity_prod, mem_inf_iff] at hS
  obtain ⟨t₁, ht₁, t₂, ht₂, hS⟩ := hS
  obtain ⟨A, hA, hAt⟩ := mem_comap.1 ht₁
  obtain ⟨B, hB, hBt⟩ := mem_comap.1 ht₂
  filter_upwards [hB] with xy hxy a
  -- The pair `((a, x), (a, y))` is close in the first factor because its two first coordinates
  -- agree, and in the second factor because `(x, y)` is.
  have hmem : ((a, xy.1), (a, xy.2)) ∈ t₁ ∩ t₂ :=
    ⟨hAt (refl_mem_uniformity hA), hBt hxy⟩
  rw [← hS] at hmem
  exact hmem

end
