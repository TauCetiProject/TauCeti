/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Completion

/-!
# The cardinality of a completion

Let `α` be a uniform space whose uniformity is countably generated, and let `s` be a dense subset
of cardinality at most `c`. Each point of the separated completion of `α` is the limit of a sequence
in `s`, so the completion has cardinality at most `c ^ ℵ₀`. If `κ` is a strong limit cardinal and
`ℵ₀ ≤ c < κ`, then the completion has cardinality less than `κ`.

A first-countable uniform additive group has a countably generated uniformity, so both bounds apply
to it.

## Main results

* `TauCeti.DenseRange.lift_mk_le_pow_aleph0`: a Hausdorff Fréchet-Urysohn space has cardinality at
  most `#A ^ ℵ₀` if a map from `A` to it has dense range.
* `TauCeti.UniformSpace.Completion.mk_le_pow_aleph0`: the bound for a completion.
* `TauCeti.UniformSpace.Completion.mk_lt_of_isStrongLimit`: the bound below a strong limit.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 4.3.
-/

public section

universe u v

open Cardinal Filter Topology Uniformity

/-- The uniformity of a separated completion is countably generated if the uniformity of the space
is. -/
instance (α : Type*) [UniformSpace α]
    [(𝓤 α).IsCountablyGenerated] : (𝓤 (UniformSpace.Completion α)).IsCountablyGenerated := by
  obtain ⟨V, hV⟩ := (𝓤 α).exists_antitone_basis
  have : (𝓤 (CauchyFilter α)).IsCountablyGenerated :=
    (CauchyFilter.basis_uniformity hV.toHasBasis).isCountablyGenerated
  change (Filter.map (Prod.map SeparationQuotient.mk SeparationQuotient.mk)
    (𝓤 (CauchyFilter α))).IsCountablyGenerated
  infer_instance

namespace TauCeti

/-- A Hausdorff Fréchet-Urysohn space that receives a map with dense range from `A` has cardinality
at most `#A ^ ℵ₀`. -/
theorem DenseRange.lift_mk_le_pow_aleph0 {X : Type u} {A : Type v} [TopologicalSpace X] [T2Space X]
    [FrechetUrysohnSpace X] {f : A → X} (hf : DenseRange f) :
    Cardinal.lift.{v} #X ≤ Cardinal.lift.{u} #A ^ ℵ₀ := by
  have h (x : X) : ∃ a : ℕ → A, Tendsto (f ∘ a) atTop (𝓝 x) := by
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (hf x)
    choose a ha using hy
    exact ⟨a, by rwa [show f ∘ a = y from funext ha]⟩
  choose a ha using h
  have hinj : Function.Injective a := fun x y hxy ↦ tendsto_nhds_unique (ha x) (hxy ▸ ha y)
  simpa [mk_arrow] using lift_mk_le_lift_mk_of_injective hinj

namespace UniformSpace.Completion

variable {α : Type u} [UniformSpace α] [(𝓤 α).IsCountablyGenerated] {s : Set α} {c κ : Cardinal.{u}}

/-- **Cardinality of a completion.** If the uniformity of `α` is countably generated and `s` is a
dense subset of cardinality at most `c`, then the separated completion of `α` has cardinality at
most `c ^ ℵ₀`. -/
theorem mk_le_pow_aleph0 (hs : Dense s) (hsc : #s ≤ c) : #(UniformSpace.Completion α) ≤ c ^ ℵ₀ := by
  have h : DenseRange (fun x : s ↦ ((x : α) : UniformSpace.Completion α)) :=
    UniformSpace.Completion.denseRange_coe.comp hs.denseRange_subtypeVal
      (UniformSpace.Completion.continuous_coe α)
  have := DenseRange.lift_mk_le_pow_aleph0 h
  rw [Cardinal.lift_id, Cardinal.lift_id] at this
  exact this.trans (power_le_power_right hsc)

/-- If the uniformity of `α` is countably generated and `s` is a dense subset of cardinality at
most `c`, where `ℵ₀ ≤ c` and `c` is less than a strong limit cardinal `κ`, then the separated
completion of `α` has cardinality less than `κ`. -/
theorem mk_lt_of_isStrongLimit (hs : Dense s) (hsc : #s ≤ c) (hc : ℵ₀ ≤ c)
    (hκ : κ.IsStrongLimit) (hcκ : c < κ) : #(UniformSpace.Completion α) < κ :=
  calc #(UniformSpace.Completion α) ≤ c ^ ℵ₀ := mk_le_pow_aleph0 hs hsc
    _ ≤ c ^ c := power_le_power_left (aleph0_pos.trans_le hc).ne' hc
    _ = 2 ^ c := power_self_eq hc
    _ < κ := hκ.isStrongPrelimit hcκ

end UniformSpace.Completion

end TauCeti
