/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sequences.Small
public import TauCeti.Topology.UniformSpace.Completion.Basic

/-!
# The cardinality of a completion

Let `α` be a uniform space and `s` a dense subset of it. If the uniformity of `α` is countably
generated, then each point of the separated completion of `α` is the limit of a sequence in `s`,
so the completion has cardinality at most `c ^ ℵ₀` whenever `#s ≤ c`. For an arbitrary uniform
space, if `κ` is a strong limit cardinal and `#s < κ`, then the completion has cardinality less
than `κ`, because a point of a Hausdorff space is determined by the trace of its neighbourhood
filter on a dense subset.

A first-countable uniform additive group has a countably generated uniformity, so both bounds apply
to it.

## Main results

* `Dense.mk_completion_le_pow_aleph0`: the bound `c ^ ℵ₀` for a countably generated uniformity.
* `Dense.mk_completion_lt_of_isStrongLimit`: the bound below a strong limit.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 4.3.
-/

public section

universe u

open Cardinal Filter Topology Uniformity UniformSpace

variable {α : Type u} [UniformSpace α] {s : Set α} {c κ : Cardinal.{u}}

/-- **Cardinality of a completion.** If the uniformity of `α` is countably generated and `s` is a
dense subset of cardinality at most `c`, then the separated completion of `α` has cardinality at
most `c ^ ℵ₀`. -/
theorem Dense.mk_completion_le_pow_aleph0 [(𝓤 α).IsCountablyGenerated] (hs : Dense s)
    (hsc : #s ≤ c) : #(Completion α) ≤ c ^ ℵ₀ := by
  have h : DenseRange (fun x : s ↦ ((x : α) : Completion α)) :=
    Completion.denseRange_coe.comp hs.denseRange_subtypeVal (Completion.continuous_coe α)
  have := h.lift_mk_le_pow_aleph0
  rw [Cardinal.lift_id, Cardinal.lift_id] at this
  exact this.trans (power_le_power_right hsc)

/-- If `s` is a dense subset of `α` of cardinality less than a strong limit cardinal `κ`, then the
separated completion of `α` has cardinality less than `κ`. -/
theorem Dense.mk_completion_lt_of_isStrongLimit (hs : Dense s) (hκ : κ.IsStrongLimit)
    (hsκ : #s < κ) : #(Completion α) < κ := by
  have h : DenseRange (fun x : s ↦ ((x : α) : Completion α)) :=
    Completion.denseRange_coe.comp hs.denseRange_subtypeVal (Completion.continuous_coe α)
  have hinj : Function.Injective
      (fun y : Completion α ↦ (comap (fun x : s ↦ ((x : α) : Completion α)) (𝓝 y)).sets) := by
    intro y z hyz
    have hyz' := filter_eq hyz
    have : (comap (fun x : s ↦ ((x : α) : Completion α)) (𝓝 y)).NeBot :=
      comap_neBot fun _ ht ↦ h.mem_nhds ht
    exact tendsto_nhds_unique tendsto_comap (tendsto_iff_comap.2 hyz'.le)
  refine (mk_le_of_injective hinj).trans_lt ?_
  rw [mk_set, mk_set]
  exact hκ.isStrongPrelimit (hκ.isStrongPrelimit hsκ)
