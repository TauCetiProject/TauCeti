/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Separation.Basic
import TauCeti.Order.Filter.AtTopBot.Lift
import TauCeti.Order.Filter.Cofinite.Basic

/-!
# Lifting a convergent family along a map

A family `g : ι → N` converges to `n₀` along the cofinite filter when all but finitely many of its
members lie in any given neighbourhood of `n₀`. This file shows that a map which carries the
neighbourhood filter of `m₀` into that of `n₀` lifts such a family, when it is valued in the range
of the map, to one converging to `m₀`: the lift can be chosen convergent, not merely made to
exist.

**Openness is not the hypothesis, and would not suffice on its own.** `IsOpenMap φ` puts the image
of a neighbourhood of `m₀` around `φ m₀`, which is a neighbourhood of `n₀` only when `φ m₀ = n₀`.
The hypothesis used here is `𝓝 n₀ ≤ Filter.map φ (𝓝 m₀)`, which is exactly what the proof consumes;
a zero-preserving open surjection — an `A`-linear map, say — is one way to supply it, and that is
the form `TauCeti.Huber` uses it in.

That the lifts exist pointwise is only the range hypothesis. The content is that they can be chosen
*uniformly enough to still converge*, and this genuinely needs a construction: choosing a preimage
of `g α` for each `α` independently can leave the lifts spread out even when the `g α` collapse to
`n₀`. The fix is to choose the preimage of `g α` from a neighbourhood whose index grows with `α`,
so that convergence is forced by the choice rather than hoped for.

## Main results

* `exists_lift_tendsto_nhds_of_tendsto_atTop`: the lifting statement along any filter for which
  some function to `ℕ` tends to infinity.
* `exists_lift_tendsto_cofinite_nhds`: the lifting statement along the cofinite filter.
* `exists_lift_tendsto_cofinite_nhds_of_map_eq`: the lifting statement for an arbitrary index type,
  if the map carries the neighbourhood filter of `m₀` onto that of `n₀` and the target is T₁. The
  neighbourhood filter of `m₀` must be countably generated here too.

## Implementation notes

The proof applies `TauCeti.exists_lift_eventually_mem_of_tendsto_atTop` to an antitone basis
of `𝓝 m₀`, supplied by `Filter.exists_antitone_basis`. The filter inequality gives the required
image condition for each basis member. No algebraic structure is used.
-/

namespace TauCeti

open Filter Topology Set

public section

variable {ι : Type*} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **A convergent family lifts to a convergent family**, along any filter `l` for which some
function `r : ι → ℕ` tends to infinity. If `φ` carries the neighbourhood filter of `m₀` into that of
`n₀`, then any family valued in the range of `φ` and tending to `n₀` along `l` has a `φ`-preimage
family tending to `m₀` along `l`. -/
theorem exists_lift_tendsto_nhds_of_tendsto_atTop {l : Filter ι} {r : ι → ℕ}
    (hr : Tendsto r l atTop) {m₀ : M} {n₀ : N} [(𝓝 m₀).IsCountablyGenerated]
    (φ : M → N) (hmap : 𝓝 n₀ ≤ Filter.map φ (𝓝 m₀)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : Tendsto g l (𝓝 n₀)) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ Tendsto f l (𝓝 m₀) := by
  obtain ⟨V, hV⟩ := (𝓝 m₀).exists_antitone_basis
  have hVmem : ∀ i, φ '' V i ∈ 𝓝 n₀ := fun i ↦ hmap (Filter.image_mem_map (hV.mem i))
  obtain ⟨f, hf, hbound⟩ := exists_lift_eventually_mem_of_tendsto_atTop hr φ
    (fun i _ ↦ V i) (fun _ ↦ hV.antitone) g hrange
    (fun i ↦ hg.eventually_mem (hVmem i))
  exact ⟨f, hf, hV.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ hbound i⟩

/-- **A convergent family lifts to a convergent family**, for the cofinite filter on a countable
type. If `φ` carries the neighbourhood filter
of `m₀` into that of `n₀`, then any family valued in the range of `φ` and tending to `n₀`
cofinitely has a `φ`-preimage family tending to `m₀` cofinitely.

Pointwise lifting is the range hypothesis alone; the statement is that a *single* choice of lifts
can be made to converge. Note that `IsOpenMap φ` supplies the filter hypothesis only together with
`φ m₀ = n₀`; openness by itself places the images around `φ m₀`, not around `n₀`.

**Two countability hypotheses are used**, and both are instance arguments rather than
explicit ones. `[(𝓝 m₀).IsCountablyGenerated]` is what produces the antitone basis the lifts are
drawn from, and `[Countable ι]` is what supplies the injection
`ι ↪ ℕ` that caps the construction. Neither is bookkeeping: without the first there is no
sequence of neighbourhoods to index, and without the second the cap has nothing to grow along. The
second one can be dropped if `N` is a T₁ space and the filter hypothesis is strengthened to the
equality `Filter.map φ (𝓝 m₀) = 𝓝 n₀`, see
`TauCeti.exists_lift_tendsto_cofinite_nhds_of_map_eq`. -/
theorem exists_lift_tendsto_cofinite_nhds [Countable ι] {m₀ : M} {n₀ : N}
    [(𝓝 m₀).IsCountablyGenerated]
    (φ : M → N) (hmap : 𝓝 n₀ ≤ Filter.map φ (𝓝 m₀)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : Tendsto g (Filter.cofinite : Filter ι) (𝓝 n₀)) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ Tendsto f (Filter.cofinite : Filter ι) (𝓝 m₀) := by
  obtain ⟨r, hr⟩ := exists_injective_nat ι
  exact exists_lift_tendsto_nhds_of_tendsto_atTop
    (Nat.cofinite_eq_atTop ▸ hr.tendsto_cofinite) φ hmap g hrange hg

/-- **Lifting without countability of the index type.** If `φ` maps the neighbourhood filter of `m₀`
onto that of `n₀` and `N` is a T₁ space, then the index type in
`TauCeti.exists_lift_tendsto_cofinite_nhds` may be arbitrary. The neighbourhood filter of `m₀` must
still be countably generated. Indeed all but countably many members
of the family are then equal to `n₀`, and these can be lifted to `m₀`. -/
theorem exists_lift_tendsto_cofinite_nhds_of_map_eq {m₀ : M} {n₀ : N} [T1Space N]
    [(𝓝 m₀).IsCountablyGenerated] (φ : M → N) (hmap : Filter.map φ (𝓝 m₀) = 𝓝 n₀) (g : ι → N)
    (hrange : ∀ α, g α ∈ range φ) (hg : Tendsto g (Filter.cofinite : Filter ι) (𝓝 n₀)) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ Tendsto f (Filter.cofinite : Filter ι) (𝓝 m₀) := by
  classical
  have : (𝓝 n₀).IsCountablyGenerated := hmap ▸ inferInstance
  have hφ : φ m₀ = n₀ := by
    have h := Filter.map_mono (m := φ) (pure_le_nhds m₀)
    rw [Filter.map_pure, hmap] at h
    exact pure_le_nhds_iff.mp h
  have : Countable {α | g α ≠ n₀} := by
    simpa [ker_nhds, Set.compl_def] using hg.countable_compl_preimage_ker.to_subtype
  obtain ⟨f, hf, hf₀⟩ := exists_lift_tendsto_cofinite_nhds φ hmap.ge
    (fun α : {α | g α ≠ n₀} ↦ g α) (fun α ↦ hrange α)
    (hg.comp Subtype.val_injective.tendsto_cofinite)
  refine ⟨Function.extend Subtype.val f fun _ ↦ m₀, fun α ↦ ?_,
    hf₀.extend_cofinite _ (pure_le_nhds m₀)⟩
  by_cases h : g α = n₀
  · rw [Function.extend_apply' _ _ _ fun ⟨β, hβ⟩ ↦ β.property (hβ ▸ h), hφ, h]
  · exact (congrArg φ (Subtype.val_injective.extend_apply f _ ⟨α, h⟩)).trans (hf ⟨α, h⟩)

end

end TauCeti
