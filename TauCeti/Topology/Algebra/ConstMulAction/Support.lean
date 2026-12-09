/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Translates of compactly supported functions under properly discontinuous actions

Let a group `G` act properly discontinuously on a weakly locally compact space `T`. For a function
`h` on `T` with compact support, the translates `x ↦ h (g • x)`, `g ∈ G`, have locally finite
supports: the support of `x ↦ h (g • x)` lies in `g⁻¹ • tsupport h`, and these translates of a
compact set are locally finite (`TauCeti.locallyFinite_smul_of_isCompact`). Near each point only
finitely many translates are nonzero, so the orbit sum `x ↦ ∑' g, h (g • x)` is locally a finite
sum; this is how a compactly supported function on `T` is periodized to a `G`-invariant one.

## Main results

* `TauCeti.locallyFinite_support_comp_smul`: the supports of the translates of a compactly
  supported function form a locally finite family.
* `TauCeti.exists_finset_eventually_tsum_eq_sum_comp_smul`: near each point, the orbit sum of a
  compactly supported function is a finite sum over a fixed finite set of group elements.
-/

public section

namespace TauCeti

open Filter Topology
open scoped Pointwise

variable {G T M : Type*} [TopologicalSpace T] [Group G] [MulAction G T]
  [ProperlyDiscontinuousSMul G T] [WeaklyLocallyCompactSpace T]

/-- Under a properly discontinuous action of a group on a weakly locally compact space, the
supports of the translates `x ↦ h (g • x)` of a compactly supported function `h` form a locally
finite family. -/
theorem locallyFinite_support_comp_smul [Zero M] {h : T → M}
    (hh : HasCompactSupport h) : LocallyFinite fun g : G ↦ Function.support fun x ↦ h (g • x) :=
  ((locallyFinite_smul_of_isCompact hh.isCompact).comp_injective inv_injective).subset
    fun g x hx ↦ ⟨g • x, subset_tsupport _ hx, inv_smul_smul g x⟩

/-- Under a properly discontinuous action of a group on a weakly locally compact space, the orbit
sum `x ↦ ∑' g, h (g • x)` of a compactly supported function `h` agrees near each point with a
finite sum over a fixed finite set of group elements, outside of which every translate vanishes
near that point. -/
theorem exists_finset_eventually_tsum_eq_sum_comp_smul [AddCommMonoid M] [TopologicalSpace M]
    {h : T → M} (hh : HasCompactSupport h) (x₀ : T) :
    ∃ s : Finset G, ∀ᶠ x in 𝓝 x₀, (∀ g ∉ s, h (g • x) = 0) ∧
      ∑' g : G, h (g • x) = ∑ g ∈ s, h (g • x) := by
  obtain ⟨s, hs⟩ := (locallyFinite_support_comp_smul (G := G) hh).exists_finset_support x₀
  refine ⟨s, hs.mono fun x hx ↦ ⟨fun g hg ↦ ?_, tsum_eq_sum fun g hg ↦ ?_⟩⟩ <;>
    exact Function.notMem_support.mp fun h' ↦ hg (hx h')

end TauCeti
