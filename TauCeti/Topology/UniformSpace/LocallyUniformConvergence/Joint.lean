/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Joint convergence in the index and the point

A family of maps `F i` converges *jointly* to `f` along `l` if `F i y → f x` as `i → l` and `y → x`,
for every `x`. The limit of such a family is continuous, even if the maps `F i` are not, and the
convergence is locally uniform. For a continuous limit the two modes of convergence are equivalent
(`IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn`); here the continuity is a
conclusion.

## Main results

* `TauCeti.continuous_of_forall_tendsto_prod_nhds`: a joint limit is continuous.
* `TauCeti.tendstoLocallyUniformly_of_forall_tendsto_prod_nhds`: joint convergence is locally
  uniform.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {ι α β : Type*} [TopologicalSpace α] {F : ι → α → β} {f : α → β} {l : Filter ι}

/-- **A joint limit is continuous**: if `F i y → f x` as `i → l` and `y → x`, for every `x`, then
`f` is continuous. The maps `F i` need not be continuous. -/
theorem continuous_of_forall_tendsto_prod_nhds [TopologicalSpace β] [RegularSpace β] [l.NeBot]
    (h : ∀ x, Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦
    (closed_nhds_basis (f x)).tendsto_right_iff.2 fun V hV ↦ ?_
  have hx : ∀ᶠ q : α × ι in 𝓝 x ×ˢ l, F q.2 q.1 ∈ V :=
    tendsto_prod_swap.eventually ((h x).eventually hV.1)
  filter_upwards [hx.curry] with y hy
  exact hV.2.mem_of_tendsto ((h y).comp (tendsto_id.prodMk tendsto_const_nhds)) hy

/-- **Joint convergence is locally uniform**: if `F i y → f x` as `i → l` and `y → x`, for every
`x`, then `F i → f` locally uniformly. -/
theorem tendstoLocallyUniformly_of_forall_tendsto_prod_nhds [UniformSpace β]
    (h : ∀ x, Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformly F f l := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun u _ x ↦ ⟨univ, univ_mem, eventually_bot⟩
  · rw [← tendstoLocallyUniformlyOn_univ,
      isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (continuous_of_forall_tendsto_prod_nhds h).continuousOn]
    exact fun x _ ↦ h x

end TauCeti
