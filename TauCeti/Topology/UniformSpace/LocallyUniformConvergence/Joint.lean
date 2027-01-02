/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Joint convergence in the index and the point

A family of maps `F i` converges *jointly* to `f` along `l` if `F i y → f x` as `i → l` and `y → x`,
for every `x`. Such convergence is locally uniform, for every filter `l`. If `l` is not the trivial
filter, then the limit is also continuous, even if the maps `F i` are not
(`TauCeti.continuousOn_of_tendsto_prod`). For a limit that is known to be continuous the two modes
of convergence are equivalent
(`IsOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn`).

## Main results

* `TauCeti.tendstoLocallyUniformly_of_forall_tendsto_prod_nhds`: joint convergence is locally
  uniform.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **Joint convergence is locally uniform**: if `F i y → f x` as `i → l` and `y → x`, for every
`x`, then `F i → f` locally uniformly. -/
theorem tendstoLocallyUniformly_of_forall_tendsto_prod_nhds {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι}
    (h : ∀ x, Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformly F f l := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun u _ x ↦ ⟨univ, univ_mem, eventually_bot⟩
  · rw [← tendstoLocallyUniformlyOn_univ,
      isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (continuousOn_of_tendsto_prod fun x _ ↦ by simpa only [nhdsWithin_univ] using h x)]
    exact fun x _ ↦ h x

end TauCeti
