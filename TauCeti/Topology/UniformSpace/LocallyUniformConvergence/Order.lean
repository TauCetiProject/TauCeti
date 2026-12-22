/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence on a linear order

On a linear order, functions converging uniformly on every interval `(-∞, b]` converge locally
uniformly. Paths of stochastic processes are often controlled up to each finite horizon; this
passes to the locally uniform convergence under which continuity, and the property of being
càdlàg, are inherited by the limit (`TendstoLocallyUniformly.continuous`,
`TendstoLocallyUniformly.isCadlag`).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- On a linear order, uniform convergence on every interval `(-∞, b]` implies locally uniform
convergence. The order may have a greatest element. -/
@[to_dual
/-- On a linear order, uniform convergence on every interval `[b, ∞)` implies locally uniform
convergence. The order may have a least element. -/]
theorem tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic {ι X Y : Type*}
    [TopologicalSpace X] [LinearOrder X] [ClosedIciTopology X] [UniformSpace Y]
    {F : ι → X → Y} {f : X → Y} {l : Filter ι} (h : ∀ b, TendstoUniformlyOn F f l (Iic b)) :
    TendstoLocallyUniformly F f l := by
  intro u hu x
  obtain ⟨b, hb⟩ : ∃ b, Iic b ∈ 𝓝 x := by
    rcases isTop_or_exists_gt x with hx | ⟨b, hb⟩
    · exact ⟨x, by simp [hx.Iic_eq]⟩
    · exact ⟨b, Iic_mem_nhds hb⟩
  exact ⟨Iic b, hb, h b u hu⟩

end TauCeti
