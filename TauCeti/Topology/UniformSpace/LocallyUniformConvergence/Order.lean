/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence from uniform convergence on order intervals

On a preorder with a topology in which every point has a neighborhood bounded above
(`BoundedLENhdsClass`), functions converging uniformly on every interval `(-∞, b]` converge locally
uniformly. This covers the linear orders in which the intervals `[a, ∞)` are closed, in particular
those with the order topology, and their finite products. Paths of stochastic processes are often
controlled up to each finite horizon; this passes to the locally uniform convergence under which
the limit inherits continuity (`TendstoLocallyUniformly.continuous`) and, for values in a complete
space, the property of being càdlàg (`TendstoLocallyUniformly.isCadlag`).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- If every point has a neighborhood bounded above, as in a linear order with the order topology,
then uniform convergence on every interval `(-∞, b]` implies locally uniform convergence. The order
may have a greatest element. -/
@[to_dual
/-- If every point has a neighborhood bounded below, as in a linear order with the order topology,
then uniform convergence on every interval `[b, ∞)` implies locally uniform convergence. The order
may have a least element. -/]
theorem tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic {ι X Y : Type*}
    [TopologicalSpace X] [Preorder X] [BoundedLENhdsClass X] [UniformSpace Y]
    {F : ι → X → Y} {f : X → Y} {l : Filter ι} (h : ∀ b, TendstoUniformlyOn F f l (Iic b)) :
    TendstoLocallyUniformly F f l := by
  intro u hu x
  obtain ⟨b, hb⟩ := isBounded_le_nhds x
  exact ⟨Iic b, hb, h b u hu⟩

end TauCeti
