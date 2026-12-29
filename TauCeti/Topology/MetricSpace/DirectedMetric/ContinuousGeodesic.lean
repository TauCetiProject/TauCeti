/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuous directed geodesics through a prescribed point

Suppose every continuous real path joining two given endpoints is a directed geodesic.
Then for any strictly intermediate time and any prescribed position, there is a continuous
geodesic joining the endpoints that passes through that position at that time.
Lagrange interpolation gives a continuous path with the required three values.
-/

public section

open Set TauCeti

namespace Real

/-- If every continuous path between the endpoints is geodesic, a continuous geodesic
can pass through any prescribed point at an intermediate time. -/
theorem exists_continuous_isDirectedGeodesic_of_forall (x y z : ℝ)
    {e : ℝ × ℝ → ℝ × ℝ → EReal} {s r t : ℝ} (hr : r ∈ Ioo s t)
    (hgeo : ∀ γ : ℝ → ℝ, Continuous γ → γ s = x → γ t = y → IsDirectedGeodesic e γ s t) :
    ∃ γ : ℝ → ℝ, Continuous γ ∧ γ s = x ∧ γ t = y ∧ γ r = z ∧ IsDirectedGeodesic e γ s t := by
  have hm : StrictMono (![s, r, t] : Fin 3 → ℝ) :=
    (strictMono_vecEmpty.vecCons hr.2).vecCons hr.1
  let p := Lagrange.interpolate Finset.univ ![s, r, t] ![x, z, y]
  have heval (i : Fin 3) : p.eval (![s, r, t] i) = ![x, z, y] i :=
    Lagrange.eval_interpolate_at_node _ hm.injective.injOn (Finset.mem_univ i)
  exact ⟨_, p.continuous, heval 0, heval 2, heval 1,
    hgeo _ p.continuous (heval 0) (heval 2)⟩

end Real
