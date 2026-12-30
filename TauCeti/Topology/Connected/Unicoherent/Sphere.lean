/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Sphere.LocallyPathConnected
import TauCeti.Topology.Connected.Unicoherent.SimplyConnected

/-!
# Spheres of dimension at least two are unicoherent

A sphere of nonnegative radius in a real normed space of rank greater than two is unicoherent,
because it is simply connected and locally path-connected. In particular the unit sphere `Sⁿ` of
`ℝⁿ⁺¹` is unicoherent for `2 ≤ n`. The bound on the dimension is sharp: the circle is not
unicoherent, see `TauCeti.not_unicoherentSpace_circle`.

## Main statements

* `TauCeti.unicoherentSpace_sphere`: spheres of nonnegative radius in a real normed space of rank
  greater than two are unicoherent.
* `TauCeti.unicoherentSpace_sphere_euclideanSpace`: the case of `Sⁿ` for `2 ≤ n`.

## References

* The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, sphere
-/

public section

open Metric

namespace TauCeti

/-- A sphere of nonnegative radius in a real normed space of rank greater than two is
unicoherent. The space may be infinite-dimensional. -/
theorem unicoherentSpace_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 2 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 ≤ r) : UnicoherentSpace (sphere c r) := by
  have := simplyConnectedSpace_sphere h c hr
  have := locallyPathConnectedSpace_sphere c r
  infer_instance

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` is unicoherent for `2 ≤ n`. -/
theorem unicoherentSpace_sphere_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    UnicoherentSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have h : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact unicoherentSpace_sphere (by exact_mod_cast Module.lt_rank_of_lt_finrank h) 0 zero_le_one

end TauCeti
