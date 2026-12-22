/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity and change of base point for the Gromov product

The Gromov product `(y | z)_x = (d(x, y) + d(x, z) - d(y, z)) / 2` of a pseudometric space is
continuous in its three arguments, and `1`-Lipschitz in each of them separately. The bound for the
base point has a sharper form: `(y | z)_x` exceeds `(y | z)_w` by at most `d(x, w)`. When `w` lies
between `y` and `z`, that is when `(y | z)_w = 0`, it says that the Gromov product `(y | z)_x` is
at most the distance from `x` to `w`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Chapter 11.
-/

public section

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Gromov products are continuous functions of the base point and of the two other points. -/
@[fun_prop]
theorem _root_.Continuous.gromovProduct {T : Type*} [TopologicalSpace T] {f g h : T → X}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t ↦ gromovProduct (f t) (g t) (h t) := by
  simp only [gromovProduct_eq]
  fun_prop

/-- Gromov products of functions continuous on a set are continuous on that set. -/
@[fun_prop]
theorem _root_.ContinuousOn.gromovProduct {T : Type*} [TopologicalSpace T] {f g h : T → X}
    {s : Set T} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun t ↦ gromovProduct (f t) (g t) (h t)) s := by
  simp only [gromovProduct_eq]
  fun_prop

/-- An isometry preserves Gromov products. -/
theorem _root_.Isometry.gromovProduct_eq {f : X → Y} (hf : Isometry f) (x y z : X) :
    gromovProduct (f x) (f y) (f z) = gromovProduct x y z := by
  simp only [Metric.gromovProduct_eq, hf.dist_eq]

/-- The Gromov product `(y | z)_x` vanishes exactly when `x` lies between `y` and `z`. -/
theorem gromovProduct_eq_zero_iff {x y z : X} :
    gromovProduct x y z = 0 ↔ dist y x + dist x z = dist y z := by
  grind [gromovProduct_eq, dist_comm]

/-- Moving the base point from `w` to `x` increases the Gromov product by at most `d(x, w)`. -/
theorem gromovProduct_le_dist_add_gromovProduct (x w y z : X) :
    gromovProduct x y z ≤ dist x w + gromovProduct w y z := by
  grind [gromovProduct_eq, dist_triangle x w y, dist_triangle x w z]

/-- The Gromov product is `1`-Lipschitz in the base point. -/
theorem abs_gromovProduct_sub_gromovProduct_le_dist_basepoint (x w y z : X) :
    |gromovProduct x y z - gromovProduct w y z| ≤ dist x w := by
  rw [abs_sub_le_iff]
  grind [gromovProduct_le_dist_add_gromovProduct x w y z,
    gromovProduct_le_dist_add_gromovProduct w x y z, dist_comm]

/-- The Gromov product is `1`-Lipschitz in its last argument. By `Metric.gromovProduct_comm` it is
also `1`-Lipschitz in its second argument. -/
theorem abs_gromovProduct_sub_gromovProduct_le_dist_right (x y z z' : X) :
    |gromovProduct x y z - gromovProduct x y z'| ≤ dist z z' := by
  rw [abs_sub_le_iff]
  grind [gromovProduct_eq, dist_comm, dist_triangle x z z', dist_triangle x z' z,
    dist_triangle y z z', dist_triangle y z' z]

end Metric
