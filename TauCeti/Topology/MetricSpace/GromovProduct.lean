/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity, change of base point and invariance of the Gromov product

The Gromov product `(y | z)_x = (d(x, y) + d(x, z) - d(y, z)) / 2` of a pseudometric space is
continuous in its three arguments, and `1`-Lipschitz in each of them separately. In one-sided form,
the bound for the base point is `(y | z)_x ≤ d(x, w) + (y | z)_w`. When `w` lies between `y` and
`z`, that is when `(y | z)_w = 0`, it says that the Gromov product `(y | z)_x` is at most the
distance from `x` to `w`. In particular, whether a family of Gromov products tends to infinity does
not depend on the base point.

Isometries, and in particular isometric actions, preserve Gromov products. On the real line,
`(s | t)_p` is the distance from `p` to the interval between `s` and `t`, so the Gromov products of
two families that tend to `+∞` tend to infinity. Along a geodesic ray `ρ : ℝ≥0 → X` it follows that
`(ρ s | ρ t)_(ρ 0) = min s t`.

For any four points, `d(p, m) + (x | y)_m = (x | y)_p + (x | p)_m + (y | p)_m`. So `d(p, m)` is at
most slightly larger than `(x | y)_p` as soon as the products `(x | p)_m` and `(y | p)_m` are nearly
equal and one of them is small. Every preconnected set that contains `x` and `y` has a point `m` at
which these two products are equal.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Chapter 11.
-/

public section

namespace Metric

open Filter
open scoped NNReal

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

/-- An isometric equivalence preserves Gromov products. -/
@[simp]
theorem _root_.IsometryEquiv.gromovProduct_eq (e : X ≃ᵢ Y) (x y z : X) :
    gromovProduct (e x) (e y) (e z) = gromovProduct x y z :=
  e.isometry.gromovProduct_eq x y z

/-- An isometric scalar multiplication preserves Gromov products. -/
@[to_additive (attr := simp) /-- An isometric vector addition preserves Gromov products. -/]
theorem gromovProduct_smul_smul_smul {M : Type*} [SMul M X] [IsIsometricSMul M X] (m : M)
    (x y z : X) : gromovProduct (m • x) (m • y) (m • z) = gromovProduct x y z :=
  (isometry_smul X m).gromovProduct_eq x y z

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

/-- Whether the Gromov products of two families of points tend to infinity does not depend on the
base point. -/
theorem tendsto_gromovProduct_atTop_iff {ι : Type*} {l : Filter ι} {f g : ι → X} (p q : X) :
    Tendsto (fun i ↦ gromovProduct p (f i) (g i)) l atTop ↔
      Tendsto (fun i ↦ gromovProduct q (f i) (g i)) l atTop := by
  suffices H : ∀ p q : X, Tendsto (fun i ↦ gromovProduct p (f i) (g i)) l atTop →
      Tendsto (fun i ↦ gromovProduct q (f i) (g i)) l atTop from ⟨H p q, H q p⟩
  exact fun p q h ↦ tendsto_atTop_mono
    (fun i ↦ neg_add_le_iff_le_add.2 (gromovProduct_le_dist_add_gromovProduct p q (f i) (g i)))
    (tendsto_atTop_add_const_left l (-dist p q) h)

/-- The Gromov product is `1`-Lipschitz in its last argument. By `Metric.gromovProduct_comm` it is
also `1`-Lipschitz in its second argument. -/
theorem abs_gromovProduct_sub_gromovProduct_le_dist_right (x y z z' : X) :
    |gromovProduct x y z - gromovProduct x y z'| ≤ dist z z' := by
  rw [abs_sub_le_iff]
  grind [gromovProduct_eq, dist_comm, dist_triangle x z z', dist_triangle x z' z,
    dist_triangle y z z', dist_triangle y z' z]

/-- If `m` lies between `x` and `y`, then the Gromov product `(x | y)_p` is at most `d(p, m)`. -/
theorem gromovProduct_le_dist_of_dist_add_dist_eq {x y m : X}
    (hm : dist x m + dist m y = dist x y) (p : X) : gromovProduct p x y ≤ dist p m := by
  simpa only [gromovProduct_eq_zero_iff.2 hm, add_zero] using
    gromovProduct_le_dist_add_gromovProduct p m x y

/-- For any four points, `d(p, m) + (x | y)_m = (x | y)_p + (x | p)_m + (y | p)_m`. -/
theorem dist_add_gromovProduct_eq (x y m p : X) :
    dist p m + gromovProduct m x y =
      gromovProduct p x y + gromovProduct m x p + gromovProduct m y p := by
  grind [gromovProduct_eq, dist_comm]

/-- If the products `(x | p)_m` and `(y | p)_m` differ by at most `ε` and the smaller one is at
most `c`, then `d(p, m) ≤ (x | y)_p + 2c + ε`. -/
theorem dist_le_gromovProduct_add_of_min_le {x y m p : X} {c ε : ℝ}
    (hε : |gromovProduct m x p - gromovProduct m y p| ≤ ε)
    (hc : min (gromovProduct m x p) (gromovProduct m y p) ≤ c) :
    dist p m ≤ gromovProduct p x y + 2 * c + ε := by
  grind [dist_add_gromovProduct_eq x y m p, gromovProduct_nonneg m x y, abs_le]

/-- Let `s` be a preconnected set containing `x` and `y`. If at every point `m` of `s` one of the
products `(x | p)_m` and `(y | p)_m` is at most `c`, then some point of `s` is at distance at most
`(x | y)_p + 2c` from `p`. -/
theorem _root_.IsPreconnected.exists_mem_dist_le_gromovProduct_add {s : Set X}
    (hs : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (p : X) {c : ℝ}
    (hc : ∀ m ∈ s, min (gromovProduct m x p) (gromovProduct m y p) ≤ c) :
    ∃ m ∈ s, dist p m ≤ gromovProduct p x y + 2 * c := by
  -- At a point `m` where `(x | p)_m = (y | p)_m`, both products are at most `c`.
  obtain ⟨m, hm, heq⟩ := hs.intermediate_value₂ hx hy
    (f := fun m ↦ gromovProduct m x p) (g := fun m ↦ gromovProduct m y p)
    (by fun_prop) (by fun_prop) (by simp [gromovProduct_nonneg]) (by simp [gromovProduct_nonneg])
  have hε := abs_nonpos_iff.2 (sub_eq_zero.2 heq)
  exact ⟨m, hm, by simpa using dist_le_gromovProduct_add_of_min_le hε (hc m hm)⟩

/-- The Gromov product of two real numbers `s` and `t` at `p` is the distance from `p` to the
interval between `s` and `t`. -/
theorem gromovProduct_real (p s t : ℝ) :
    gromovProduct p s t = max (max (min s t - p) (p - max s t)) 0 := by
  grind [gromovProduct_eq, Real.dist_eq]

/-- The Gromov product of two points of a geodesic ray, based at the origin of the ray, is the
smaller of the two times. -/
theorem _root_.Isometry.gromovProduct_nnreal_apply_zero {ρ : ℝ≥0 → X} (hρ : Isometry ρ)
    (s t : ℝ≥0) :
    gromovProduct (ρ 0) (ρ s) (ρ t) = min (s : ℝ) t := by
  rw [hρ.gromovProduct_eq, ← NNReal.isometry_coe.gromovProduct_eq, gromovProduct_real,
    NNReal.coe_zero]
  grind [s.coe_nonneg, t.coe_nonneg]

/-- The Gromov products of two families of real numbers that tend to `+∞` tend to infinity. -/
theorem tendsto_gromovProduct_real_of_tendsto_atTop {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (p : ℝ) (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun i ↦ gromovProduct p (f i) (g i)) l atTop :=
  tendsto_atTop_mono (fun i ↦ by grind [gromovProduct_real p (f i) (g i)])
    (tendsto_atTop_add_const_right l (-p) (tendsto_inf_atTop _ hf hg))

end Metric
