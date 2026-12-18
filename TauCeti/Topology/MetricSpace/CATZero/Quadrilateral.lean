/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.GeodesicallyConvex

/-!
# The quadrilateral characterization of CAT(0) spaces

Four points `w, x, y, z` of a metric space satisfy the *quadrilateral inequality* when

`d(w, y)² + d(x, z)² ≤ d(w, x)² + d(x, y)² + d(y, z)² + d(z, w)²`,

that is, the sum of the squared diagonals of the quadrilateral `w x y z` is at most the sum of its
squared sides. In a real inner product space the difference of the two sides is
`‖w - x + y - z‖²`. Berg and Nikolaev proved that a geodesic space is CAT(0) exactly when any four
of its points satisfy the quadrilateral inequality. Unlike the CN inequality or the comparison
inequality, the condition involves no midpoints or geodesics, so it makes sense in any metric space.

A CAT(0) space satisfies the quadrilateral inequality by Reshetnyak's quadruple inequality
`TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le` and `2 a b ≤ a² + b²`. For the converse this file
follows Sato. Fix a metric midpoint `w` of `y, z` and write
`Δ(p) = 2 d(p, y)² + 2 d(p, z)² - d(y, z)² - 4 d(p, w)²`; the CN inequality at `w` says `Δ ≥ 0`.
The quadrilateral inequality gives `2 Δ(p') ≤ Δ(p)` for a midpoint `p'` of `p` and `y`, and the
lower bound `-4 d(p, y)² ≤ Δ(p)`. Halving the distance to `y` `n` times gives
`-4 d(p, y)² / 2ⁿ ≤ Δ(p)`, and `n → ∞` gives `Δ(p) ≥ 0`. Only the distances from the midpoints to
the points they join are used, so the argument reaches every metric midpoint `w`.

The geodesic hypothesis is needed for the converse: every ultrametric space satisfies the
quadrilateral inequality, and the three-point space with all distances `1` is not geodesic.

## Main results

* `TauCeti.IsCATZeroSpace.dist_sq_quadrilateral`: any four points of a CAT(0) space satisfy the
  quadrilateral inequality.
* `TauCeti.isCATZeroSpace_iff_quadrilateral`: a geodesic space is CAT(0) if and only if any four of
  its points satisfy the quadrilateral inequality.

## References

* I. D. Berg and I. G. Nikolaev, *Quasilinearization and curvature of Aleksandrov spaces*, Geom.
  Dedicata 133 (2008), 195--218, Theorem 6.
* T. Sato, *An alternative proof of Berg and Nikolaev's characterization of CAT(0)-spaces via
  quadrilateral inequality*, Arch. Math. 93 (2009), 487--490; Lemmas 2.1 and 2.2 and the proof of
  Theorem 1.1 (pp. 2--3 of the Kyoto University preprint, 2008).
-/

public section

namespace TauCeti

open Set Filter Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- **The quadrilateral inequality in a CAT(0) space.** Any four points `w, x, y, z` of a CAT(0)
space satisfy `d(w, y)² + d(x, z)² ≤ d(w, x)² + d(x, y)² + d(y, z)² + d(z, w)²`: the squared
diagonals of a quadrilateral sum to at most the sum of its squared sides. -/
theorem IsCATZeroSpace.dist_sq_quadrilateral [IsCATZeroSpace X] (w x y z : X) :
    dist w y ^ 2 + dist x z ^ 2 ≤
      dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 := by
  nlinarith [IsCATZeroSpace.dist_sq_add_dist_sq_le w x y z, sq_nonneg (dist w x - dist y z)]

/-! ### Sato's argument

Throughout, `hq` is the quadrilateral inequality for all quadruples of points. -/

section Quadrilateral

variable (hq : ∀ w x y z : X,
  dist w y ^ 2 + dist x z ^ 2 ≤ dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2)
include hq

/-- Sato, Lemma 2.2 (i): the quadrilateral inequality for `(w, x, y, v)` and `(w, x, v, z)`, with
`v` a midpoint of `y, z`, gives
`d(w, y)² + d(x, z)² ≤ 2 d(w, x)² + d(x, y)² + d(y, z)² / 2 + d(z, w)²`. -/
private theorem dist_sq_add_dist_sq_le_of_quadrilateral {w x y z v : X}
    (hy : dist y v = dist y z / 2) (hz : dist v z = dist y z / 2) :
    dist w y ^ 2 + dist x z ^ 2 ≤
      2 * dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 / 2 + dist z w ^ 2 := by
  have h₁ := hq w x y v
  have h₂ := hq w x v z
  rw [hy, dist_comm v w] at h₁
  rw [hz] at h₂
  linarith

/-- Sato, Lemma 2.1: if `y'` is a midpoint of `x, y` and `z'` one of `x, z`, then
`d(y', z') ≤ d(y, z)`. -/
private theorem dist_le_of_quadrilateral {x y z y' z' : X}
    (hy₁ : dist x y' = dist x y / 2) (hy₂ : dist y' y = dist x y / 2)
    (hz₁ : dist x z' = dist x z / 2) (hz₂ : dist z' z = dist x z / 2) :
    dist y' z' ≤ dist y z := by
  have h₁ := hq x y' y z'
  have h₂ := hq x z' z y'
  have h₃ := hq y z z' y'
  rw [dist_comm z' x, hy₁, hy₂, hz₁] at h₁
  rw [dist_comm y' x, dist_comm z' y', hy₁, hz₁, hz₂] at h₂
  rw [dist_comm z z', dist_comm z' y', hy₂, hz₂] at h₃
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by linarith)

variable [IsGeodesicSpace X]

/-- Sato, Lemma 2.2 (ii): for a midpoint `w` of `y, z` put
`Δ(p) = 2 d(p, y)² + 2 d(p, z)² - d(y, z)² - 4 d(p, w)²`. If `p'` is a midpoint of `p` and `y`,
then `2 Δ(p') ≤ Δ(p)`. -/
private theorem two_mul_le_of_quadrilateral {y z w p p' : X} (hw : dist w z = dist y z / 2)
    (hp₁ : dist p p' = dist p y / 2) (hp₂ : dist p' y = dist p y / 2) :
    2 * (2 * dist p' y ^ 2 + 2 * dist p' z ^ 2 - dist y z ^ 2 - 4 * dist p' w ^ 2) ≤
      2 * dist p y ^ 2 + 2 * dist p z ^ 2 - dist y z ^ 2 - 4 * dist p w ^ 2 := by
  obtain ⟨v, -, hv₁, hv₂⟩ :=
    isGeodesicallyConvexSet_univ.exists_dist_eq_half (mem_univ p) (mem_univ z)
  have h := dist_sq_add_dist_sq_le_of_quadrilateral hq (w := w) (x := p') hv₁ hv₂
  rw [dist_comm w p, dist_comm w p', dist_comm p' p, hp₁, dist_comm z w, hw] at h
  rw [hp₂]
  linarith

/-- For a midpoint `w` of `y, z`, the quantity `Δ(p) = 2 d(p, y)² + 2 d(p, z)² - d(y, z)² -
4 d(p, w)²` is at least `-4 d(p, y)²`. -/
private theorem neg_four_mul_le_of_quadrilateral {y z w : X} (hy : dist y w = dist y z / 2)
    (hz : dist w z = dist y z / 2) (p : X) :
    -(4 * dist p y ^ 2) ≤
      2 * dist p y ^ 2 + 2 * dist p z ^ 2 - dist y z ^ 2 - 4 * dist p w ^ 2 := by
  -- Compare with a midpoint `v` of `p` and `z`: then `2 Δ(v) ≤ Δ(p)`, the quadrilateral
  -- inequality for `(v, y, w, z)` gives `-2 d(v, w)² ≤ Δ(v)`, and `d(v, w) ≤ d(p, y)`.
  obtain ⟨v, -, hv₁, hv₂⟩ :=
    isGeodesicallyConvexSet_univ.exists_dist_eq_half (mem_univ p) (mem_univ z)
  have hw : dist w y = dist z y / 2 := by rw [dist_comm w y, dist_comm z y, hy]
  have h₁ := two_mul_le_of_quadrilateral hq hw hv₁ hv₂
  have h₂ := hq v y w z
  have h₃ : dist v w ≤ dist p y := dist_le_of_quadrilateral hq (x := z)
    (by rw [dist_comm z v, dist_comm z p, hv₂]) (by rw [dist_comm v p, dist_comm z p, hv₁])
    (by rw [dist_comm z w, dist_comm z y, hz]) hw
  have h₄ := pow_le_pow_left₀ dist_nonneg h₃ 2
  rw [dist_comm z y] at h₁
  rw [hy, hz, dist_comm z v] at h₂
  linarith

/-- Halving the distance to `y` `n` times: for a midpoint `w` of `y, z`,
`-4 d(p, y)² / 2ⁿ ≤ 2 d(p, y)² + 2 d(p, z)² - d(y, z)² - 4 d(p, w)²`. -/
private theorem neg_four_mul_mul_le_of_quadrilateral {y z w : X} (hy : dist y w = dist y z / 2)
    (hz : dist w z = dist y z / 2) (n : ℕ) (p : X) :
    -(4 * dist p y ^ 2) * (1 / 2) ^ n ≤
      2 * dist p y ^ 2 + 2 * dist p z ^ 2 - dist y z ^ 2 - 4 * dist p w ^ 2 := by
  induction n generalizing p with
  | zero => simpa using neg_four_mul_le_of_quadrilateral hq hy hz p
  | succ n ih =>
    obtain ⟨p', -, hp₁, hp₂⟩ :=
      isGeodesicallyConvexSet_univ.exists_dist_eq_half (mem_univ p) (mem_univ y)
    have h₁ := two_mul_le_of_quadrilateral hq hz hp₁ hp₂
    have h₂ := ih p'
    rw [hp₂] at h₁ h₂
    rw [pow_succ (1 / 2 : ℝ) n]
    linarith

end Quadrilateral

/-- **The Berg–Nikolaev characterization of CAT(0) spaces.** A geodesic space is CAT(0) if and only
if any four points `w, x, y, z` satisfy the quadrilateral inequality
`d(w, y)² + d(x, z)² ≤ d(w, x)² + d(x, y)² + d(y, z)² + d(z, w)²`. -/
theorem isCATZeroSpace_iff_quadrilateral [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔ ∀ w x y z : X,
      dist w y ^ 2 + dist x z ^ 2 ≤ dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 := by
  refine ⟨fun _ => IsCATZeroSpace.dist_sq_quadrilateral,
    fun hq => ⟨fun {x y m} hx hy z => ?_⟩⟩
  -- The CN inequality at `m` is `Δ(z) ≥ 0`, the limit of the bounds `-4 d(z, x)² / 2ⁿ ≤ Δ(z)`.
  have hlim : Tendsto (fun n : ℕ => -(4 * dist z x ^ 2) * (1 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (-(4 * dist z x ^ 2))
  have h := le_of_tendsto' hlim fun n => neg_four_mul_mul_le_of_quadrilateral hq hx hy n z
  linarith

end TauCeti
