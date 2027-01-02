/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Algebra.Order.Monoid.Unbundled.MinMax
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# The Euclidean cone over a metric space

The Euclidean cone `C(Z)` over a metric space `Z` consists of a vertex `o` and points `[r, z]`
with `r > 0` and `z ∈ Z`. For nonempty `Z` this collapses `{0} × Z` in `[0, ∞) × Z` to `o`.
The cone distance is given by the law of cosines for the angle `min π (dist z w)`:
`d([r, z], [s, w])² = r² + s² - 2 r s cos (min π (dist z w))`.
Metric cones of this form are the local models of singular spaces such as polyhedra; the cone over
the unit sphere of a Euclidean space, with its angle metric, is the space itself.

## Main definitions

* `TauCeti.EuclideanCone Z`: the Euclidean cone, with `TauCeti.EuclideanCone.vertex` and the points
  `TauCeti.EuclideanCone.mk r z`; for `r ≤ 0` the latter is the vertex.
* `TauCeti.EuclideanCone.lift`: functions on the cone, by their values at the vertex and elsewhere.
* `TauCeti.EuclideanCone.radius`: the distance from the vertex.
* The `PseudoMetricSpace` and `MetricSpace` structures on `EuclideanCone Z`.
* The action of `ℝ≥0` by `c • [r, z] = [c r, z]`, and `TauCeti.EuclideanCone.dilationEquiv`: for
  `c ≠ 0` it is a surjective dilation of ratio `c` fixing the vertex.

## Main statements

* `TauCeti.EuclideanCone.dist_mk_mk`, `TauCeti.EuclideanCone.dist_mk_mk_sq`: the law of cosines.
* `TauCeti.EuclideanCone.dist_vertex_left`: the radius is the distance to the vertex.
* `TauCeti.EuclideanCone.dist_smul_smul`: the action of `c` multiplies distances by `c`.
* `TauCeti.EuclideanCone.dist_mk_mk_of_pi_le`: over points at distance at least `π`, the cone
  distance is the sum of the radii.
* `TauCeti.EuclideanCone.dist_mk_mk_eq_add_iff`: for positive radii this happens only over such
  points.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in Mathematics
  33, AMS, 2001, Section 3.6.
* C. Ketterer, *Cones over metric measure spaces and the maximal diameter theorem*, J. Math. Pures
  Appl. (2015), arXiv:1311.1307.
-/

public section

noncomputable section

open Real
open scoped NNReal

namespace TauCeti

universe u

/-! ### The plane model -/

/-- The third side of a plane triangle with sides `r`, `s` enclosing the angle `θ`. -/
private def planeSide (r s θ : ℝ) : ℝ :=
  √(r ^ 2 + s ^ 2 - 2 * r * s * cos θ)

private theorem planeSide_radicand_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * cos θ := by
  nlinarith [sq_nonneg (r - s), mul_nonneg (mul_nonneg hr hs) (sub_nonneg.2 (cos_le_one θ))]

private theorem planeSide_comm (r s θ : ℝ) : planeSide r s θ = planeSide s r θ := by
  unfold planeSide
  congr 1
  ring

private theorem planeSide_mono {r s θ φ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hθ : 0 ≤ θ) (hφ : φ ≤ π)
    (h : θ ≤ φ) : planeSide r s θ ≤ planeSide r s φ := by
  unfold planeSide
  gcongr
  exact cos_le_cos_of_nonneg_of_le_pi hθ hφ h

/-- `planeSide r s (α - β)` is the distance of the points of the plane with polar coordinates
`(r, α)` and `(s, β)`. -/
private theorem planeSide_sub_eq_dist (r s α β : ℝ) :
    planeSide r s (α - β) = dist (circleMap 0 r α) (circleMap 0 s β) := by
  rw [planeSide, ← norm_circleMap_sub_circleMap_sq 0, sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- The triangle inequality for the plane model: the angles only have to satisfy the triangle
inequality themselves. -/
private theorem planeSide_triangle {r s t α β γ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hαπ : α ≤ π) (hβ : 0 ≤ β) (hβπ : β ≤ π) (hγ : 0 ≤ γ) (hγπ : γ ≤ π)
    (h : γ ≤ α + β) : planeSide r t γ ≤ planeSide r s α + planeSide s t β := by
  -- Shrink `β` until the three points fit into a half-plane.
  set β' := min β (π - α)
  have hβ' : 0 ≤ β' := le_min hβ (sub_nonneg.2 hαπ)
  have hsum : α + β' ≤ π := by linarith [min_le_right β (π - α)]
  have hγ' : γ ≤ α + β' := by
    rcases min_choice β (π - α) with h' | h' <;> simp only [β', h'] <;> linarith
  calc planeSide r t γ ≤ planeSide r t (α + β') := planeSide_mono hr ht hγ hsum hγ'
    _ = dist (circleMap 0 r (α + β')) (circleMap 0 t 0) := by
      rw [← planeSide_sub_eq_dist, sub_zero]
    _ ≤ dist (circleMap 0 r (α + β')) (circleMap 0 s β') +
        dist (circleMap 0 s β') (circleMap 0 t 0) := dist_triangle _ _ _
    _ = planeSide r s α + planeSide s t β' := by
      rw [← planeSide_sub_eq_dist, ← planeSide_sub_eq_dist, sub_zero, add_sub_cancel_right]
    _ ≤ planeSide r s α + planeSide s t β := by
      gcongr
      exact planeSide_mono hs ht hβ' hβπ (min_le_left _ _)

/-! ### The carrier -/

/-- The Euclidean cone over `Z`: the vertex together with the points `[r, z]` for `0 < r` and
`z : Z`. -/
def EuclideanCone (Z : Type u) : Type u :=
  Option ({r : ℝ // 0 < r} × Z)

namespace EuclideanCone

variable {Z : Type u}

/-- The vertex of the cone. -/
def vertex : EuclideanCone Z :=
  none

instance : Inhabited (EuclideanCone Z) :=
  ⟨vertex⟩

/-- The point `[r, z]` of the cone at radius `r` over `z`. For `r ≤ 0` it is the vertex. -/
def mk (r : ℝ) (z : Z) : EuclideanCone Z :=
  if h : 0 < r then some (⟨r, h⟩, z) else none

/-- The function on the cone with value `a` at the vertex and `f r z` at `[r, z]` for `0 < r`. The
values of `f` at `r ≤ 0` play no role. -/
def lift {α : Sort*} (a : α) (f : ℝ → Z → α) : EuclideanCone Z → α
  | none => a
  | some p => f p.1 p.2

/-- The radius of a point of the cone: `r` for `[r, z]` with `0 ≤ r`, and `0` for the vertex. -/
def radius : EuclideanCone Z → ℝ :=
  lift 0 fun r _ ↦ r

theorem mk_of_nonpos {r : ℝ} (hr : r ≤ 0) (z : Z) : mk r z = vertex :=
  dite_eq_right hr.not_gt

@[simp]
theorem mk_zero (z : Z) : mk 0 z = vertex :=
  mk_of_nonpos le_rfl z

private theorem mk_of_pos {r : ℝ} (hr : 0 < r) (z : Z) : mk r z = some (⟨r, hr⟩, z) :=
  dite_eq_left hr

/-- Every point of the cone is the vertex or a point `[r, z]` with `0 < r`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ind {P : EuclideanCone Z → Prop} (vertex : P vertex)
    (mk : ∀ (r : ℝ) (z : Z), 0 < r → P (mk r z)) (x : EuclideanCone Z) : P x := by
  rcases x with _ | ⟨⟨r, hr⟩, z⟩
  · exact vertex
  · simpa only [mk_of_pos hr] using mk r z hr

/-- Over a nonempty space every point of the cone, the vertex included, has the form `[r, z]` with
`0 ≤ r`. -/
theorem exists_eq_mk [Nonempty Z] (x : EuclideanCone Z) : ∃ r : ℝ, 0 ≤ r ∧ ∃ z, x = mk r z := by
  cases x with
  | vertex => exact ⟨0, le_rfl, Classical.arbitrary Z, (mk_zero _).symm⟩
  | mk r z hr => exact ⟨r, hr.le, z, rfl⟩

/-- The cone over the empty space is the vertex alone. -/
instance [IsEmpty Z] : Unique (EuclideanCone Z) where
  uniq x := by
    cases x with
    | vertex => rfl
    | mk _ z => exact isEmptyElim z

@[simp]
theorem lift_vertex {α : Sort*} (a : α) (f : ℝ → Z → α) : lift a f vertex = a :=
  (rfl)

@[simp]
theorem lift_mk {α : Sort*} (a : α) (f : ℝ → Z → α) {r : ℝ} (hr : 0 < r) (z : Z) :
    lift a f (mk r z) = f r z := by
  rw [mk_of_pos hr, lift]

@[simp]
theorem radius_vertex : radius (vertex : EuclideanCone Z) = 0 :=
  (rfl)

@[simp]
theorem radius_mk (r : ℝ) (z : Z) : radius (mk r z) = max r 0 := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [radius, lift_mk _ _ hr, max_eq_left hr.le]
  · rw [mk_of_nonpos hr, radius_vertex, max_eq_right hr]

theorem radius_nonneg (x : EuclideanCone Z) : 0 ≤ radius x := by
  cases x <;> simp

@[simp]
theorem radius_eq_zero_iff {x : EuclideanCone Z} : radius x = 0 ↔ x = vertex := by
  cases x with
  | vertex => simp
  | mk r z hr =>
    have h : mk r z ≠ vertex := by
      rw [mk_of_pos hr]
      exact Option.some_ne_none _
    simp [h, hr]

/-- At positive radius, every point has a representative with that radial coordinate. -/
theorem radius_eq_iff_exists_mk {r : ℝ} (hr : 0 < r) {x : EuclideanCone Z} :
    radius x = r ↔ ∃ z, x = mk r z := by
  constructor
  · intro h
    cases x with
    | vertex => exact (hr.ne (radius_vertex.symm.trans h)).elim
    | mk s z hs =>
      rw [radius_mk, max_eq_left hs.le] at h
      exact ⟨z, by rw [h]⟩
  · rintro ⟨z, rfl⟩
    exact (radius_mk r z).trans (max_eq_left hr.le)

@[simp]
theorem mk_eq_vertex_iff {r : ℝ} {z : Z} : mk r z = vertex ↔ r ≤ 0 := by
  rw [← radius_eq_zero_iff, radius_mk, max_eq_right_iff]

/-- Two points `[r, z]` and `[s, w]` with `0 < r` agree exactly when both coordinates do. -/
theorem mk_eq_mk_iff {r s : ℝ} {z w : Z} (hr : 0 < r) : mk r z = mk s w ↔ r = s ∧ z = w := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases lt_or_ge 0 s with hs | hs
  · rw [mk_of_pos hr, mk_of_pos hs] at h
    simpa using Option.some.inj h
  · exact absurd (h.trans (mk_of_nonpos hs w)) (by simpa using hr)

/-! ### The metric -/

section PseudoMetric

variable [PseudoMetricSpace Z]

/-- The cone distance: the law of cosines for the angle `min π (dist z w)`. -/
@[no_expose]
instance : Dist (EuclideanCone Z) where
  dist
    | none, y => radius y
    | some a, none => a.1
    | some a, some b => planeSide a.1 b.1 (min π (dist a.2 b.2))

/-- The radius is the distance from the vertex. -/
@[simp]
theorem dist_vertex_left (x : EuclideanCone Z) : dist vertex x = radius x :=
  (rfl)

/-- The radius is the distance to the vertex. -/
@[simp]
theorem dist_vertex_right (x : EuclideanCone Z) : dist x vertex = radius x := by
  rcases x with _ | a <;> rfl

private theorem dist_mk_mk_eq_planeSide {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z w : Z) :
    dist (mk r z) (mk s w) = planeSide r s (min π (dist z w)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [planeSide, hs, sqrt_sq]
  rcases hs.eq_or_lt with rfl | hs
  · simp [planeSide, hr.le, sqrt_sq]
  rw [mk_of_pos hr, mk_of_pos hs]
  rfl

/-- The Euclidean cone over a pseudometric space is a pseudometric space. -/
instance : PseudoMetricSpace (EuclideanCone Z) where
  dist_self x := by
    cases x with
    | vertex => simp
    | mk r z hr =>
      rw [dist_mk_mk_eq_planeSide hr.le hr.le, dist_self, min_eq_right pi_nonneg, planeSide,
        cos_zero]
      ring_nf
      exact sqrt_zero
  dist_comm x y := by
    cases x with
    | vertex => simp
    | mk r z hr =>
      cases y with
      | vertex => simp
      | mk s w hs =>
        rw [dist_mk_mk_eq_planeSide hr.le hs.le, dist_mk_mk_eq_planeSide hs.le hr.le,
          planeSide_comm, dist_comm]
  dist_triangle x y z := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · simp [Subsingleton.elim x vertex, Subsingleton.elim y vertex, Subsingleton.elim z vertex]
    obtain ⟨r, hr, x, rfl⟩ := exists_eq_mk x
    obtain ⟨s, hs, y, rfl⟩ := exists_eq_mk y
    obtain ⟨t, ht, z, rfl⟩ := exists_eq_mk z
    rw [dist_mk_mk_eq_planeSide hr ht, dist_mk_mk_eq_planeSide hr hs,
      dist_mk_mk_eq_planeSide hs ht]
    refine planeSide_triangle hr hs ht (min_le_left _ _) (le_min pi_nonneg dist_nonneg)
      (min_le_left _ _) (le_min pi_nonneg dist_nonneg) (min_le_left _ _) ?_
    simpa only [min_comm π] using
      min_le_min_add_min dist_nonneg dist_nonneg pi_nonneg (dist_triangle x y z)

variable {r s : ℝ}

/-- The distance of two points of the cone, by the law of cosines. -/
theorem dist_mk_mk (hr : 0 ≤ r) (hs : 0 ≤ s) (z w : Z) :
    dist (mk r z) (mk s w) = √(r ^ 2 + s ^ 2 - 2 * r * s * cos (min π (dist z w))) :=
  dist_mk_mk_eq_planeSide hr hs z w

/-- The squared distance of two points of the cone, by the law of cosines. -/
theorem dist_mk_mk_sq (hr : 0 ≤ r) (hs : 0 ≤ s) (z w : Z) :
    dist (mk r z) (mk s w) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (min π (dist z w)) := by
  rw [dist_mk_mk hr hs, sq_sqrt (planeSide_radicand_nonneg hr hs _)]

/-- On a ray from the vertex the cone distance is the difference of the radii. -/
theorem dist_mk_mk_same (hr : 0 ≤ r) (hs : 0 ≤ s) (z : Z) :
    dist (mk r z) (mk s z) = |r - s| := by
  rw [← abs_of_nonneg (dist_nonneg (x := mk r z)), ← sq_eq_sq_iff_abs_eq_abs, dist_mk_mk_sq hr hs,
    dist_self, min_eq_right pi_nonneg, cos_zero]
  ring

/-- Over points at distance at least `π`, the cone distance is the sum of the radii. -/
theorem dist_mk_mk_of_pi_le (hr : 0 ≤ r) (hs : 0 ≤ s) {z w : Z} (h : π ≤ dist z w) :
    dist (mk r z) (mk s w) = r + s := by
  rw [← sq_eq_sq₀ dist_nonneg (add_nonneg hr hs), dist_mk_mk_sq hr hs, min_eq_left h, cos_pi]
  ring

/-- The path via the vertex realizes the distance between two positive-radius points
exactly when the distance between their directions is at least `π`. -/
theorem dist_mk_mk_eq_add_iff (hr : 0 < r) (hs : 0 < s) {z w : Z} :
    dist (mk r z) (mk s w) = r + s ↔ π ≤ dist z w := by
  refine ⟨fun h ↦ ?_, dist_mk_mk_of_pi_le hr.le hs.le⟩
  have he := dist_mk_mk_sq hr.le hs.le z w
  rw [h] at he
  have hc : cos (min π (dist z w)) = -1 := by
    apply mul_left_cancel₀ (mul_pos hr hs).ne'
    nlinarith
  have hπ : min π (dist z w) = π :=
    injOn_cos ⟨le_min pi_nonneg dist_nonneg, min_le_left _ _⟩ ⟨pi_nonneg, le_rfl⟩
      (hc.trans cos_pi.symm)
  exact min_eq_left_iff.mp hπ

/-- Two points at the same radius `r` are at distance `2 r sin (θ / 2)`, where `θ` is the angle
`min π (dist z w)`. -/
theorem dist_mk_mk_eq_two_mul_sin (hr : 0 ≤ r) (z w : Z) :
    dist (mk r z) (mk r w) = 2 * r * sin (min π (dist z w) / 2) := by
  have hπ : min π (dist z w) ≤ 2 * π := (min_le_left _ _).trans (by linarith [pi_nonneg])
  rw [mul_right_comm, ← sqrt_two_sub_two_mul_cos (le_min pi_nonneg dist_nonneg) hπ,
    dist_mk_mk hr hr,
    show r ^ 2 + r ^ 2 - 2 * r * r * cos (min π (dist z w)) =
      (2 - 2 * cos (min π (dist z w))) * r ^ 2 by ring, sqrt_mul' _ (sq_nonneg r), sqrt_sq hr]

/-- The radius does not increase distances. -/
theorem lipschitzWith_radius : LipschitzWith 1 (radius : EuclideanCone Z → ℝ) := by
  have h : (radius : EuclideanCone Z → ℝ) = dist vertex := funext fun x ↦ (dist_vertex_left x).symm
  exact h ▸ LipschitzWith.dist_right vertex

@[continuity, fun_prop]
theorem continuous_radius : Continuous (radius : EuclideanCone Z → ℝ) :=
  lipschitzWith_radius.continuous

end PseudoMetric

/-- The Euclidean cone over a metric space is a metric space. -/
instance [MetricSpace Z] : MetricSpace (EuclideanCone Z) where
  eq_of_dist_eq_zero {x y} h := by
    cases x with
    | vertex => exact (radius_eq_zero_iff.1 ((dist_vertex_left y).symm.trans h)).symm
    | mk r z hr =>
      cases y with
      | vertex => simpa using h
      | mk s w hs =>
        have h' := dist_mk_mk_sq hr.le hs.le z w
        have hcos := cos_le_one (min π (dist z w))
        have hrs := mul_pos hr hs
        rw [h] at h'
        have hr' : r = s := by nlinarith [sq_nonneg (r - s)]
        subst hr'
        have hc : cos (min π (dist z w)) = 1 := by nlinarith
        have h0 : min π (dist z w) = 0 :=
          injOn_cos ⟨le_min pi_nonneg dist_nonneg, min_le_left _ _⟩ ⟨le_rfl, pi_nonneg⟩
            (hc.trans cos_zero.symm)
        have hzw : dist z w = 0 := by
          rcases min_choice π (dist z w) with h1 | h1
          · exact absurd (h1.symm.trans h0) pi_ne_zero
          · exact h1.symm.trans h0
        rw [dist_eq_zero.1 hzw]

/-! ### Dilations -/

/-- The scalar `c : ℝ≥0` acts on the cone by `c • [r, z] = [c r, z]`; `0` sends every point to the
vertex. -/
instance : SMul ℝ≥0 (EuclideanCone Z) where
  smul c := lift vertex fun r z ↦ mk (c * r) z

@[simp]
theorem smul_vertex (c : ℝ≥0) : c • (vertex : EuclideanCone Z) = vertex :=
  lift_vertex _ _

@[simp]
theorem smul_mk (c : ℝ≥0) (r : ℝ) (z : Z) : c • mk r z = mk (c * r) z := by
  rcases lt_or_ge 0 r with hr | hr
  · exact lift_mk _ _ hr z
  · rw [mk_of_nonpos hr, mk_of_nonpos (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg hr), smul_vertex]

instance : MulAction ℝ≥0 (EuclideanCone Z) where
  one_smul x := by cases x <;> simp
  mul_smul c d x := by cases x <;> simp [mul_assoc]

@[simp]
protected theorem zero_smul (x : EuclideanCone Z) : (0 : ℝ≥0) • x = vertex := by
  cases x <;> simp

@[simp]
theorem radius_smul (c : ℝ≥0) (x : EuclideanCone Z) : radius (c • x) = c * radius x := by
  cases x with
  | vertex => simp
  | mk r z => simp [mul_max_of_nonneg]

/-- The action of `c` multiplies all distances by `c`. -/
theorem dist_smul_smul [PseudoMetricSpace Z] (c : ℝ≥0) (x y : EuclideanCone Z) :
    dist (c • x) (c • y) = c * dist x y := by
  cases x with
  | vertex => simp only [smul_vertex, dist_vertex_left, radius_smul]
  | mk r z hr =>
    cases y with
    | vertex => simp only [smul_vertex, dist_vertex_right, radius_smul]
    | mk s w hs =>
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), smul_mk, smul_mk, mul_pow,
        dist_mk_mk_sq (by positivity) (by positivity), dist_mk_mk_sq hr.le hs.le]
      ring

section Dilation

variable [PseudoMetricSpace Z] {c : ℝ≥0} (hc : c ≠ 0)

/-- For `c ≠ 0` the map `[r, z] ↦ [c r, z]` is a surjective dilation of the cone onto itself. -/
def dilationEquiv : EuclideanCone Z ≃ᵈ EuclideanCone Z where
  toEquiv := MulAction.toPerm (Units.mk0 c hc)
  edist_eq' := ⟨c, hc, fun x y ↦ by
    simp [edist_dist, Units.smul_def, dist_smul_smul, ENNReal.ofReal_mul]⟩

@[simp]
theorem dilationEquiv_apply (x : EuclideanCone Z) : dilationEquiv hc x = c • x :=
  (rfl)

@[simp]
theorem dilationEquiv_symm :
    (dilationEquiv hc : EuclideanCone Z ≃ᵈ _).symm = dilationEquiv (inv_ne_zero hc) := by
  ext x
  rw [DilationEquiv.symm_apply_eq, dilationEquiv_apply, dilationEquiv_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- The ratio of the dilation by `c` is `c`. The cone over the empty space is a point, for which
the ratio is `1` by convention. -/
@[simp]
theorem ratio_dilationEquiv [Nonempty Z] :
    Dilation.ratio (dilationEquiv hc : EuclideanCone Z ≃ᵈ _) = c := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  refine (Dilation.ratio_unique_of_dist_ne_zero (x := (vertex : EuclideanCone Z)) (y := mk 1 z)
    (by simp) ?_).symm
  simp only [dilationEquiv_apply, dist_smul_smul]

end Dilation

end EuclideanCone

end TauCeti
