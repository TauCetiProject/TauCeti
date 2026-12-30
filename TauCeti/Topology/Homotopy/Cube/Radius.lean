/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Homotopy.Cube.Basic

/-!
# Radial coordinates on the cube

Mathlib's generalized loops `Ω^ N X x` are continuous maps `I^N → X` that are constant on the
cube boundary `Cube.boundary N = {y | ∃ i, y i = 0 ∨ y i = 1}`. Arguments that shrink a
generalized loop into the middle of the cube and fill the resulting collar — the standard way
to move the base point of a higher homotopy group along a path — need a numerical grip on how
far a cube point is from the boundary. This file supplies it, for a finite index type.

The `sup` distance to the centre is the right measure: on `I^N` with `N` finite, the product
metric *is* the `sup` metric, so

* `TauCeti.cubeRadius z = 2 * dist z TauCeti.cubeCenter`

is continuous for free, takes values in `[0, 1]`, vanishes at the centre, and equals `1`
exactly on the boundary (`TauCeti.cubeRadius_eq_one_iff`). Radial rescaling by a factor `s` is
`TauCeti.cubeScale`, defined with `Set.projIcc` so that it is total and jointly continuous, and
for `s ≥ 0` it multiplies the radius by `s` as long as the result still fits in the cube
(`TauCeti.cubeRadius_cubeScale`). In particular a point of radius `r > 0` is scaled by `1 / r`
onto the boundary, which is what makes the collar constructions glue continuously. Pushing up
and then rescaling also contracts the open box `{1} × I^N ∪ I × ∂I^N` of `I × I^N` onto the
centre of its top face (`TauCeti.openBoxContraction`), for any index type, and moving the top
face along straight lines contracts it onto any point of its top face
(`TauCeti.openBoxContractionTo`).

The radius is also the sup norm of the image of a cube point under the affine homeomorphism
`TauCeti.cubeHomeomorphClosedBall` of the cube onto the closed unit ball of `N → ℝ`
(`TauCeti.norm_cubeHomeomorphClosedBall`), so that homeomorphism carries the boundary of the cube
onto the unit sphere (`TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff`). For `N = Fin (n + 1)`,
splitting off the first coordinate identifies the closed unit ball with the cube `I × I^(Fin n)`
(`TauCeti.closedBallHomeomorphProd`), and its unit sphere with `TauCeti.Cube.prodBoundary`.

## Main declarations

* `TauCeti.cubeCenter`, `TauCeti.cubeRadius`: the centre of `I^N` and the `sup` radius around
  it.
* `TauCeti.cubeRadius_le_one` and `TauCeti.cubeRadius_eq_one_iff`: the radius is at most one,
  with equality exactly on `Cube.boundary N`; off the boundary `1 - r²` is positive
  (`TauCeti.one_sub_cubeRadius_sq_pos`).
* `TauCeti.cubeScale`: radial rescaling of a cube point, and `TauCeti.cubeRadius_cubeScale`: a
  factor `s ≥ 0` multiplies the radius by `s` while the result fits in the cube, so rescaling a
  boundary point by `s ∈ [0, 1]` gives radius `s`
  (`TauCeti.cubeRadius_cubeScale_of_mem_boundary`). Rescaling by `s ≥ 1` maps the points of
  radius at most `1 / s` bijectively onto the cube (`TauCeti.cubeScale_injOn`,
  `TauCeti.exists_cubeScale_eq`).
* `TauCeti.openBoxContraction`: the contraction of the open box of `I × I^N` onto the centre of
  its top face, which keeps the open box inside itself (`TauCeti.openBoxContraction_mem_openBox`).
* `TauCeti.openBoxContractionTo`: the contraction of the open box onto an arbitrary point `(1, c)`
  of its top face, which keeps each face `t j = c j` of the cube inside itself
  (`TauCeti.openBoxContractionTo_update`).
* `TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff`: the cube homeomorphism onto the closed unit
  ball of the sup norm carries `Cube.boundary N` onto the unit sphere, and
  `TauCeti.coe_cubeHomeomorphClosedBall_cubeScale`: it turns the radial rescaling `cubeScale c`,
  for `c ∈ [0, 1]`, into multiplication by `c`.
* `TauCeti.closedBallHomeomorphProd`: the closed unit ball of the sup norm on `Fin (n + 1) → ℝ` is
  homeomorphic to `I × I^(Fin n)`, carrying the unit sphere onto `Cube.prodBoundary (Fin n)`.
* `TauCeti.squareHomeomorphClosedBall`, `TauCeti.coe_squareHomeomorphClosedBall_apply`, and
  `TauCeti.norm_squareHomeomorphClosedBall_eq_one_iff`:
  identification of `I × I` with the closed unit ball of any two-dimensional real normed space,
  carrying `TauCeti.squareBoundary` onto the unit sphere, inducing
  `TauCeti.squareBoundaryHomeomorphSphere` and `TauCeti.coe_squareBoundaryHomeomorphSphere_apply`.
-/

public section
noncomputable section

namespace TauCeti

open scoped unitInterval Topology Topology.Homotopy

variable {N : Type*}

/-! ### The centre of the cube and radial rescaling -/

/-- The centre of the cube `I^N`, all of whose coordinates are `1 / 2`. -/
def cubeCenter : I^N := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem cubeCenter_apply (i : N) : ((cubeCenter i : I) : ℝ) = 1 / 2 := by
  unfold cubeCenter
  rfl

/-- Radial rescaling of a cube point about the centre by a factor `s`, clamped back into the
cube so that it is total and jointly continuous. It agrees with the honest rescaling whenever
the rescaled point still lies in the cube; see `TauCeti.cubeScale_apply_coe`. -/
def cubeScale (s : ℝ) (z : I^N) : I^N :=
  fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + ((z i : ℝ) - 1 / 2) * s)

theorem continuous_cubeScale : Continuous fun p : ℝ × (I^N) => cubeScale p.1 p.2 :=
  continuous_pi fun _ => continuous_projIcc.comp' (by fun_prop)

@[simp]
theorem cubeScale_one (z : I^N) : cubeScale 1 z = z := by
  funext i
  apply Subtype.ext
  have h0 := (z i).property.1
  have h1 := (z i).property.2
  simp only [cubeScale]
  rw [Set.coe_projIcc, max_eq_right (by simp; linarith), min_eq_right (by linarith)]
  ring

/-- Rescaling by `0` collapses the cube onto its centre. -/
@[simp]
theorem cubeScale_zero (z : I^N) : cubeScale 0 z = cubeCenter := by
  funext i
  apply Subtype.ext
  simp only [cubeScale, cubeCenter, mul_zero, add_zero]
  rw [Set.coe_projIcc]
  norm_num

/-! ### Contracting the open box -/

/-- The contraction of the open box `{1} × I^N ∪ I × ∂I^N` of the cube `I × I^N` to the centre
`(1, c)` of its top face: up to time `1 / 2` it pushes every point up to the top face, and after
that it shrinks the top face onto its centre. -/
def openBoxContraction (t : I) (z : I × I^N) : I × I^N :=
  (Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + 2 * t), cubeScale (min 1 (2 - 2 * (t : ℝ))) z.2)

/-- The contraction of the open box is jointly continuous in time and space. -/
theorem continuous_openBoxContraction :
    Continuous fun q : I × (I × I^N) ↦ openBoxContraction q.1 q.2 :=
  (continuous_projIcc.comp' (by fun_prop)).prodMk (continuous_cubeScale.comp
    ((continuous_const.min (continuous_const.sub (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst)))).prodMk (continuous_snd.comp continuous_snd)))

/-- At time `0` the contraction of the open box is the identity. -/
@[simp]
theorem openBoxContraction_zero (z : I × I^N) : openBoxContraction 0 z = z := by
  ext1
  · simp [openBoxContraction]
  · norm_num [openBoxContraction]

/-- At time `1` the contraction of the open box is constant at the centre of the top face. -/
@[simp]
theorem openBoxContraction_one (z : I × I^N) :
    openBoxContraction 1 z = (1, cubeCenter) := by
  ext1
  · exact projIcc_eq_one.2 (by simp; linarith [z.1.property.1])
  · norm_num [openBoxContraction]

/-- The contraction keeps the open box `{1} × I^N ∪ I × ∂I^N` inside itself. -/
theorem openBoxContraction_mem_openBox {z : I × I^N} (hz : z.1 = 1 ∨ z.2 ∈ Cube.boundary N)
    (t : I) : (openBoxContraction t z).1 = 1 ∨ (openBoxContraction t z).2 ∈ Cube.boundary N := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rcases hz with hz | hz
    · exact .inl (projIcc_eq_one.2 (by simp [hz]; linarith [t.property.1]))
    · exact .inr (by rwa [openBoxContraction, min_eq_left (by linarith), cubeScale_one])
  · exact .inl (projIcc_eq_one.2 (by linarith [z.1.property.1]))

/-- The contraction keeps the open box `{1} × I^N ∪ I × ∂I^N` inside the boundary of the cube. -/
theorem openBoxContraction_mem_prodBoundary {z : I × I^N} (hz : z.1 = 1 ∨ z.2 ∈ Cube.boundary N)
    (t : I) : openBoxContraction t z ∈ Cube.prodBoundary N :=
  Cube.mk_mem_prodBoundary (openBoxContraction_mem_openBox hz t)

/-- The contraction of the open box `{1} × I^N ∪ I × ∂I^N` of `I × I^N` onto the point `(1, c)` of
its top face: up to time `1 / 2` it pushes every point up to the top face, and after that it moves
the top face along straight lines onto `c`. Unlike `TauCeti.openBoxContraction`, which aims at the
centre of the top face, it keeps each face `t j = c j` of the cube through `(1, c)` inside
itself (`TauCeti.openBoxContractionTo_update`), which is what lets the deformations of two maps
sharing such a face be glued. -/
def openBoxContractionTo (c : I^N) (t : I) (w : I × I^N) : I × I^N :=
  (Set.projIcc 0 1 zero_le_one ((w.1 : ℝ) + 2 * t),
    fun i ↦ Set.projIcc 0 1 zero_le_one ((w.2 i : ℝ) + max 0 (2 * (t : ℝ) - 1) * (c i - w.2 i)))

/-- The contraction of the open box onto `(1, c)` is jointly continuous in time and space. -/
theorem continuous_openBoxContractionTo (c : I^N) :
    Continuous fun q : I × (I × I^N) ↦ openBoxContractionTo c q.1 q.2 :=
  (continuous_projIcc.comp (by fun_prop)).prodMk
    (continuous_pi fun _ ↦ continuous_projIcc.comp (by fun_prop))

/-- At time `0` the contraction of the open box onto `(1, c)` is the identity. -/
@[simp]
theorem openBoxContractionTo_zero (c : I^N) (w : I × I^N) :
    openBoxContractionTo c 0 w = w := by
  ext1
  · simp [openBoxContractionTo]
  · funext i
    simp [openBoxContractionTo]

/-- At time `1` the contraction of the open box onto `(1, c)` is constant at `(1, c)`. -/
@[simp]
theorem openBoxContractionTo_one (c : I^N) (w : I × I^N) :
    openBoxContractionTo c 1 w = (1, c) := by
  ext1
  · exact projIcc_eq_one.2 (by simp; linarith [w.1.property.1])
  · funext i
    simp only [openBoxContractionTo, Set.Icc.coe_one]
    rw [show (w.2 i : ℝ) + max 0 (2 * 1 - 1) * (c i - w.2 i) = c i by norm_num, Set.projIcc_val]

/-- The contraction onto `(1, c)` keeps the open box `{1} × I^N ∪ I × ∂I^N` inside the boundary of
the cube. -/
theorem openBoxContractionTo_mem_prodBoundary (c : I^N) {w : I × I^N}
    (hw : w.1 = 1 ∨ w.2 ∈ Cube.boundary N) (t : I) :
    openBoxContractionTo c t w ∈ Cube.prodBoundary N := by
  refine Cube.mk_mem_prodBoundary ?_
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rcases hw with hw | hw
    · exact .inl (projIcc_eq_one.2 (by simp [hw]; linarith [t.property.1]))
    · refine .inr ?_
      have : max (0 : ℝ) (2 * t - 1) = 0 := max_eq_left (by linarith)
      simpa [openBoxContractionTo, this] using hw
  · exact .inl (projIcc_eq_one.2 (by linarith [w.1.property.1]))

/-- The contraction onto `(1, c)` keeps the face `t j = c j` inside itself, acting there as the
contraction onto any point with the same coordinates outside `j`. -/
theorem openBoxContractionTo_update [DecidableEq N] (c : I^N) (j : N) (e : I) (t : I)
    (s : I) (z : I^N) :
    openBoxContractionTo (Function.update c j e) t (s, Function.update z j e) =
      ((openBoxContractionTo c t (s, z)).1,
        Function.update (openBoxContractionTo c t (s, z)).2 j e) := by
  ext1
  · rfl
  · funext i
    by_cases hij : i = j
    · subst hij
      simp [openBoxContractionTo]
    · simp [openBoxContractionTo, Function.update_of_ne hij]

/-! ### The `sup` radius -/

variable [Fintype N]

/-- The `sup` radius of a cube point around the centre of the cube, normalised so that the
boundary has radius one. -/
def cubeRadius (z : I^N) : ℝ := 2 * dist z (cubeCenter : I^N)

theorem cubeRadius_def (z : I^N) : cubeRadius z = 2 * dist z (cubeCenter : I^N) := by
  unfold cubeRadius
  rfl

theorem continuous_cubeRadius : Continuous (cubeRadius : (I^N) → ℝ) := by
  unfold cubeRadius; fun_prop

theorem cubeRadius_nonneg (z : I^N) : 0 ≤ cubeRadius z := by
  rw [cubeRadius_def]; positivity

omit [Fintype N] in
theorem dist_apply_cubeCenter (z : I^N) (i : N) :
    dist (z i) ((cubeCenter : I^N) i) = |(z i : ℝ) - 1 / 2| := by
  rw [Subtype.dist_eq, Real.dist_eq]; rfl

theorem abs_sub_half_le_cubeRadius (z : I^N) (i : N) :
    |(z i : ℝ) - 1 / 2| ≤ cubeRadius z / 2 := by
  rw [cubeRadius_def, ← dist_apply_cubeCenter]
  have := dist_le_pi_dist z (cubeCenter : I^N) i
  linarith

theorem cubeRadius_le_one (z : I^N) : cubeRadius z ≤ 1 := by
  have h_one : (1 : ℝ) = 2 * (1 / 2) := by norm_num
  rw [cubeRadius_def, h_one]
  gcongr
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  rw [dist_apply_cubeCenter, abs_le]
  have h0 := (z i).property.1
  have h1 := (z i).property.2
  constructor <;> linarith

/-- A cube point has radius one exactly when it lies on the boundary of the cube. -/
theorem cubeRadius_eq_one_iff (z : I^N) : cubeRadius z = 1 ↔ z ∈ Cube.boundary N := by
  constructor
  · intro h
    by_contra hz
    simp only [Cube.boundary, Set.mem_ofPred_eq, not_exists, not_or] at hz
    have hlt : dist z (cubeCenter : I^N) < 1 / 2 := by
      rw [dist_pi_lt_iff (by norm_num)]
      intro i
      rw [dist_apply_cubeCenter, abs_lt]
      have h0 := (z i).property.1
      have h1 := (z i).property.2
      have e0 : (z i : ℝ) ≠ 0 := fun hc => (hz i).1 (Subtype.ext hc)
      have e1 : (z i : ℝ) ≠ 1 := fun hc => (hz i).2 (Subtype.ext hc)
      constructor <;> [rcases h0.lt_or_eq with h | h; rcases h1.lt_or_eq with h | h] <;>
        first
          | linarith
          | exact absurd h.symm e0
          | exact absurd h e1
    rw [cubeRadius_def] at h
    linarith
  · rintro ⟨i, hi⟩
    refine le_antisymm (cubeRadius_le_one z) ?_
    have h_one : (1 : ℝ) = 2 * (1 / 2) := by norm_num
    rw [cubeRadius_def, h_one]
    gcongr
    refine le_trans ?_ (dist_le_pi_dist z (cubeCenter : I^N) i)
    rw [dist_apply_cubeCenter]
    rcases hi with hi | hi <;> rw [hi] <;> norm_num

/-- Off the boundary of the cube, the radius is less than one, so `1 - r²` is positive. -/
theorem one_sub_cubeRadius_sq_pos {z : I^N} (hz : z ∉ Cube.boundary N) :
    0 < 1 - cubeRadius z ^ 2 := by
  have h := (cubeRadius_le_one z).lt_of_ne (mt (cubeRadius_eq_one_iff z).1 hz)
  nlinarith [cubeRadius_nonneg z]

/-- Radial rescaling by a factor `s ≥ 0` is honest, that is, the clamping in `TauCeti.cubeScale` is
inactive, as soon as the rescaled radius `s * cubeRadius z` is at most one. -/
theorem cubeScale_apply_coe {s : ℝ} (hs : 0 ≤ s) {z : I^N} (h : s * cubeRadius z ≤ 1) (i : N) :
    ((cubeScale s z i : I) : ℝ) = 1 / 2 + ((z i : ℝ) - 1 / 2) * s := by
  have hb := abs_sub_half_le_cubeRadius z i
  have habs : |((z i : ℝ) - 1 / 2) * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [abs_nonneg ((z i : ℝ) - 1 / 2)]
  rw [abs_le] at habs
  simp only [cubeScale]
  rw [Set.coe_projIcc, max_eq_right (by simp; linarith), min_eq_right (by linarith)]

omit [Fintype N] in
/-- Shrinking the cube towards its centre by a factor `s ∈ [0, 1]` moves each coordinate `z i` to
`1 / 2 + (z i - 1 / 2) s`. -/
theorem cubeScale_apply_coe_of_le_one {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (z : I^N) (i : N) :
    ((cubeScale s z i : I) : ℝ) = 1 / 2 + ((z i : ℝ) - 1 / 2) * s := by
  have h₀ := mul_nonneg (unitInterval.nonneg (z i)) hs₀
  have h₁ := mul_nonneg (sub_nonneg.2 (unitInterval.le_one (z i))) hs₀
  simp only [cubeScale]
  rw [Set.coe_projIcc, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]

omit [Fintype N] in
/-- Shrinking the cube towards its centre by a factor `s ∈ [0, 1)` lands in its interior. -/
theorem cubeScale_notMem_boundary {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) (z : I^N) :
    cubeScale s z ∉ Cube.boundary N := by
  rintro ⟨i, hi | hi⟩ <;> have h := congrArg Subtype.val hi <;>
    rw [cubeScale_apply_coe_of_le_one hs₀ hs₁.le] at h <;> push_cast at h <;>
    nlinarith [mul_nonneg (unitInterval.nonneg (z i)) hs₀,
      mul_nonneg (sub_nonneg.2 (unitInterval.le_one (z i))) hs₀]

/-- Rescaling radially by `s ≥ 0` multiplies the radius by `s`, provided the rescaled point still
fits in the cube. -/
theorem cubeRadius_cubeScale {s : ℝ} (hs : 0 ≤ s) {z : I^N} (h : s * cubeRadius z ≤ 1) :
    cubeRadius (cubeScale s z) = s * cubeRadius z := by
  have key : ∀ i : N, |((cubeScale s z i : I) : ℝ) - 1 / 2| = s * |(z i : ℝ) - 1 / 2| := by
    intro i
    have h_sub : (1 : ℝ) / 2 + ((z i : ℝ) - 1 / 2) * s - 1 / 2 =
        ((z i : ℝ) - 1 / 2) * s := by ring
    rw [cubeScale_apply_coe hs h i, h_sub, abs_mul, abs_of_nonneg hs, mul_comm]
  have hr := cubeRadius_nonneg z
  refine le_antisymm ?_ ?_
  · have h_mul : s * cubeRadius z = 2 * (s * cubeRadius z / 2) := by ring
    rw [cubeRadius_def, h_mul]
    gcongr
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [dist_apply_cubeCenter, key i]
    have := abs_sub_half_le_cubeRadius z i
    nlinarith
  · rcases eq_or_lt_of_le hs with hs0 | hs0
    · rw [← hs0, zero_mul]; exact cubeRadius_nonneg _
    have h_mul : s * (2 * dist z (cubeCenter : I^N)) =
        2 * (s * dist z (cubeCenter : I^N)) := by ring
    rw [cubeRadius_def, cubeRadius_def, h_mul]
    gcongr 2 * ?_
    rw [← le_div_iff₀' hs0, dist_pi_le_iff (by positivity)]
    intro i
    rw [dist_apply_cubeCenter, le_div_iff₀' hs0, ← key i, ← dist_apply_cubeCenter]
    exact dist_le_pi_dist _ _ i

/-- Rescaling a point of the boundary of the cube radially by `s ∈ [0, 1]` gives a point of
radius `s`. -/
theorem cubeRadius_cubeScale_of_mem_boundary {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {z : I^N}
    (hz : z ∈ Cube.boundary N) : cubeRadius (cubeScale s z) = s := by
  have hr := (cubeRadius_eq_one_iff z).2 hz
  rw [cubeRadius_cubeScale hs₀ (by rw [hr, mul_one]; exact hs₁), hr, mul_one]

/-- Rescaling radially by a positive factor `s` is injective on the points whose rescaled radius
still fits in the cube. -/
theorem cubeScale_injOn {s : ℝ} (hs : 0 < s) :
    Set.InjOn (cubeScale (N := N) s) {z | s * cubeRadius z ≤ 1} := fun z hz z' hz' h ↦
  funext fun i ↦ Subtype.ext <| by
    have h₁ := cubeScale_apply_coe hs.le hz i
    rw [h, cubeScale_apply_coe hs.le hz' i] at h₁
    exact (sub_left_inj.1 (mul_right_cancel₀ hs.ne' (add_left_cancel h₁))).symm

/-- Rescaling radially by `s ≥ 1` maps the points whose rescaled radius fits in the cube onto the
cube: `y` is the rescaling of `TauCeti.cubeScale s⁻¹ y`. -/
theorem exists_cubeScale_eq {s : ℝ} (hs : 1 ≤ s) (y : I^N) :
    ∃ z, s * cubeRadius z ≤ 1 ∧ cubeScale s z = y := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hy := cubeRadius_le_one y
  have hinv : s⁻¹ * cubeRadius y ≤ 1 := by
    nlinarith [inv_le_one_of_one_le₀ hs, cubeRadius_nonneg y]
  have hr : s * cubeRadius (cubeScale s⁻¹ y) = cubeRadius y := by
    rw [cubeRadius_cubeScale (inv_nonneg.2 hs0.le) hinv, ← mul_assoc, mul_inv_cancel₀ hs0.ne',
      one_mul]
  refine ⟨cubeScale s⁻¹ y, hr ▸ hy, funext fun i ↦ Subtype.ext ?_⟩
  rw [cubeScale_apply_coe hs0.le (hr ▸ hy), cubeScale_apply_coe (inv_nonneg.2 hs0.le) hinv]
  field_simp
  ring


/-! ### The cube as the closed unit ball of the sup norm -/

/-- The radius of a cube point is the sup norm of its image under the affine homeomorphism
`TauCeti.cubeHomeomorphClosedBall` onto the closed unit ball: coordinatewise,
`|2 * t - 1| = 2 * |t - 1 / 2|`. -/
theorem norm_cubeHomeomorphClosedBall (y : I^N) :
    ‖(cubeHomeomorphClosedBall N y : N → ℝ)‖ = cubeRadius y := by
  have hcoord (i : N) :
      ‖(cubeHomeomorphClosedBall N y : N → ℝ) i‖ = 2 * dist (y i) ((cubeCenter : I^N) i) := by
    rw [coe_cubeHomeomorphClosedBall_apply, dist_apply_cubeCenter, Real.norm_eq_abs,
      ← abs_two, ← abs_mul, abs_two]
    congr 1
    ring
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (cubeRadius_nonneg y)).2 fun i ↦ ?_) ?_
  · rw [hcoord, cubeRadius_def]
    gcongr
    exact dist_le_pi_dist y cubeCenter i
  · rw [cubeRadius_def, ← le_div_iff₀' two_pos, dist_pi_le_iff (by positivity)]
    intro i
    rw [le_div_iff₀' two_pos, ← hcoord]
    exact norm_le_pi_norm _ i

/-- The homeomorphism `TauCeti.cubeHomeomorphClosedBall` sends a cube point to the unit sphere of
the sup norm exactly when it lies on the boundary of the cube. -/
theorem norm_cubeHomeomorphClosedBall_eq_one_iff (y : I^N) :
    ‖(cubeHomeomorphClosedBall N y : N → ℝ)‖ = 1 ↔ y ∈ Cube.boundary N := by
  rw [norm_cubeHomeomorphClosedBall, cubeRadius_eq_one_iff]

/-- Rescaling the cube by `c ∈ [0, 1]` about its centre rescales its image in the closed unit ball
of the sup norm by `c`. -/
theorem coe_cubeHomeomorphClosedBall_cubeScale {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (y : I^N) :
    (cubeHomeomorphClosedBall N (cubeScale c y) : N → ℝ) =
      c • (cubeHomeomorphClosedBall N y : N → ℝ) := by
  funext i
  simp only [coe_cubeHomeomorphClosedBall_apply, cubeScale_apply_coe_of_le_one hc₀ hc₁,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The closed unit ball of the sup norm on `Fin (n + 1) → ℝ` is the cube `I × I^(Fin n)`, through
the affine homeomorphism `TauCeti.cubeHomeomorphClosedBall` followed by splitting off the first
coordinate. -/
def closedBallHomeomorphProd (n : ℕ) :
    Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 ≃ₜ I × I^(Fin n) :=
  (cubeHomeomorphClosedBall (Fin (n + 1))).symm.trans (cubeSplitHomeomorph n)

@[simp]
theorem closedBallHomeomorphProd_apply {n : ℕ} (x : Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) :
    closedBallHomeomorphProd n x = ((cubeHomeomorphClosedBall (Fin (n + 1))).symm x 0,
      Fin.tail ((cubeHomeomorphClosedBall (Fin (n + 1))).symm x)) :=
  cubeSplitHomeomorph_apply _

@[simp]
theorem closedBallHomeomorphProd_symm_apply {n : ℕ} (q : I × I^(Fin n)) :
    (closedBallHomeomorphProd n).symm q =
      cubeHomeomorphClosedBall (Fin (n + 1)) (Fin.cons q.1 q.2) :=
  congrArg _ (cubeSplitHomeomorph_symm_apply q)

/-- `TauCeti.closedBallHomeomorphProd` carries the unit sphere onto the boundary of
`I × I^(Fin n)`. -/
theorem closedBallHomeomorphProd_mem_prodBoundary_iff {n : ℕ}
    (x : Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) :
    closedBallHomeomorphProd n x ∈ Cube.prodBoundary (Fin n) ↔
      (x : Fin (n + 1) → ℝ) ∈ Metric.sphere 0 1 := by
  have hx : ‖(x : Fin (n + 1) → ℝ)‖ = 1 ↔
      (cubeHomeomorphClosedBall (Fin (n + 1))).symm x ∈ Cube.boundary (Fin (n + 1)) := by
    rw [← norm_cubeHomeomorphClosedBall_eq_one_iff, Homeomorph.apply_symm_apply]
  rw [mem_sphere_zero_iff_norm, hx, closedBallHomeomorphProd, Homeomorph.trans_apply,
    cubeSplitHomeomorph_mem_prodBoundary_iff]

/-- Identification of the unit square `I × I` with the closed unit ball of any two-dimensional real
normed space, carrying the boundary of the square onto the unit sphere. -/
def squareHomeomorphClosedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Module.finrank ℝ F = 2) :
    (I × I) ≃ₜ Metric.closedBall (0 : F) 1 :=
  haveI : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  Homeomorph.finTwoArrow.symm.trans <|
    (cubeHomeomorphClosedBall (Fin 2)).trans <|
      closedBallHomeomorphOfFinrankEq (by simp [hF])

/-- `TauCeti.squareHomeomorphClosedBall` acts as the composition of
`Homeomorph.finTwoArrow.symm`, `TauCeti.cubeHomeomorphClosedBall`, and
`TauCeti.closedBallHomeomorphOfFinrankEq`. -/
theorem coe_squareHomeomorphClosedBall_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 2) (p : I × I) :
    (squareHomeomorphClosedBall hF p : F) =
      (haveI : FiniteDimensional ℝ F := .of_finrank_pos (by omega);
        closedBallHomeomorphOfFinrankEq (E := Fin 2 → ℝ) (F := F) (by simp [hF])
          (cubeHomeomorphClosedBall (Fin 2) (Homeomorph.finTwoArrow.symm p)) : F) := by
  rfl

/-- `TauCeti.squareHomeomorphClosedBall` carries a point of the unit square onto the unit sphere
exactly when it lies on `TauCeti.squareBoundary`. -/
@[simp]
theorem norm_squareHomeomorphClosedBall_eq_one_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 2) (p : I × I) :
    ‖(squareHomeomorphClosedBall hF p : F)‖ = 1 ↔ p ∈ squareBoundary := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  rw [coe_squareHomeomorphClosedBall_apply, norm_closedBallHomeomorphOfFinrankEq_eq_one_iff,
    norm_cubeHomeomorphClosedBall_eq_one_iff, ← Set.mem_preimage,
    ← squareBoundary_eq_preimage_cubeBoundary]

/-- Restricting `TauCeti.squareHomeomorphClosedBall` to the boundary of the unit square gives a
homeomorphism `TauCeti.squareBoundary ≃ₜ Metric.sphere (0 : F) 1`. -/
def squareBoundaryHomeomorphSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Module.finrank ℝ F = 2) : squareBoundary ≃ₜ Metric.sphere (0 : F) 1 :=
  ((squareHomeomorphClosedBall hF).subtype fun p =>
    (norm_squareHomeomorphClosedBall_eq_one_iff hF p).symm.trans
      mem_sphere_zero_iff_norm.symm).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange fun _ hx =>
      ⟨⟨_, Metric.sphere_subset_closedBall hx⟩, rfl⟩)

/-- Coercing the image of a boundary point under `TauCeti.squareBoundaryHomeomorphSphere` to the
ambient space gives the same point as `TauCeti.squareHomeomorphClosedBall`. -/
@[simp]
theorem coe_squareBoundaryHomeomorphSphere_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 2) (p : squareBoundary) :
    (squareBoundaryHomeomorphSphere hF p : F) = squareHomeomorphClosedBall hF p := by
  dsimp [squareBoundaryHomeomorphSphere]
  exact Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe _ _ _

end TauCeti
