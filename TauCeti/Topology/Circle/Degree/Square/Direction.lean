/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import TauCeti.Topology.Circle.Degree.Square
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# The boundary of the square as a circle

The direction from the centre of the square (`TauCeti.squareCenterDirection`) identifies the
boundary `∂I²` of the square with the unit circle. Its inverse is the point
`TauCeti.squareBoundaryPoint ζ` of `∂I²` in the direction `ζ` seen from the centre, which lies on
the boundary (`TauCeti.squareBoundaryPoint_mem_boundary`). The two maps are mutually inverse
(`TauCeti.squareCenterDirection_squareBoundaryPoint`,
`TauCeti.squareBoundaryPoint_squareCenterDirection`).

Both this point and the radial disc `TauCeti.squareDisc : 𝔻 → I²` below are read off the
direction-preserving radial homeomorphism `ContinuousLinearEquiv.unitBallHomeomorph` from the
closed unit disc of `ℂ` onto the closed unit ball of the sup norm on `Fin 2 → ℝ`, which is the
square through `TauCeti.cubeHomeomorphClosedBall`. So they are continuous, and the point of
`∂I²` in the direction `ζ` has offset from the centre a positive multiple of `ζ`.

So a map `Γ` continuous on `∂I²` with values in the circle can be read as the circle map
`u = Γ ∘ squareBoundaryPoint`, and its degree around the boundary of the square is the degree of
`u` (`TauCeti.circleDegree_eq_squareBoundaryDegree`). This is what compares degrees around the
boundary of the square with winding numbers along round circles, such as the zero charges of discs.
Since the direction from the centre has degree `1`
(`TauCeti.squareBoundaryDegree_squareCenterDirection`), the composition law
`TauCeti.squareBoundaryDegree_comp` applied to `Γ = u ∘ squareCenterDirection` on `∂I²` gives the
comparison.

The disc `TauCeti.squareDisc` maps the open unit disc onto the open square radially: it sends
`ρ ζ`, for `0 ≤ ρ < 1` and `ζ` on the unit circle, to the point at `sup` radius `ρ` from the
centre (`TauCeti.cubeRadius`) in the direction `ζ`, the rescaling by `ρ` of the point of `∂I²` in
the direction `ζ` (`TauCeti.squareDisc_apply_of_coe_eq_mul`). So it carries the circle of radius
`ρ` onto the boundary of the square shrunk by `ρ` about its centre.

## Main definitions

* `TauCeti.squareBoundaryPoint`: the point of `∂I²` in a given direction from the centre.
* `TauCeti.squareDisc`: the radial map of the open unit disc onto the open square.

## Main results

* `TauCeti.squareBoundaryPoint_mem_boundary`, `TauCeti.squareCenterDirection_squareBoundaryPoint`,
  `TauCeti.squareBoundaryPoint_squareCenterDirection`: `squareBoundaryPoint` is a map onto
  `∂I²` inverse to the direction from the centre.
* `TauCeti.circleDegree_eq_squareBoundaryDegree`: the degree around the boundary of the square is
  the degree of the map read on the circle of directions.
* `TauCeti.squareDisc_eq_cubeScale`, `TauCeti.squareDisc_apply_of_coe_eq_mul`,
  `TauCeti.cubeRadius_squareDisc`: `squareDisc z` is the point of `∂I²` in the direction of `z`
  rescaled by `|z|`, so it has `sup` radius `|z|` from the centre.
* `TauCeti.squareDisc_injective`, `TauCeti.range_squareDisc`: `squareDisc` is a bijection of the
  open unit disc onto the open square.
-/

public section

noncomputable section

open Metric Set
open scoped unitInterval Complex.UnitDisc

namespace TauCeti

/-! ### The radial map of the closed disc onto the square -/

/-- The real coordinates `(Re z, Im z)` of a complex number, as a point of `Fin 2 → ℝ`. -/
private abbrev complexCoord : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- The offset from the centre of a point of the square is half its image in the closed unit ball
of the sup norm, read as a complex number. -/
private theorem squareCenterOffset_eq_smul (y : Fin 2 → I) :
    squareCenterOffset y =
      (1 / 2 : ℝ) • complexCoord.symm (cubeHomeomorphClosedBall (Fin 2) y : Fin 2 → ℝ) := by
  apply Complex.ext <;>
    simp [Complex.equivRealProdCLM_symm_apply, coe_cubeHomeomorphClosedBall_apply] <;> ring

/-- The point of the square whose image in the closed unit ball of the sup norm is the radial
rescaling `ContinuousLinearEquiv.unitBallHomeomorph` of a point `z` of the closed unit disc. -/
private def squareOfDisc (z : ℂ) (hz : ‖z‖ ≤ 1) : Fin 2 → I :=
  (cubeHomeomorphClosedBall (Fin 2)).symm
    ⟨complexCoord.unitBallHomeomorph z, mem_closedBall_zero_iff.2 (by simpa using hz)⟩

private theorem coe_cubeHomeomorphClosedBall_squareOfDisc (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (cubeHomeomorphClosedBall (Fin 2) (squareOfDisc z hz) : Fin 2 → ℝ) =
      complexCoord.unitBallHomeomorph z := by
  rw [squareOfDisc, Homeomorph.apply_symm_apply]

private theorem continuous_squareOfDisc {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ 1) : Continuous fun x ↦ squareOfDisc (f x) (h x) :=
  (cubeHomeomorphClosedBall (Fin 2)).symm.continuous.comp
    ((complexCoord.unitBallHomeomorph.continuous.comp hf).subtype_mk _)

/-- The offset from the centre of `squareOfDisc z` is a nonnegative multiple of `z`. -/
private theorem exists_squareCenterOffset_squareOfDisc (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ k : ℝ, 0 ≤ k ∧ squareCenterOffset (squareOfDisc z hz) = k * z := by
  obtain ⟨r, hr, h⟩ := complexCoord.exists_nonneg_unitBallHomeomorph_eq_smul z
  refine ⟨1 / 2 * r, mul_nonneg (by norm_num) hr, ?_⟩
  rw [squareCenterOffset_eq_smul, coe_cubeHomeomorphClosedBall_squareOfDisc, h, map_smul,
    ContinuousLinearEquiv.symm_apply_apply, smul_smul, Complex.real_smul]

/-- `squareOfDisc` sends `c z`, for `c ∈ [0, 1]`, to the rescaling by `c` of `squareOfDisc z`. -/
private theorem squareOfDisc_eq_cubeScale {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : w = c * z) :
    squareOfDisc w hw = cubeScale c (squareOfDisc z hz) := by
  subst h
  refine (cubeHomeomorphClosedBall (Fin 2)).injective (Subtype.ext ?_)
  rw [coe_cubeHomeomorphClosedBall_cubeScale hc₀ hc₁, coe_cubeHomeomorphClosedBall_squareOfDisc,
    coe_cubeHomeomorphClosedBall_squareOfDisc, ContinuousLinearEquiv.unitBallHomeomorph_apply,
    ContinuousLinearEquiv.unitBallHomeomorph_apply, ← Complex.real_smul, map_smul,
    gaugeRescale_smul _ _ hc₀]

/-! ### The point of the boundary in a given direction -/

/-- The **point of the boundary of the square in the direction `ζ`** from its centre: its offset
from the centre `(1/2, 1/2)`, read as the complex number `(s - 1/2) + (t - 1/2) i`, is a positive
multiple of `ζ`. It lies on `∂I²` (`TauCeti.squareBoundaryPoint_mem_boundary`) and is inverse to
the direction from the centre (`TauCeti.squareCenterDirection_squareBoundaryPoint`,
`TauCeti.squareBoundaryPoint_squareCenterDirection`). -/
def squareBoundaryPoint : C(Circle, Fin 2 → I) where
  toFun ζ := squareOfDisc ζ (Circle.norm_coe ζ).le
  continuous_toFun := continuous_squareOfDisc continuous_subtypeVal fun ζ ↦ (Circle.norm_coe ζ).le

private theorem squareBoundaryPoint_apply (ζ : Circle) :
    squareBoundaryPoint ζ = squareOfDisc ζ (Circle.norm_coe ζ).le :=
  rfl

/-- The point in the direction `ζ` lies on the boundary of the square. -/
theorem squareBoundaryPoint_mem_boundary (ζ : Circle) :
    squareBoundaryPoint ζ ∈ Cube.boundary (Fin 2) := by
  rw [← norm_cubeHomeomorphClosedBall_eq_one_iff]
  simp [squareBoundaryPoint_apply, coe_cubeHomeomorphClosedBall_squareOfDisc]

/-- The direction from the centre of the point of the boundary in the direction `ζ` is `ζ`. -/
@[simp]
theorem squareCenterDirection_squareBoundaryPoint (ζ : Circle) :
    squareCenterDirection (squareBoundaryPoint ζ) = ζ := by
  obtain ⟨k, hk, hoff⟩ := exists_squareCenterOffset_squareOfDisc (ζ : ℂ) (by simp)
  have hne : squareCenterOffset (squareBoundaryPoint ζ) ≠ 0 :=
    squareCenterOffset_ne_zero_of_mem (squareBoundaryPoint_mem_boundary ζ)
  rw [squareBoundaryPoint_apply] at hne ⊢
  -- The offset `k ζ` is not `0` on the boundary, so `k > 0`.
  have hk₀ : 0 < k := hk.lt_of_ne fun h ↦ hne (by rw [hoff, ← h, Complex.ofReal_zero, zero_mul])
  ext1
  rw [coe_squareCenterDirection hne, hoff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg hk, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hk₀.ne')]

/-- A point of the boundary of the square is the point of the boundary in its direction from the
centre. -/
theorem squareBoundaryPoint_squareCenterDirection {y : Fin 2 → I}
    (hy : y ∈ Cube.boundary (Fin 2)) : squareBoundaryPoint (squareCenterDirection y) = y := by
  -- `y` is the point of the boundary in the direction of the unit vector `ζ` it comes from.
  have hζ : ‖complexCoord.unitBallHomeomorph.symm (cubeHomeomorphClosedBall (Fin 2) y)‖ = 1 := by
    simpa [norm_cubeHomeomorphClosedBall_eq_one_iff] using hy
  set ζ : Circle := ⟨_, mem_sphere_zero_iff_norm.2 hζ⟩
  have hy' : squareBoundaryPoint ζ = y := by
    refine (cubeHomeomorphClosedBall (Fin 2)).injective (Subtype.ext ?_)
    rw [squareBoundaryPoint_apply, coe_cubeHomeomorphClosedBall_squareOfDisc]
    exact complexCoord.unitBallHomeomorph.apply_symm_apply _
  rw [← hy', squareCenterDirection_squareBoundaryPoint]

/-- **Degrees around the boundary of the square are degrees of circle maps.** If `u` is a circle
map reading `Γ` in the direction from the centre, `u ζ = Γ (squareBoundaryPoint ζ)`, then the
degree of `Γ` around the boundary of the square is the degree of `u`. (On `∂I²`, `Γ` is then
`u ∘ squareCenterDirection`, so it is continuous there.) -/
theorem circleDegree_eq_squareBoundaryDegree {Γ : (Fin 2 → I) → Circle} {u : C(Circle, Circle)}
    (hu : ∀ ζ, u ζ = Γ (squareBoundaryPoint ζ)) :
    u.circleDegree = squareBoundaryDegree Γ := by
  have h : squareBoundaryDegree Γ = squareBoundaryDegree (u ∘ squareCenterDirection) :=
    squareBoundaryDegree_congr fun y hy ↦ by
      rw [Function.comp_apply, hu, squareBoundaryPoint_squareCenterDirection hy]
  rw [h, squareBoundaryDegree_comp u continuousOn_squareCenterDirection,
    squareBoundaryDegree_squareCenterDirection, mul_one]

/-! ### The radial disc -/

/-- The **radial map of the unit disc onto the open square**: `z` goes to the point of the square at
`sup` radius `|z|` from the centre (`TauCeti.cubeRadius_squareDisc`) in the direction of `z`, the
point of `∂I²` in the direction `z / |z|` (`TauCeti.squareBoundaryPoint`) rescaled by `|z|` about
the centre (`TauCeti.squareDisc_apply_of_coe_eq_mul`). It sends the circle of radius `ρ < 1` onto
the boundary of the square shrunk by `ρ`. -/
def squareDisc : C(𝔻, Fin 2 → I) where
  toFun z := squareOfDisc z z.norm_lt_one.le
  continuous_toFun := continuous_squareOfDisc Complex.UnitDisc.continuous_coe
    fun z ↦ z.norm_lt_one.le

private theorem squareDisc_apply (z : 𝔻) : squareDisc z = squareOfDisc z z.norm_lt_one.le :=
  rfl

/-- `TauCeti.squareDisc` sends `z = ρ ζ`, with `ρ ≥ 0` and `ζ` on the unit circle, to the point of
`∂I²` in the direction `ζ` rescaled by `ρ` about the centre. -/
theorem squareDisc_apply_of_coe_eq_mul {z : 𝔻} {ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : Circle}
    (hz : (z : ℂ) = ρ * ζ) : squareDisc z = cubeScale ρ (squareBoundaryPoint ζ) := by
  have hρ₁ : ρ ≤ 1 := by
    have h := z.norm_lt_one.le
    rwa [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ] at h
  rw [squareDisc_apply, squareBoundaryPoint_apply]
  exact squareOfDisc_eq_cubeScale hρ hρ₁ _ _ hz

/-- `TauCeti.squareDisc z` is the point of `∂I²` in the direction of `z`
(`Complex.circleDirection`) rescaled by `|z|` about the centre. For a given polar form
`z = ρ ζ`, see `TauCeti.squareDisc_apply_of_coe_eq_mul`. -/
theorem squareDisc_eq_cubeScale (z : 𝔻) :
    squareDisc z = cubeScale ‖(z : ℂ)‖ (squareBoundaryPoint (z : ℂ).circleDirection) :=
  squareOfDisc_eq_cubeScale (norm_nonneg _) z.norm_lt_one.le (Circle.norm_coe _).le
    z.norm_lt_one.le (Complex.ofReal_norm_mul_circleDirection _).symm

/-- `TauCeti.squareDisc` sends the centre of the disc to the centre of the square. -/
@[simp]
theorem squareDisc_zero : squareDisc 0 = cubeCenter := by
  rw [squareDisc_eq_cubeScale, Complex.UnitDisc.coe_zero, norm_zero, cubeScale_zero]

/-- `TauCeti.squareDisc z` has `sup` radius `|z|` from the centre of the square. -/
@[simp]
theorem cubeRadius_squareDisc (z : 𝔻) : cubeRadius (squareDisc z) = ‖(z : ℂ)‖ := by
  rw [squareDisc_eq_cubeScale, cubeRadius_cubeScale_of_mem_boundary (norm_nonneg _)
    z.norm_lt_one.le (squareBoundaryPoint_mem_boundary _)]

/-- `TauCeti.squareDisc` lands in the open square. -/
theorem squareDisc_notMem_boundary (z : 𝔻) : squareDisc z ∉ Cube.boundary (Fin 2) := fun h ↦
  z.norm_ne_one (by rw [← cubeRadius_squareDisc, (cubeRadius_eq_one_iff _).2 h])

/-- `TauCeti.squareDisc` is injective. -/
theorem squareDisc_injective : Function.Injective squareDisc := fun z w h ↦ by
  rw [squareDisc_apply, squareDisc_apply] at h
  have h' := congrArg (fun y ↦ (cubeHomeomorphClosedBall (Fin 2) y : Fin 2 → ℝ)) h
  simp only [coe_cubeHomeomorphClosedBall_squareOfDisc] at h'
  exact Complex.UnitDisc.coe_injective (complexCoord.unitBallHomeomorph.injective h')

/-- `TauCeti.squareDisc` maps onto the open square. -/
theorem range_squareDisc : range squareDisc = (Cube.boundary (Fin 2))ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 squareDisc_notMem_boundary) fun y hy ↦ ?_
  -- `y` comes from the point of the open disc that `unitBallHomeomorph` sends to its image.
  set x := complexCoord.unitBallHomeomorph.symm (cubeHomeomorphClosedBall (Fin 2) y)
  have hx : ‖x‖ < 1 := by
    rw [ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff,
      norm_cubeHomeomorphClosedBall]
    exact (cubeRadius_le_one y).lt_of_ne fun h ↦ hy ((cubeRadius_eq_one_iff y).1 h)
  refine ⟨.mk x hx, (cubeHomeomorphClosedBall (Fin 2)).injective (Subtype.ext ?_)⟩
  rw [squareDisc_apply, coe_cubeHomeomorphClosedBall_squareOfDisc, Complex.UnitDisc.coe_mk]
  exact complexCoord.unitBallHomeomorph.apply_symm_apply _

end TauCeti
