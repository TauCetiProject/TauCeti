/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Degree.Square
public import TauCeti.Topology.Circle.FreeLoop
import TauCeti.Topology.Circle.Lift
import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The boundary of the square as a circle

The direction from the centre of the square (`TauCeti.squareCenterDirection`) identifies the
boundary `∂I²` of the square with the unit circle. Its inverse is the point
`TauCeti.squareBoundaryPoint ζ` of `∂I²` in the direction `ζ` seen from the centre: the point with
offset `ζ / (2 max (|Re ζ|, |Im ζ|))` from the centre, which lies on the boundary since its larger
coordinate offset is `± 1/2` (`TauCeti.squareBoundaryPoint_mem_boundary`). The two maps are
mutually inverse (`TauCeti.squareCenterDirection_squareBoundaryPoint`,
`TauCeti.squareBoundaryPoint_squareCenterDirection`).

So a map `Γ` continuous on `∂I²` with values in the circle can be read as the circle map
`u = Γ ∘ squareBoundaryPoint`, and its degree around the boundary of the square is the degree of
`u` (`TauCeti.circleDegree_eq_squareBoundaryDegree`). This is what compares degrees around the
boundary of the square with winding numbers along round circles, such as the zero charges of discs.
It rests on the composition law of `TauCeti.squareBoundaryDegree`: for a circle map `g`,
`deg (g ∘ Γ) = deg g · deg Γ` (`TauCeti.squareBoundaryDegree_comp`), since the degree around the
boundary of the square is the degree of the circle map tracing the boundary loop, and degrees of
circle maps multiply under composition (`ContinuousMap.circleDegree_comp`).

Since the direction from the centre has degree `1`
(`TauCeti.squareBoundaryDegree_squareCenterDirection`), the composition law applied to
`Γ = u ∘ squareCenterDirection` on `∂I²` gives the comparison.

## Main definitions

* `TauCeti.squareBoundaryPoint`: the point of `∂I²` in a given direction from the centre.

## Main results

* `TauCeti.squareBoundaryPoint_mem_boundary`, `TauCeti.squareCenterDirection_squareBoundaryPoint`,
  `TauCeti.squareBoundaryPoint_squareCenterDirection`: `squareBoundaryPoint` is a map onto
  `∂I²` inverse to the direction from the centre.
* `TauCeti.squareBoundaryDegree_comp`: composition with circle maps.
* `TauCeti.circleDegree_eq_squareBoundaryDegree`: the degree around the boundary of the square is
  the degree of the map read on the circle of directions.
-/

public section

noncomputable section

open Set
open scoped unitInterval

namespace TauCeti

/-! ### The point of the boundary in a given direction -/

/-- The point of the square with offset `w` from the centre, clamped into the square; for
`|Re w|, |Im w| ≤ 1/2` its offset from the centre is `w` (`squareCenterOffset_squareOfOffset`). -/
private def squareOfOffset (w : ℂ) : Fin 2 → I :=
  ![projIcc 0 1 zero_le_one (1 / 2 + w.re), projIcc 0 1 zero_le_one (1 / 2 + w.im)]

private theorem continuous_squareOfOffset : Continuous squareOfOffset :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
    · exact (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)

private theorem squareCenterOffset_squareOfOffset {w : ℂ} (hre : |w.re| ≤ 1 / 2)
    (him : |w.im| ≤ 1 / 2) : squareCenterOffset (squareOfOffset w) = w := by
  rw [abs_le] at hre him
  apply Complex.ext
  · rw [re_squareCenterOffset]
    simp only [squareOfOffset, Matrix.cons_val_zero, Set.coe_projIcc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [im_squareCenterOffset]
    simp only [squareOfOffset, Matrix.cons_val_one, Matrix.cons_val_zero, Set.coe_projIcc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private theorem squareOfOffset_squareCenterOffset (y : Fin 2 → I) :
    squareOfOffset (squareCenterOffset y) = y := by
  funext i
  fin_cases i <;> simp [squareOfOffset, Set.projIcc_of_mem _ (y _).property]

/-- The larger of the absolute values of the coordinates of a point of the circle is positive. -/
private theorem max_abs_re_abs_im_pos (ζ : Circle) : 0 < max |(ζ : ℂ).re| |(ζ : ℂ).im| := by
  have h := Complex.norm_le_sqrt_two_mul_max (ζ : ℂ)
  rw [Circle.norm_coe] at h
  by_contra hle
  nlinarith [Real.sqrt_nonneg 2, le_of_not_gt hle]

/-- The offset from the centre of the point of `∂I²` in the direction `ζ`. -/
private def squareBoundaryOffset (ζ : Circle) : ℂ :=
  (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹ • (ζ : ℂ)

private theorem abs_re_squareBoundaryOffset_le (ζ : Circle) :
    |(squareBoundaryOffset ζ).re| ≤ 1 / 2 := by
  have hm := max_abs_re_abs_im_pos ζ
  rw [squareBoundaryOffset, Complex.smul_re, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith [le_max_left |(ζ : ℂ).re| |(ζ : ℂ).im|]

private theorem abs_im_squareBoundaryOffset_le (ζ : Circle) :
    |(squareBoundaryOffset ζ).im| ≤ 1 / 2 := by
  have hm := max_abs_re_abs_im_pos ζ
  rw [squareBoundaryOffset, Complex.smul_im, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith [le_max_right |(ζ : ℂ).re| |(ζ : ℂ).im|]

private theorem continuous_squareBoundaryOffset : Continuous squareBoundaryOffset :=
  Continuous.smul (f := fun ζ : Circle ↦ (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹)
    (g := fun ζ : Circle ↦ (ζ : ℂ))
    ((by fun_prop : Continuous fun ζ : Circle ↦ 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|).inv₀
      fun ζ ↦ by have := max_abs_re_abs_im_pos ζ; positivity) (by fun_prop)

/-- The **point of the boundary of the square in the direction `ζ`** from its centre: the point
whose offset from the centre `(1/2, 1/2)`, read as the complex number
`(s - 1/2) + (t - 1/2) i`, is `ζ / (2 max (|Re ζ|, |Im ζ|))`. It lies on `∂I²`
(`TauCeti.squareBoundaryPoint_mem_boundary`) and is inverse to the direction from the centre
(`TauCeti.squareCenterDirection_squareBoundaryPoint`,
`TauCeti.squareBoundaryPoint_squareCenterDirection`). -/
def squareBoundaryPoint : C(Circle, Fin 2 → I) where
  toFun ζ := squareOfOffset (squareBoundaryOffset ζ)
  continuous_toFun := continuous_squareOfOffset.comp continuous_squareBoundaryOffset

private theorem squareBoundaryPoint_apply (ζ : Circle) :
    squareBoundaryPoint ζ = squareOfOffset (squareBoundaryOffset ζ) :=
  rfl

/-- The offset from the centre of the point of the boundary in the direction `ζ` is
`ζ / (2 max (|Re ζ|, |Im ζ|))`. -/
theorem squareCenterOffset_squareBoundaryPoint (ζ : Circle) :
    squareCenterOffset (squareBoundaryPoint ζ) =
      (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹ • (ζ : ℂ) :=
  squareCenterOffset_squareOfOffset (abs_re_squareBoundaryOffset_le ζ)
    (abs_im_squareBoundaryOffset_le ζ)

/-- The point in the direction `ζ` lies on the boundary of the square. -/
theorem squareBoundaryPoint_mem_boundary (ζ : Circle) :
    squareBoundaryPoint ζ ∈ Cube.boundary (Fin 2) := by
  have hm := max_abs_re_abs_im_pos ζ
  have hoff := squareCenterOffset_squareBoundaryPoint ζ
  set y := squareBoundaryPoint ζ
  -- The coordinate of larger absolute value has offset `± 1/2`.
  have hkey : ∀ i : Fin 2, |((y i : I) : ℝ) - 1 / 2| = 1 / 2 → y ∈ Cube.boundary (Fin 2) := by
    intro i hi
    refine ⟨i, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hi with h | h
    · exact Or.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
    · exact Or.inl (Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith))
  have hre : (y 0 : ℝ) - 1 / 2 = (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹ * (ζ : ℂ).re := by
    simpa using congrArg Complex.re hoff
  have him : (y 1 : ℝ) - 1 / 2 = (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹ * (ζ : ℂ).im := by
    simpa using congrArg Complex.im hoff
  rcases le_total |(ζ : ℂ).im| |(ζ : ℂ).re| with h | h
  · refine hkey 0 ?_
    rw [hre, abs_mul, abs_inv, abs_of_pos (by positivity), max_eq_left h]
    field_simp [(lt_of_lt_of_le hm (max_eq_left h).le).ne']
  · refine hkey 1 ?_
    rw [him, abs_mul, abs_inv, abs_of_pos (by positivity), max_eq_right h]
    field_simp [(lt_of_lt_of_le hm (max_eq_right h).le).ne']

/-- The direction from the centre of the point of the boundary in the direction `ζ` is `ζ`. -/
@[simp]
theorem squareCenterDirection_squareBoundaryPoint (ζ : Circle) :
    squareCenterDirection (squareBoundaryPoint ζ) = ζ := by
  have hk : 0 < (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)⁻¹ := by
    have := max_abs_re_abs_im_pos ζ
    positivity
  have hne : squareCenterOffset (squareBoundaryPoint ζ) ≠ 0 :=
    squareCenterOffset_ne_zero_of_mem (squareBoundaryPoint_mem_boundary ζ)
  ext1
  rw [coe_squareCenterDirection hne, squareCenterOffset_squareBoundaryPoint, norm_smul,
    Circle.norm_coe, mul_one, Real.norm_of_nonneg hk.le, Complex.real_smul]
  have hm : ((max |(ζ : ℂ).re| |(ζ : ℂ).im| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (max_abs_re_abs_im_pos ζ).ne'
  push_cast
  field_simp

/-- A point of the boundary of the square is the point of the boundary in its direction from the
centre. -/
theorem squareBoundaryPoint_squareCenterDirection {y : Fin 2 → I}
    (hy : y ∈ Cube.boundary (Fin 2)) : squareBoundaryPoint (squareCenterDirection y) = y := by
  set c := squareCenterOffset y with hcdef
  have hc : c ≠ 0 := squareCenterOffset_ne_zero_of_mem hy
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  -- On the boundary the larger coordinate offset from the centre is `1/2`.
  have habs (i : Fin 2) : |((y i : I) : ℝ) - 1 / 2| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [(y i).property.1], by linarith [(y i).property.2]⟩
  have hmax : max |c.re| |c.im| = 1 / 2 := by
    rw [hcdef, re_squareCenterOffset, im_squareCenterOffset]
    refine le_antisymm (max_le (habs 0) (habs 1)) ?_
    obtain ⟨i, hi⟩ := hy
    have hi' : |((y i : I) : ℝ) - 1 / 2| = 1 / 2 := by
      rcases hi with hi | hi <;> norm_num [hi]
    fin_cases i
    · exact hi'.symm.le.trans (le_max_left _ _)
    · exact hi'.symm.le.trans (le_max_right _ _)
  have hoff : squareBoundaryOffset (squareCenterDirection y) = c := by
    rw [squareBoundaryOffset, coe_squareCenterDirection hc, Complex.div_ofReal_re,
      Complex.div_ofReal_im, abs_div, abs_div, abs_norm, max_div_div_right hn.le, hmax,
      Complex.real_smul, ← hcdef]
    have hn' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [squareBoundaryPoint_apply, hoff, hcdef, squareOfOffset_squareCenterOffset]

/-! ### Composition with circle maps -/

variable {Γ : (Fin 2 → I) → Circle}

/-- **Composition with circle maps.** For a continuous map `g` of the circle and a map `Γ`
continuous on the boundary of the square, the degree of `g ∘ Γ` around the boundary of the square
is the degree of `g` times that of `Γ`. -/
theorem squareBoundaryDegree_comp (g : C(Circle, Circle))
    (hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    squareBoundaryDegree (g ∘ Γ) = g.circleDegree * squareBoundaryDegree Γ := by
  -- Both degrees are degrees of circle maps, and degrees of circle maps multiply.
  set ℓ := (squareBoundaryLoop.map' (hΓ.mono range_squareBoundaryLoop_subset)).toCircle
  rw [squareBoundaryDegree_eq_degree (g.continuous.comp_continuousOn hΓ),
    squareBoundaryDegree_eq_degree hΓ, ← (g.comp ℓ).circleDegree_eq_degree _ fun t ↦ ?_,
    ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_toCircle]
  rw [ContinuousMap.comp_apply, Path.toCircle_unitToCircle]
  rfl

/-- **Degrees around the boundary of the square are degrees of circle maps.** If `u` is a circle
map reading `Γ` in the direction from the centre, `u ζ = Γ (squareBoundaryPoint ζ)`, then the
degree of `Γ` around the boundary of the square is the degree of `u`. (On `∂I²`, `Γ` is then
`u ∘ squareCenterDirection`, so it is continuous there.) -/
theorem circleDegree_eq_squareBoundaryDegree {u : C(Circle, Circle)}
    (hu : ∀ ζ, u ζ = Γ (squareBoundaryPoint ζ)) :
    u.circleDegree = squareBoundaryDegree Γ := by
  have h : squareBoundaryDegree Γ = squareBoundaryDegree (u ∘ squareCenterDirection) :=
    squareBoundaryDegree_congr fun y hy ↦ by
      rw [Function.comp_apply, hu, squareBoundaryPoint_squareCenterDirection hy]
  rw [h, squareBoundaryDegree_comp u continuousOn_squareCenterDirection,
    squareBoundaryDegree_squareCenterDirection, mul_one]

end TauCeti
