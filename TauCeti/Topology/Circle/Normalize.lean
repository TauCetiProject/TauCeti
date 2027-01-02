/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Radial normalization of nowhere-zero continuous complex maps into `Circle`

For any topological space `X`, radial projection `TauCeti.normalizeToSphere` sends a nowhere-zero
continuous complex function `f : C(X, ℂ)` to a continuous map
`f.normalizeToCircle hf : C(X, Circle)` whose value at `x` has complex coordinate `f x / ‖f x‖`.
Because `Circle` is a topological group under complex multiplication, radial normalization is
multiplicative and sends `1` to `1`.

Pointwise, the direction of a single complex number is `Complex.circleDirection z`, the direction
map `TauCeti.sphereDirection` of `ℂ` read in `Circle`. It is `z / ‖z‖ = exp (i arg z)` for
`z ≠ 0` and is defined everywhere, so it can be composed with maps that
vanish somewhere and is continuous wherever they do not.

## Main definitions

* `ContinuousMap.normalizeToCircle`: radial projection of `f : C(X, ℂ)` with `∀ x, f x ≠ 0` into
  `C(X, Circle)`.
* `ContinuousMap.normalizeToCirclePath`: for `X` the unit interval, the same normalization as a
  `Path` between the normalized endpoints.
* `Complex.circleDirection`: the direction `z / ‖z‖` of a complex number, as a point of the circle.

## Main results

* `ContinuousMap.coe_normalizeToCircle_apply`: `(f.normalizeToCircle hf x : ℂ) = f x / ‖f x‖`.
* `ContinuousMap.norm_mul_normalizeToCircle_apply`:
  `(‖f x‖ : ℂ) * (f.normalizeToCircle hf x : ℂ) = f x`.
* `ContinuousMap.normalizeToCircle_mul`, `ContinuousMap.normalizeToCircle_one`: radial
  normalization preserves products and `1` in `C(X, Circle)`.
* `ContinuousMap.coe_normalizeToCirclePath_apply`: normalization on the unit interval is a path
  in `Circle` between the normalized endpoints.
* `ContinuousMap.exists_path_eq_div_norm`: normalization on the unit interval with equal
  endpoint directions gives a loop in `Circle`.
* `Circle.ne_zero_of_coe_eq_div_norm`: a point of the circle equal to `w / ‖w‖` forces `w ≠ 0`.
* `Circle.norm_ofReal_mul_coe`: for `0 ≤ R` and `u` on the circle, `‖(R : ℂ) * u‖ = R`.
* `Complex.coe_circleDirection_eq_normalize`: the complex coordinate of the direction of a
  nonzero complex number is its normalization.
* `Complex.coe_circleDirection`, `Complex.circleDirection_zero`,
  `Complex.circleDirection_eq_exp_arg`, `Complex.ofReal_norm_mul_circleDirection`: the direction
  of `z ≠ 0` is `z / ‖z‖`, that of `0` is `1`, it is `exp (i arg z)`, and `z = ‖z‖ ·` its
  direction.
* `Complex.circleDirection_coe`, `Complex.circleDirection_one`,
  `Complex.circleDirection_ofReal_mul_of_pos`: a point of the circle is its own direction, in
  particular `1` is, and positive real multiples keep the direction.
* `Complex.circleDirection_smul`: rotating `z ≠ 0` by a point of the circle rotates its direction.
* `Complex.continuousAt_circleDirection`, `ContinuousOn.circleDirection`: the direction is
  continuous away from `0`.
* `ContinuousMap.normalizeToCircle_apply`: radial normalization is the pointwise direction.
* `ContinuousMap.homotopic_of_circleDirection_homotopy` gives a homotopy between the normalized
  endpoints of a nowhere-zero complex family.
-/

public section

noncomputable section

open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Radial normalization of a nowhere-zero continuous complex function `f : C(X, ℂ)` as a
continuous map into `Circle`, sending `x` to `f x / ‖f x‖`. -/
def normalizeToCircle (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : C(X, Circle) :=
  TauCeti.normalizeToSphere f f.continuous hf

/-- The complex value of `f.normalizeToCircle hf x` is `f x / ‖f x‖`. -/
@[simp]
theorem coe_normalizeToCircle_apply (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x : X) :
    (f.normalizeToCircle hf x : ℂ) = f x / ‖f x‖ := by
  have hcoe : (f.normalizeToCircle hf x : ℂ) = NormedSpace.normalize (f x) :=
    TauCeti.coe_normalizeToSphere_apply f f.continuous hf x
  rw [hcoe, NormedSpace.normalize, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- Multiplying the normalized phase `f.normalizeToCircle hf x` by `‖f x‖` recovers `f x`. -/
theorem norm_mul_normalizeToCircle_apply (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x : X) :
    (‖f x‖ : ℂ) * (f.normalizeToCircle hf x : ℂ) = f x := by
  have hnorm : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf x))
  rw [coe_normalizeToCircle_apply, mul_div_cancel₀ _ hnorm]

/-- Radial normalization into `Circle` respects multiplication in `C(X, ℂ)`. -/
@[simp]
theorem normalizeToCircle_mul (f g : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (hfg : ∀ x, (f * g) x ≠ 0 := fun y => mul_ne_zero (hf y) (hg y)) :
    (f * g).normalizeToCircle hfg = f.normalizeToCircle hf * g.normalizeToCircle hg := by
  ext x
  simp [Complex.ofReal_mul, div_mul_div_comm]

/-- Radial normalization sends `1 : C(X, ℂ)` to `1 : C(X, Circle)`. -/
@[simp]
theorem normalizeToCircle_one
    (hf : ∀ x : X, (1 : C(X, ℂ)) x ≠ 0 := fun _ => one_ne_zero) :
    (1 : C(X, ℂ)).normalizeToCircle hf = 1 := by
  ext x
  simp [coe_normalizeToCircle_apply]

/-- Radial normalization of a nowhere-zero continuous complex map on the unit interval, as a path
in `Circle` between the normalized endpoints. -/
def normalizeToCirclePath (z : C(unitInterval, ℂ)) (hne : ∀ t, z t ≠ 0) :
    Path (z.normalizeToCircle hne 0) (z.normalizeToCircle hne 1) where
  toContinuousMap := z.normalizeToCircle hne
  source' := rfl
  target' := rfl

/-- The complex value of `z.normalizeToCirclePath hne t` is `z t / ‖z t‖`. -/
@[simp]
theorem coe_normalizeToCirclePath_apply (z : C(unitInterval, ℂ)) (hne : ∀ t, z t ≠ 0)
    (t : unitInterval) : (z.normalizeToCirclePath hne t : ℂ) = z t / (‖z t‖ : ℂ) := by
  simp only [normalizeToCirclePath, Path.coe_mk', coe_normalizeToCircle_apply]

/-- A nowhere-zero continuous complex map on the unit interval with equal normalized
endpoints gives a loop in `Circle` with complex coordinate `z t / ‖z t‖`. -/
theorem exists_path_eq_div_norm (z : C(unitInterval, ℂ)) (hne : ∀ t, z t ≠ 0)
    (hp : z 1 / (‖z 1‖ : ℂ) = z 0 / (‖z 0‖ : ℂ)) :
    ∃ v : Circle, ∃ p : Path v v, ∀ t : unitInterval, (p t : ℂ) = z t / (‖z t‖ : ℂ) := by
  have hclosed : z.normalizeToCircle hne 0 = z.normalizeToCircle hne 1 := Circle.ext <| by
    simpa only [coe_normalizeToCircle_apply] using hp.symm
  exact ⟨_, (z.normalizeToCirclePath hne).cast rfl hclosed, fun t ↦ by
    simp only [Path.cast_coe, coe_normalizeToCirclePath_apply]⟩

end ContinuousMap

namespace Circle

/-- A point of the circle that is the direction `w / ‖w‖` of a complex number `w` forces
`w ≠ 0`, since `0 / ‖0‖ = 0` is not on the circle. -/
theorem ne_zero_of_coe_eq_div_norm {z : Circle} {w : ℂ} (h : (z : ℂ) = w / ‖w‖) : w ≠ 0 := by
  rintro rfl
  simp at h

/-- The point `R u` of the circle `‖z‖ = R` in `ℂ`, for `0 ≤ R` and `u` on the unit circle, has
norm `R`. -/
theorem norm_ofReal_mul_coe {R : ℝ} (hR : 0 ≤ R) (u : Circle) : ‖(R : ℂ) * u‖ = R := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]

end Circle

namespace Complex

/-- The **direction** `z / ‖z‖` of a complex number `z ≠ 0`, as a point of the circle
(`Complex.coe_circleDirection`), and `1` at `0` (`Complex.circleDirection_zero`). It is the
direction map `TauCeti.sphereDirection` of `ℂ` with value `1` at the origin, read in `Circle`;
equivalently, it is `exp (i arg z)` (`Complex.circleDirection_eq_exp_arg`). -/
def circleDirection (z : ℂ) : Circle :=
  ⟨TauCeti.sphereDirection ⟨1, by simp⟩ z, (TauCeti.sphereDirection _ z).property⟩

/-- The point `circleDirection z` of the circle is the direction `TauCeti.sphereDirection` of `z`
with value `1` at the origin. -/
private theorem coe_circleDirection_eq (z : ℂ) :
    (circleDirection z : ℂ) = TauCeti.sphereDirection ⟨1, by simp⟩ z :=
  rfl

/-- The direction of `0` is `1`. -/
@[simp]
theorem circleDirection_zero : circleDirection 0 = 1 := by
  ext1
  rw [coe_circleDirection_eq, TauCeti.sphereDirection_zero, Circle.coe_one]

/-- For nonzero `z`, the complex coordinate of its circle direction is its normalization. -/
theorem coe_circleDirection_eq_normalize {z : ℂ} (hz : z ≠ 0) :
    (circleDirection z : ℂ) = NormedSpace.normalize z := by
  rw [coe_circleDirection_eq, TauCeti.coe_sphereDirection_of_ne_zero _ hz]

/-- Away from `0`, the direction of `z` is `z / ‖z‖`. -/
theorem coe_circleDirection {z : ℂ} (hz : z ≠ 0) : (circleDirection z : ℂ) = z / ‖z‖ := by
  exact (coe_circleDirection_eq_normalize hz).trans (NormedSpace.normalize_eq_div_norm z)

/-- The direction of `z` is the point `exp (i arg z)` of the circle. -/
theorem circleDirection_eq_exp_arg (z : ℂ) : circleDirection z = Circle.exp (arg z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · ext1
    rw [coe_circleDirection hz, Circle.coe_exp, exp_arg_mul_I hz]

/-- A complex number is its norm times its direction. -/
@[simp]
theorem ofReal_norm_mul_circleDirection (z : ℂ) : (‖z‖ : ℂ) * circleDirection z = z := by
  rw [← real_smul, coe_circleDirection_eq, TauCeti.norm_smul_sphereDirection]

/-- A point of the circle is its own direction. -/
@[simp]
theorem circleDirection_coe (ζ : Circle) : circleDirection ζ = ζ := by
  ext1
  have h := TauCeti.sphereDirection_coe ⟨1, by simp⟩ ⟨(ζ : ℂ), by simp⟩
  rw [coe_circleDirection_eq]
  exact congrArg Subtype.val h

/-- The direction of `1` is `1`. -/
@[simp]
theorem circleDirection_one : circleDirection 1 = 1 := by
  simpa using circleDirection_coe 1

/-- A positive real multiple of a complex number has the same direction. -/
@[simp]
theorem circleDirection_ofReal_mul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    circleDirection (r * z) = circleDirection z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  · have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    ext1
    rw [coe_circleDirection (mul_ne_zero hr' hz), coe_circleDirection hz, norm_mul, norm_real,
      Real.norm_of_nonneg hr.le, ofReal_mul, mul_div_mul_left _ _ hr']

/-- Rotating a nonzero complex number by a point `g` of the circle rotates its direction by `g`. -/
@[simp]
theorem circleDirection_smul (g : Circle) {z : ℂ} (hz : z ≠ 0) :
    circleDirection (g • z) = g * circleDirection z := by
  have hgz : g • z ≠ 0 := by simpa [Circle.smul_def] using hz
  ext1
  rw [coe_circleDirection hgz, Circle.coe_mul, coe_circleDirection hz, Circle.smul_def, smul_eq_mul,
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- The direction map is continuous away from `0`. -/
theorem continuousAt_circleDirection {z : ℂ} (hz : z ≠ 0) : ContinuousAt circleDirection z :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.2 <|
    (continuous_subtypeVal.continuousAt.comp (TauCeti.continuousAt_sphereDirection _ hz)).congr <|
      .of_forall fun w ↦ (coe_circleDirection_eq w).symm

/-- The direction of a complex function is continuous wherever the function is continuous and
does not vanish. -/
theorem _root_.ContinuousOn.circleDirection {Z : Type*} [TopologicalSpace Z] {g : Z → ℂ}
    {S : Set Z} (hg : ContinuousOn g S) (h₀ : ∀ z ∈ S, g z ≠ 0) :
    ContinuousOn (fun z ↦ (g z).circleDirection) S := fun z hz ↦
  (continuousAt_circleDirection (h₀ z hz)).comp_continuousWithinAt (hg z hz)

end Complex

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Radial normalization into `Circle` is the pointwise direction `Complex.circleDirection`. -/
theorem normalizeToCircle_apply (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x : X) :
    f.normalizeToCircle hf x = (f x).circleDirection :=
  Circle.ext <| by rw [coe_normalizeToCircle_apply, Complex.coe_circleDirection (hf x)]

/-- The endpoint directions of a nowhere-zero continuous complex family are homotopic. -/
theorem homotopic_of_circleDirection_homotopy (F : C(I × X, ℂ)) (hne : ∀ w, F w ≠ 0)
    {f g : C(X, Circle)} (h₀ : ∀ z, f z = (F (0, z)).circleDirection)
    (h₁ : ∀ z, g z = (F (1, z)).circleDirection) : f.Homotopic g :=
  ⟨{ toContinuousMap := F.normalizeToCircle hne
     map_zero_left := fun z ↦ (F.normalizeToCircle_apply hne (0, z)).trans (h₀ z).symm
     map_one_left := fun z ↦ (F.normalizeToCircle_apply hne (1, z)).trans (h₁ z).symm }⟩

end ContinuousMap

end
