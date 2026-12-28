/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Path
public import TauCeti.Topology.Circle.AddCircle
import TauCeti.Algebra.Group.Pow
import TauCeti.Topology.Path.Basic

/-!
# Loops as maps out of the circle

The standard quotient `TauCeti.unitToCircle : C(I, Circle)`, `t ↦ exp (2πit)`, collapses the
endpoints `0` and `1` of the unit interval to `1 ∈ Circle` and maps `(0, 1)` bijectively onto
`Circle \ {1}`. A loop `γ : Path x x` closes up, so it factors through `unitToCircle`. The
factorization is `Path.toCircle γ : C(Circle, X)`: it sends `unitToCircle t = exp (2πit)` to `γ t`,
and the point `1` to `x`.

Maps out of a wedge of circles are assembled from maps out of the circles, so this is how loops
in a space give maps out of a wedge of circles.

In the other direction, the `(p, q)` curve `t ↦ (exp (2πipt), exp (2πiqt))` is the standard loop
on the torus `S¹ × S¹` winding `p` times around the first circle and `q` times around the second.

## Main definitions

* `TauCeti.unitToCircle`: the standard quotient `C(I, Circle)`, `t ↦ Circle.exp (2 * π * t)`.
* `Path.toCircle`: a loop, read as a map from the unit circle.
* `TauCeti.loopOfClosedCurve`: the free loop of a closed curve on `[0, 1]`.
* `ContinuousMap.toBasedLoop`: the loop `t ↦ f(e^{2πit})` at `f 1` of a circle map `f`, a right
  inverse of `Path.toCircle` (`ContinuousMap.toBasedLoop_toCircle`).
* `TauCeti.circleRotationGenLoop`: the loop of rotations `t ↦ (z ↦ z * exp (2πit))` of the circle,
  based at the identity.
* `TauCeti.torusCurve p q`: the `(p, q)` curve on `S¹ × S¹`, a loop at `(1, 1)`.
* `TauCeti.torusGluing`: a torus homeomorphism given by a determinant-one integer matrix.

## Main results

* `TauCeti.unitToCircle_surjective`, `TauCeti.unitToCircle_eq_one_iff`,
  `TauCeti.eq_or_of_unitToCircle_eq`: quotient properties of `unitToCircle`.
* `TauCeti.unitToCircle_mul_unitToCircle`: `unitToCircle` turns addition modulo one into
  multiplication.
* `TauCeti.homeomorphCircle_symm_unitToCircle`: `unitToCircle t` corresponds to the class of `t`
  in `UnitAddCircle`.
* `ContinuousMap.ext_unitToCircle`: maps out of the circle agreeing on the image of
  `unitToCircle` are equal.
* `Path.toCircle_unitToCircle`, `Path.toCircle_exp`: `unitToCircle t = exp (2πit)` goes to `γ t`.
* `Path.toCircle_one`: the point `1` goes to the base point.
* `TauCeti.loopOfClosedCurve_unitToCircle`: `loopOfClosedCurve` evaluates to the curve on
  `unitToCircle t`.
* `TauCeti.eq_loopOfClosedCurve_of_eqOn_unitToCircle`: a free loop agreeing with a closed curve
  on `unitToCircle` is its `loopOfClosedCurve`.
* `TauCeti.torusCurve_eq_zpow`: the `(p, q)` curve is `t ↦ (uᵖ, u^q)` for `u = unitToCircle t`.
-/

public section

noncomputable section

open unitInterval
open Set
open scoped Topology.Homotopy

namespace TauCeti

/-- The standard quotient `I → Circle`, `t ↦ exp(2πit)`, collapsing the endpoints `0` and `1` to
`1 ∈ Circle` and mapping `(0, 1)` bijectively onto `Circle \ {1}`. -/
def unitToCircle : C(I, Circle) where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)

theorem unitToCircle_apply (t : I) : unitToCircle t = Circle.exp (2 * Real.pi * t) :=
  (rfl)

/-- The point `unitToCircle t` of `Circle` is the class of `t` in `UnitAddCircle`, under
`AddCircle.homeomorphCircle`. -/
@[simp]
theorem homeomorphCircle_symm_unitToCircle (t : I) :
    (AddCircle.homeomorphCircle one_ne_zero).symm (unitToCircle t) = ((t : ℝ) : UnitAddCircle) := by
  rw [unitToCircle_apply, AddCircle.homeomorphCircle_one_symm_exp]

@[simp]
theorem unitToCircle_zero : unitToCircle 0 = 1 := by
  simp [unitToCircle_apply]

@[simp]
theorem unitToCircle_one : unitToCircle 1 = 1 := by
  simp [unitToCircle_apply]

/-- `unitToCircle` is surjective: every `z : Circle` is `exp (angleDiff 1 z)` for
`angleDiff 1 z ∈ [0, 2π)`. -/
theorem unitToCircle_surjective : Function.Surjective unitToCircle := fun z ↦ by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⟨Circle.angleDiff 1 z / (2 * Real.pi),
    div_nonneg (Circle.angleDiff_nonneg 1 z) hp.le,
    (div_le_one hp).2 (Circle.angleDiff_lt_two_pi 1 z).le⟩, ?_⟩
  rw [unitToCircle_apply, mul_div_cancel₀ _ hp.ne']
  simpa using Circle.exp_angleDiff_mul (x := 1) (y := z)

/-- `unitToCircle` sends exactly the endpoints `0` and `1` to `1 ∈ Circle`. -/
@[simp]
theorem unitToCircle_eq_one_iff (t : I) : unitToCircle t = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    rw [unitToCircle_apply, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    have htn : (t : ℝ) = n := mul_left_cancel₀ hp (by linarith)
    have h0 : 0 ≤ n := by exact_mod_cast (htn ▸ t.property.1 : (0 : ℝ) ≤ n)
    have h1 : n ≤ 1 := by exact_mod_cast (htn ▸ t.property.2 : (n : ℝ) ≤ 1)
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using htn))
    · exact Or.inr (Subtype.ext (by simpa using htn))
  · rintro (rfl | rfl) <;> simp

/-- Two points of `I` with the same image under `unitToCircle` are equal or opposite endpoints. -/
theorem eq_or_of_unitToCircle_eq {s t : I} (h : unitToCircle s = unitToCircle t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rw [unitToCircle_apply, unitToCircle_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hst : (s : ℝ) = t + m := mul_left_cancel₀ hp (by linarith)
  have hm1 : (-1 : ℝ) ≤ m := by linarith [s.property.1, t.property.2]
  have hm2 : (m : ℝ) ≤ 1 := by linarith [s.property.2, t.property.1]
  have hm1' : -1 ≤ m := by exact_mod_cast hm1
  have hm2' : m ≤ 1 := by exact_mod_cast hm2
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; left
    push_cast at hst
    exact ⟨Subtype.ext (by simpa using (by linarith [s.property.1, t.property.2] : (s : ℝ) = 0)),
      Subtype.ext (by simpa using (by linarith [s.property.1, t.property.2] : (t : ℝ) = 1))⟩
  · left
    push_cast at hst
    exact Subtype.ext (by linarith)
  · right; right
    push_cast at hst
    exact ⟨Subtype.ext (by simpa using (by linarith [s.property.2, t.property.1] : (s : ℝ) = 1)),
      Subtype.ext (by simpa using (by linarith [s.property.2, t.property.1] : (t : ℝ) = 0))⟩

/-- `unitToCircle` turns addition modulo one into multiplication: if `s + t = v + n` for an integer
`n`, then `exp (2πis) * exp (2πit) = exp (2πiv)`. -/
theorem unitToCircle_mul_unitToCircle {s t v : I} (n : ℤ) (h : (s : ℝ) + t = v + n) :
    unitToCircle s * unitToCircle t = unitToCircle v := by
  rw [unitToCircle_apply, unitToCircle_apply, unitToCircle_apply, ← Circle.exp_add, ← mul_add, h,
    mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- The loop of rotations of the circle, `t ↦ (z ↦ z * exp (2πit))`, based at the identity. -/
def circleRotationGenLoop : Ω^ (Fin 1) C(Circle, Circle) (ContinuousMap.id Circle) :=
  ⟨ContinuousMap.curry ⟨fun p : (Fin 1 → I) × Circle ↦ p.2 * unitToCircle (p.1 0), by fun_prop⟩,
    fun t ⟨i, hi⟩ ↦ by
      obtain rfl := Subsingleton.elim i 0
      ext z
      rcases hi with hi | hi <;> simp [hi]⟩

@[simp]
theorem circleRotationGenLoop_apply (t : Fin 1 → I) (z : Circle) :
    circleRotationGenLoop t z = z * unitToCircle (t 0) :=
  (rfl)

end TauCeti

/-- Two maps out of the circle agreeing on every `unitToCircle t = exp (2πit)` are equal. -/
theorem ContinuousMap.ext_unitToCircle {X : Type*} [TopologicalSpace X] {f g : C(Circle, X)}
    (h : ∀ t, f (TauCeti.unitToCircle t) = g (TauCeti.unitToCircle t)) : f = g := by
  ext1 w
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  exact h t

namespace Path

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A loop `γ` at `x`, read as a map from the unit circle: `unitToCircle t = exp (2πit)` goes to
`γ t`. It is `γ` extended to `ℝ` and descended to `AddCircle 1`, which is identified with the
circle by `AddCircle.homeomorphCircle`. -/
def toCircle (γ : Path x x) : C(Circle, X) :=
  ⟨AddCircle.liftIco 1 0 γ.extend ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    (AddCircle.liftIco_zero_continuous (by simp) γ.continuous_extend.continuousOn).comp
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩

/-- The point `unitToCircle t` of the circle goes to `γ t`. -/
@[simp]
theorem toCircle_unitToCircle (γ : Path x x) (t : I) :
    γ.toCircle (TauCeti.unitToCircle t) = γ t := by
  rw [toCircle, ContinuousMap.coe_mk, Function.comp_apply,
    TauCeti.homeomorphCircle_symm_unitToCircle]
  rcases eq_or_lt_of_le t.property.2 with ht | ht
  · have ht' : t = 1 := Subtype.ext ht
    rw [ht, AddCircle.coe_period, ← AddCircle.coe_zero (p := (1 : ℝ)),
      AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩, γ.extend_zero, ht', γ.target]
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩, γ.extend_extends']

/-- The point `exp (2πit)` of the circle goes to `γ t`. -/
theorem toCircle_exp (γ : Path x x) (t : I) :
    γ.toCircle (Circle.exp (2 * Real.pi * t)) = γ t := by
  rw [← TauCeti.unitToCircle_apply, γ.toCircle_unitToCircle]

/-- The point `1` of the circle goes to the base point of the loop. -/
@[simp]
theorem toCircle_one (γ : Path x x) : γ.toCircle 1 = x := by
  simpa using γ.toCircle_unitToCircle 0

/-- The constant loop at `x` is the constant map from the circle. -/
@[simp]
theorem toCircle_refl (x : X) : (Path.refl x).toCircle = ContinuousMap.const Circle x := by
  ext z
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
  simp

end Path

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The loop `t ↦ f(e^{2πit})` at `f 1` of a free loop `f : S¹ → X`. It is a right inverse of
`Path.toCircle` (`ContinuousMap.toBasedLoop_toCircle`). -/
def toBasedLoop (f : C(Circle, X)) : Path (f 1) (f 1) where
  toContinuousMap := f.comp TauCeti.unitToCircle
  source' := by simp
  target' := by simp

@[simp]
theorem toBasedLoop_apply (f : C(Circle, X)) (t : I) :
    f.toBasedLoop t = f (TauCeti.unitToCircle t) :=
  (rfl)

/-- The loop `t ↦ f(θ e^{2πit})` at `f θ` of a free loop `f : S¹ → X`, started at the point `θ` of
the circle. For `θ = 1` it is `ContinuousMap.toBasedLoop` (`ContinuousMap.toBasedLoopAt_one`). -/
def toBasedLoopAt (f : C(Circle, X)) (θ : Circle) : Path (f θ) (f θ) where
  toFun t := f (θ * TauCeti.unitToCircle t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem toBasedLoopAt_apply (f : C(Circle, X)) (θ : Circle) (t : I) :
    f.toBasedLoopAt θ t = f (θ * TauCeti.unitToCircle t) :=
  (rfl)

/-- The loop of a free loop started at `1` is its loop at `f 1`. -/
theorem toBasedLoopAt_one (f : C(Circle, X)) : f.toBasedLoopAt 1 = f.toBasedLoop := by
  ext t
  simp

/-- A free loop is recovered from its loop at `f 1` by `Path.toCircle`. -/
@[simp]
theorem toBasedLoop_toCircle (f : C(Circle, X)) : f.toBasedLoop.toCircle = f := by
  ext z
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
  rw [Path.toCircle_unitToCircle, toBasedLoop_apply]

end ContinuousMap

namespace TauCeti

variable {M : Type*} [TopologicalSpace M]

/-- The free loop `C(Circle, M)` represented by a closed curve `γ` on `[0, 1]`.  The circle point
`unitToCircle t` is sent to `γ t`. -/
def loopOfClosedCurve (γ : ℝ → M) (hcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hclosed : γ 1 = γ 0) : C(Circle, M) :=
  (Path.ofLine hcont rfl hclosed).toCircle

/-- The loop `loopOfClosedCurve γ hcont hclosed` sends `unitToCircle t` to `γ t`. -/
@[simp] theorem loopOfClosedCurve_unitToCircle (γ : ℝ → M)
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 1 = γ 0) (t : unitInterval) :
    loopOfClosedCurve γ hcont hclosed (unitToCircle t) = γ (t : ℝ) := by
  rw [loopOfClosedCurve, Path.toCircle_unitToCircle, Path.ofLine_apply]

/-- A free loop whose values on `unitToCircle` agree with `γ` is the loop of `γ`. -/
theorem eq_loopOfClosedCurve_of_eqOn_unitToCircle {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 1 = γ 0)
    {ℓ : C(Circle, M)} (h : ∀ t : unitInterval, ℓ (unitToCircle t) = γ (t : ℝ)) :
    ℓ = loopOfClosedCurve γ hcont hclosed := by
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [h t, loopOfClosedCurve_unitToCircle]

/-- The `(p, q)` curve `t ↦ (exp (2πipt), exp (2πiqt))` on the torus `S¹ × S¹`, a loop at
`(1, 1)` winding `p` times around the first circle and `q` times around the second. -/
def torusCurve (p q : ℤ) : Path ((1 : Circle), (1 : Circle)) (1, 1) where
  toFun t := (Circle.exp (2 * Real.pi * (p * t)), Circle.exp (2 * Real.pi * (q * t)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    exact Prod.ext (Circle.exp_two_pi_mul_int p) (Circle.exp_two_pi_mul_int q)

@[simp]
theorem torusCurve_apply (p q : ℤ) (t : unitInterval) :
    torusCurve p q t = (Circle.exp (2 * Real.pi * (p * t)), Circle.exp (2 * Real.pi * (q * t))) :=
  (rfl)

/-- The `(p, q)` curve is `t ↦ (uᵖ, u^q)` for `u = exp (2πit)`. -/
theorem torusCurve_eq_zpow (p q : ℤ) (t : unitInterval) :
    torusCurve p q t = (unitToCircle t ^ p, unitToCircle t ^ q) := by
  rw [torusCurve_apply, unitToCircle_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
    mul_left_comm, mul_left_comm (q : ℝ)]

/-! ### The gluing of the boundary tori -/

/-- The homeomorphism `(a, b) ↦ (a ^ p b ^ (-t), a ^ q b ^ s)` of the torus `S¹ × S¹` given by the
matrix `[[p, -t], [q, s]]` of determinant `s p + t q = 1`. -/
def torusGluing (p q s t : ℤ) (h : s * p + t * q = 1) :
    Circle × Circle ≃ₜ Circle × Circle where
  toFun x := (x.1 ^ p * x.2 ^ (-t), x.1 ^ q * x.2 ^ s)
  invFun y := (y.1 ^ s * y.2 ^ t, y.1 ^ (-q) * y.2 ^ p)
  left_inv x := by
    ext1 <;> dsimp only
    · rw [mul_zpow_mul_mul_zpow, show p * s + q * t = 1 by linear_combination h,
        show -t * s + s * t = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [mul_zpow_mul_mul_zpow, show p * -q + q * p = 0 by ring,
        show -t * -q + s * p = 1 by linear_combination h, zpow_one, zpow_zero, one_mul]
  right_inv y := by
    ext1 <;> dsimp only
    · rw [mul_zpow_mul_mul_zpow,
        show s * p + -q * -t = 1 by linear_combination h, show t * p + p * -t = 0 by ring, zpow_one,
        zpow_zero, mul_one]
    · rw [mul_zpow_mul_mul_zpow, show s * q + -q * s = 0 by ring,
        show t * q + p * s = 1 by linear_combination h, zpow_one, zpow_zero, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the determinant-one torus map. -/
@[simp]
theorem torusGluing_apply (p q s t : ℤ) (h : s * p + t * q = 1) (x : Circle × Circle) :
    torusGluing p q s t h x = (x.1 ^ p * x.2 ^ (-t), x.1 ^ q * x.2 ^ s) :=
  (rfl)

/-- The inverse of the determinant-one torus map. -/
@[simp]
theorem torusGluing_symm_apply (p q s t : ℤ) (h : s * p + t * q = 1) (x : Circle × Circle) :
    (torusGluing p q s t h).symm x = (x.1 ^ s * x.2 ^ t, x.1 ^ (-q) * x.2 ^ p) :=
  (rfl)

/-- The gluing carries the meridian `(a, 1)` to the `(p, q)` curve. -/
theorem torusGluing_torusCurve (p q s t : ℤ) (h : s * p + t * q = 1)
    (τ : unitInterval) : torusGluing p q s t h (torusCurve 1 0 τ) = torusCurve p q τ := by
  simp only [torusGluing_apply, torusCurve_apply, Int.cast_one, one_mul, Int.cast_zero, zero_mul,
    mul_zero, Circle.exp_zero, one_zpow, mul_one]
  refine Prod.ext ?_ ?_ <;>
    · simp only
      rw [← Circle.exp_intCast_mul]
      ring_nf

end TauCeti
