/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Periodic lifts and rotations of free loops

The periodic lift of a free loop `γ : C(Circle, M)` is the map `loopLift γ : ℝ → M`,
`t ↦ γ (exp (2π i t))`. It is continuous and `1`-periodic, agrees with `γ ∘ unitToCircle` on
`[0, 1]`, and takes the same value at `0` and `1` (`loopLift_zero_eq_one`).

Rotating the parameter of a loop by `θ` full turns (angle `2πθ`) gives `rotateLoop θ γ`. Rotating
by `0` and composing rotations agree with the additive structure of `ℝ` (`rotateLoop_zero`,
`rotateLoop_rotateLoop`), and rotating a loop shifts its periodic lift by `θ`
(`loopLift_rotateLoop`).

## Main definitions

* `TauCeti.loopLift`: the periodic lift of a free loop to the real line.
* `TauCeti.rotateLoop`: precomposition of a free loop with a rotation of the circle.

## Main results

* `TauCeti.continuous_loopLift` and `TauCeti.loopLift_periodic`: the lift is continuous and
  `1`-periodic.
* `TauCeti.loopLift_apply_unitInterval`, `TauCeti.loopLift_zero`, `TauCeti.loopLift_one` and
  `TauCeti.loopLift_zero_eq_one`: values of the lift on `[0, 1]` and at the endpoints.
* `TauCeti.loopLift_rotateLoop`: the periodic lift of a rotated loop is a translation of the
  original lift.
* `TauCeti.joined_rotateLoop`: rotating the base parameter of a loop gives a freely homotopic
  loop.
* `TauCeti.eqOn_loopLift_loopOfClosedCurve`: the periodic lift of the loop of a closed curve
  agrees with that curve on `[0, 1]`.
* `TauCeti.joined_of_homotopyLoop`: a continuous homotopy between the closed unit-interval paths
  of two loops, all of whose time slices are closed paths, makes the loops freely homotopic.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 12, §2 (closed geodesics in free
  homotopy classes).
-/

public section

open Set
open scoped unitInterval Topology

noncomputable section

namespace TauCeti

section Basics

variable {M : Type*} [TopologicalSpace M]

/-- The periodic lift of a loop to the real line: `t ↦ γ (exp (2π i t))`. -/
def loopLift (γ : C(Circle, M)) : ℝ → M :=
  fun t ↦ γ (Circle.exp (2 * Real.pi * t))

/-- The periodic lift evaluated at a parameter: `loopLift γ t = γ (exp (2π i t))`. -/
theorem loopLift_apply (γ : C(Circle, M)) (t : ℝ) :
    loopLift γ t = γ (Circle.exp (2 * Real.pi * t)) :=
  (rfl)

/-- The periodic lift has period `1`. -/
theorem loopLift_periodic (γ : C(Circle, M)) : Function.Periodic (loopLift γ) 1 := by
  intro t
  rw [loopLift_apply, loopLift_apply]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring_nf, Circle.exp_add,
    Circle.exp_two_pi, mul_one]

/-- On the unit interval the periodic lift agrees with the loop composed with `unitToCircle`. -/
@[simp]
theorem loopLift_apply_unitInterval (γ : C(Circle, M)) (t : unitInterval) :
    loopLift γ t = γ (TauCeti.unitToCircle t) := by
  rw [loopLift_apply, TauCeti.unitToCircle_apply]

/-- The periodic lift is continuous. -/
theorem continuous_loopLift (γ : C(Circle, M)) : Continuous (loopLift γ) := by
  have h : loopLift γ = fun t : ℝ ↦ γ (Circle.exp (2 * Real.pi * t)) := by
    funext t
    exact loopLift_apply γ t
  rw [h]
  exact γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))

/-- The periodic lift at the left endpoint of the unit interval is the base point `γ 1`. -/
@[simp]
theorem loopLift_zero (γ : C(Circle, M)) : loopLift γ 0 = γ 1 := by
  rw [loopLift_apply]
  simp [Circle.exp_zero]

/-- The periodic lift at the right endpoint of the unit interval is the base point `γ 1`. -/
@[simp]
theorem loopLift_one (γ : C(Circle, M)) : loopLift γ 1 = γ 1 := by
  rw [loopLift_apply]
  have h : 2 * Real.pi * 1 = 2 * Real.pi := by ring_nf
  simp [h, Circle.exp_two_pi]

/-- The periodic lift takes the same value at `0` and `1`, so it descends to a closed loop. -/
theorem loopLift_zero_eq_one (γ : C(Circle, M)) : loopLift γ 0 = loopLift γ 1 := by
  rw [loopLift_zero, loopLift_one]

end Basics

section Rotations

variable {M : Type*} [TopologicalSpace M]

/-- Precomposition of a loop with the rotation of the circle by angle `2πθ`, that is,
`z ↦ γ (exp (2π i θ) * z)`. -/
def rotateLoop (θ : ℝ) (γ : C(Circle, M)) : C(Circle, M) :=
  γ.comp ⟨fun z ↦ Circle.exp (2 * Real.pi * θ) * z, continuous_const.mul continuous_id⟩

/-- The rotated loop evaluated at a point of the circle. -/
@[simp]
theorem rotateLoop_apply (θ : ℝ) (γ : C(Circle, M)) (z : Circle) :
    rotateLoop θ γ z = γ (Circle.exp (2 * Real.pi * θ) * z) :=
  (rfl)

/-- Rotating by zero leaves a loop unchanged. -/
@[simp]
theorem rotateLoop_zero (γ : C(Circle, M)) : rotateLoop 0 γ = γ := by
  ext z
  simp [rotateLoop_apply]

/-- Rotations of the circle compose by adding their parameters. -/
theorem rotateLoop_rotateLoop (θ φ : ℝ) (γ : C(Circle, M)) :
    rotateLoop θ (rotateLoop φ γ) = rotateLoop (θ + φ) γ := by
  ext z
  simp only [rotateLoop_apply]
  rw [← mul_assoc, ← Circle.exp_add]
  congr 1
  ring_nf

/-- Rotating a loop shifts its periodic lift: `loopLift (rotateLoop θ γ) t = loopLift γ (t + θ)`. -/
@[simp]
theorem loopLift_rotateLoop (θ : ℝ) (γ : C(Circle, M)) (t : ℝ) :
    loopLift (rotateLoop θ γ) t = loopLift γ (t + θ) := by
  rw [loopLift_apply, loopLift_apply, rotateLoop_apply]
  have h : 2 * Real.pi * (t + θ) = 2 * Real.pi * t + 2 * Real.pi * θ := by ring_nf
  rw [h, Circle.exp_add]
  rw [mul_comm (Circle.exp (2 * Real.pi * θ)) (Circle.exp (2 * Real.pi * t))]

/-- Rotating the base parameter of a loop gives a freely homotopic loop. -/
theorem joined_rotateLoop (θ : ℝ) (γ : C(Circle, M)) : Joined γ (rotateLoop θ γ) := by
  let Hfun : unitInterval × Circle → M := fun p ↦
    γ (Circle.exp (2 * Real.pi * (p.1 : ℝ) * θ) * p.2)
  have hHcont : Continuous Hfun := by
    have harg : Continuous fun p : unitInterval × Circle ↦ 2 * Real.pi * (p.1 : ℝ) * θ := by
      fun_prop
    have hexp : Continuous fun p : unitInterval × Circle ↦
        Circle.exp (2 * Real.pi * (p.1 : ℝ) * θ) := Circle.exp.continuous.comp harg
    exact γ.continuous.comp (hexp.mul continuous_snd)
  let H : ContinuousMap.Homotopy γ (rotateLoop θ γ) :=
    { toFun := Hfun
      continuous_toFun := hHcont
      map_zero_left := by
        intro z
        simp [Hfun]
      map_one_left := by
        intro z
        simp [Hfun, rotateLoop_apply] }
  exact ContinuousMap.homotopic_iff_joined.mp ⟨H⟩

/-- The loop obtained from the periodic lift using `loopOfClosedCurve` is the original loop. -/
@[simp]
theorem loopOfClosedCurve_loopLift_eq (γ : C(Circle, M)) :
    loopOfClosedCurve (loopLift γ) (continuous_loopLift γ).continuousOn
      (loopLift_zero_eq_one γ).symm = γ :=
  (eq_loopOfClosedCurve_of_eqOn_unitToCircle _ _
    fun t ↦ (loopLift_apply_unitInterval γ t).symm).symm

end Rotations

section Homotopy

variable {M : Type*} [TopologicalSpace M]

/-- The periodic lift of the loop of a closed curve agrees with that curve on `[0, 1]`. -/
theorem eqOn_loopLift_loopOfClosedCurve {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1) :
    EqOn (loopLift (loopOfClosedCurve γ hcont hclosed.symm)) γ (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [show loopLift (loopOfClosedCurve γ hcont hclosed.symm) t =
      loopOfClosedCurve γ hcont hclosed.symm (TauCeti.unitToCircle ⟨t, ht⟩) from
    loopLift_apply_unitInterval _ ⟨t, ht⟩, loopOfClosedCurve_unitToCircle]

/-- A continuous homotopy between the closed unit-interval paths of `γ` and `δ`, each of whose time
slices is a closed path (the basepoint may move), makes `γ` and `δ` freely homotopic. -/
theorem joined_of_homotopyLoop {γ δ : C(Circle, M)} {Hloop : unitInterval × unitInterval → M}
    (hcont : Continuous Hloop)
    (hH0 : ∀ t : unitInterval, Hloop (0, t) = loopLift γ t)
    (hH1 : ∀ t : unitInterval, Hloop (1, t) = loopLift δ t)
    (hHcl : ∀ s : unitInterval, Hloop (s, 0) = Hloop (s, 1)) :
    Joined γ δ := by
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := M)
  let γI : C(unitInterval, M) :=
    ⟨fun t ↦ loopLift γ t, (continuous_loopLift γ).comp continuous_subtypeVal⟩
  let δI : C(unitInterval, M) :=
    ⟨fun t ↦ loopLift δ t, (continuous_loopLift δ).comp continuous_subtypeVal⟩
  have hγI_closed : γI 0 = γI 1 := loopLift_zero_eq_one γ
  have hδI_closed : δI 0 = δI 1 := loopLift_zero_eq_one δ
  have hH : ContinuousMap.HomotopyWith γI δI (fun p : C(unitInterval, M) ↦ p 0 = p 1) :=
    { toFun := Hloop
      continuous_toFun := hcont
      map_zero_left := fun t ↦ hH0 t
      map_one_left := fun t ↦ hH1 t
      prop' := fun s ↦ by simpa only [ContinuousMap.coe_mk] using hHcl s }
  have hpath : Joined (⟨γI, hγI_closed⟩ : TauCeti.ClosedUnitPath M) ⟨δI, hδI_closed⟩ :=
    (ContinuousMap.homotopicWith_iff_joined hγI_closed hδI_closed).mp ⟨hH⟩
  have hγeq : e γ = ⟨γI, hγI_closed⟩ := by
    apply Subtype.ext
    ext t
    simp only [e, TauCeti.circleMapHomeomorphClosedUnitPath_apply, γI]
    exact (loopLift_apply_unitInterval γ t).symm
  have hδeq : e δ = ⟨δI, hδI_closed⟩ := by
    apply Subtype.ext
    ext t
    simp only [e, TauCeti.circleMapHomeomorphClosedUnitPath_apply, δI]
    exact (loopLift_apply_unitInterval δ t).symm
  rw [← e.joined_iff]
  rwa [hγeq, hδeq]

end Homotopy

end TauCeti
