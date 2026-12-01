/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Topology.Circle.FreeLoop

/-!
# Lifts of circle maps to the real line

Every circle map `f : S¹ → S¹` lifts through the covering `Circle.exp : ℝ → S¹` to a continuous
`F : ℝ → ℝ` with `exp (F θ) = f (exp θ)` (`Circle.exists_lift_continuousMap`), since `ℝ` is
simply connected.
A full turn of the argument moves any such lift by `2π` times the degree of `f`
(`Circle.lift_add_two_pi`). Lifts compose, so the degree is multiplicative under composition
(`ContinuousMap.circleDegree_comp`), and a homeomorphism of the circle has degree `1` or `-1`
(`Homeomorph.circleDegree_eq_one_or_eq_neg_one`). A lift of an injective circle map of degree `1`
is strictly increasing (`Circle.strictMono_lift`).

## Main results

* `Circle.exists_lift_continuousMap`: circle maps lift through `Circle.exp`.
* `Circle.lift_add_two_pi`, `Circle.lift_add_int_mul_two_pi`: a lift of `f` moves by
  `2π · deg f` under a full turn.
* `ContinuousMap.circleDegree_comp`: `deg (f ∘ g) = deg f · deg g`.
* `Homeomorph.circleDegree_eq_one_or_eq_neg_one`: homeomorphisms of the circle have degree `±1`.
* `Circle.strictMono_lift`: lifts of injective circle maps of degree `1` are strictly increasing.
-/

public section

open Function Real TauCeti

namespace Circle

/-- **Circle maps lift to the real line.** Every continuous `f : S¹ → S¹` has a continuous lift
`F : ℝ → ℝ` through `Circle.exp`, `exp (F θ) = f (exp θ)`. -/
theorem exists_lift_continuousMap (f : C(Circle, Circle)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ θ, exp (F θ) = f (exp θ) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨exp, exp.continuous⟩) 0 (Complex.arg (f (exp 0))) (exp_arg _)
  exact ⟨F, F.continuous, fun θ ↦ congr_fun hF θ⟩

variable {f : C(Circle, Circle)} {F : ℝ → ℝ}

/-- **A full turn moves a lift by the degree.** If `F` lifts the circle map `f` through
`Circle.exp`, then `F (θ + 2π) = F θ + 2π · deg f`. -/
theorem lift_add_two_pi (hF : Continuous F) (hFf : ∀ θ, exp (F θ) = f (exp θ)) (θ : ℝ) :
    F (θ + 2 * π) = F θ + f.circleDegree * (2 * π) := by
  -- `F (· + 2π)` is another lift of `f`, so it differs from `F` by a constant number of turns
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq (G := fun θ ↦ F (θ + 2 * π)) (G' := F)
    (by fun_prop) hF fun θ ↦ by rw [hFf, hFf, exp_add_two_pi]
  -- that number is the degree, read on the angle function `t ↦ F (2πt)` of `f`'s loop
  have hdeg := f.sub_eq_circleDegree_mul (θ := fun t : unitInterval ↦ F (2 * π * t))
    (by fun_prop) fun t ↦ by rw [hFf, unitToCircle_apply]
  have h0 := hm 0
  simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, zero_add] at hdeg h0
  have hmd : (m : ℝ) * (2 * π) = f.circleDegree * (2 * π) := by linarith
  rw [hm θ, hmd]

/-- A lift of `f` moves by `2πn · deg f` under `n` full turns. -/
theorem lift_add_int_mul_two_pi (hF : Continuous F) (hFf : ∀ θ, exp (F θ) = f (exp θ)) (θ : ℝ)
    (n : ℤ) : F (θ + n * (2 * π)) = F θ + n * (f.circleDegree * (2 * π)) := by
  -- `θ ↦ F θ - deg f · θ` is `2π`-periodic
  have hper : Periodic (fun θ ↦ F θ - f.circleDegree * θ) (2 * π) := fun θ ↦ by
    simp only [lift_add_two_pi hF hFf θ]
    ring
  have := hper.int_mul n θ
  linear_combination this

end Circle

namespace ContinuousMap

open Circle

/-- **The degree is multiplicative**: `deg (f ∘ g) = deg f · deg g` for circle maps. -/
theorem circleDegree_comp (f g : C(Circle, Circle)) :
    (f.comp g).circleDegree = f.circleDegree * g.circleDegree := by
  obtain ⟨F, hF, hFf⟩ := exists_lift_continuousMap f
  obtain ⟨G, hG, hGg⟩ := exists_lift_continuousMap g
  -- `F ∘ G` lifts `f ∘ g`; compare the two ways of computing its value after a full turn
  have hFG : ∀ θ, Circle.exp (F (G θ)) = f.comp g (Circle.exp θ) := fun θ ↦ by
    rw [hFf, hGg, comp_apply]
  have h₁ := lift_add_two_pi (hF.comp hG) hFG 0
  have h₂ := lift_add_int_mul_two_pi hF hFf (G 0) g.circleDegree
  simp only [Function.comp_apply, zero_add] at h₁
  have hG0 := lift_add_two_pi hG hGg 0
  rw [zero_add] at hG0
  rw [hG0, h₂] at h₁
  have hπ : (2 * π) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hπ (by push_cast; linear_combination -h₁ :
    ((f.comp g).circleDegree : ℝ) * (2 * π) = (f.circleDegree * g.circleDegree : ℤ) * (2 * π))

end ContinuousMap

/-- **Homeomorphisms of the circle have degree `±1`**, as `deg f · deg f⁻¹ = deg id = 1`. -/
theorem Homeomorph.circleDegree_eq_one_or_eq_neg_one (f : Circle ≃ₜ Circle) :
    (f : C(Circle, Circle)).circleDegree = 1 ∨ (f : C(Circle, Circle)).circleDegree = -1 := by
  have h : (f : C(Circle, Circle)).comp (f.symm : C(Circle, Circle)) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z ↦ f.apply_symm_apply z
  have := ContinuousMap.circleDegree_comp (f : C(Circle, Circle)) f.symm
  rw [h, ContinuousMap.circleDegree_id] at this
  exact Int.eq_one_or_neg_one_of_mul_eq_one this.symm

namespace Circle

variable {f : C(Circle, Circle)} {F : ℝ → ℝ}

/-- **Lifts of injective degree-one circle maps are strictly increasing.** -/
theorem strictMono_lift (hf : Injective f) (hd : f.circleDegree = 1) (hF : Continuous F)
    (hFf : ∀ θ, exp (F θ) = f (exp θ)) : StrictMono F := by
  have hinj : Injective F := fun a b hab ↦ by
    -- equal values of `F` give equal points of the circle, so `a` and `b` differ by full turns
    have hab' : f (exp a) = f (exp b) := by rw [← hFf, ← hFf, hab]
    obtain ⟨m, hm⟩ := exp_eq_exp.1 (hf hab')
    have h := lift_add_int_mul_two_pi hF hFf b m
    rw [← hm, hab, hd, Int.cast_one, one_mul, left_eq_add] at h
    have hπ : (2 * π) ≠ 0 := by positivity
    rw [hm, (mul_eq_zero.1 h).resolve_right hπ, zero_mul, add_zero]
  refine (hF.strictMono_of_inj hinj).resolve_right fun hanti ↦ ?_
  -- a decreasing lift cannot move forward by `2π` under a full turn
  have h := lift_add_two_pi hF hFf 0
  rw [hd, Int.cast_one, one_mul, zero_add] at h
  have := hanti (by positivity : (0 : ℝ) < 2 * π)
  linarith [pi_pos]

end Circle
