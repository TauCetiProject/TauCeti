/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path

import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The degree of a loop and the angle swept by a path in the circle

A loop `γ` in the unit circle `Circle`, based at `x`, lifts along the universal covering
`Circle.exp : ℝ → Circle`, `t ↦ e^{it}`, to a continuous angle function `θ : [0, 1] → ℝ` with
`exp (θ t) = γ t` (Mathlib's path lifting, `IsCoveringMap.liftPath`). Since the loop is closed,
`θ 1 - θ 0` is an integer multiple of `2π`, and since two continuous lifts of the same map differ
by a constant, this integer does not depend on the lift. It is the **degree** (or winding number)
`Circle.degree γ` of the loop: the number of times it runs counterclockwise around the circle.

The degree is characterized by any one continuous lift (`Circle.sub_eq_degree_mul` and
`Circle.degree_eq_of_sub_eq`), which is how it is computed in practice. It is invariant under
homotopies through loops, whose basepoint may move (`Circle.degree_eq_of_homotopy`), in particular
under homotopies of based loops (`Circle.degree_eq_of_homotopic`). It is additive under the
concatenation (`Circle.degree_trans`) and the pointwise product (`Circle.degree_mul`) of loops,
because angle functions concatenate and add, and reversing a loop negates it
(`Circle.degree_symm`). Raising a loop pointwise to the `n`-th power multiplies its degree by `n`
(`Circle.degree_map_pow`, and `Circle.degree_map_zpow` for integer powers), and inverting it
pointwise negates its degree (`Circle.degree_inv`). The degree of a monomial
`t ↦ x(t) ^ a * y(t) ^ b` in the coordinates of a loop of the torus is `a deg x + b deg y`
(`Circle.degree_eq_of_forall_eq_zpow_mul_zpow`).
A loop that avoids a point has degree zero, so two loops that are never antipodal have the same
degree (`Circle.degree_eq_of_forall_ne_neg`). In particular, the loop of directions `z t / ‖z t‖`
of a family of complex numbers keeps its degree under perturbations of `z` smaller than `‖z‖`
(`Circle.degree_eq_of_norm_sub_lt`), the dog-on-a-leash principle.

The degree is the integer that Tau Ceti's identification
`Circle.fundamentalGroupMulEquiv : π₁(Circle, x) ≃* Multiplicative ℤ` assigns to the class of the
loop (`Circle.fundamentalGroupMulEquiv_fromPath`); the lift description is what makes it computable
and gives its invariance under free homotopies, changes of basepoint
(`Circle.degree_symm_trans_trans`) and pointwise products. It is the invariant through
which the Maslov index of a loop of totally real subspaces is defined.

More generally, a path `γ` from `x` to `y`, not necessarily closed, has a well-defined **swept
angle** `Circle.angleChange γ = θ 1 - θ 0`, for any continuous lift `θ`. Its exponential is
`y / x`, it is `2π` times the degree on loops, and it is additive under concatenation and pointwise
products, odd under reversal and pointwise inversion, and invariant under homotopies fixing the
endpoints. It is the
continuous part of the Maslov index of a path of Lagrangian frames.
The same angle for an unbundled map `w : I → Circle` is `Circle.sweptAngle w`, set to `0` when
`w` is not continuous, so that it can be defined before continuity is proved.

## Main declarations

* `Circle.degree`: the degree of a loop in the circle.
* `Circle.sub_eq_degree_mul`: every continuous lift `θ` of a loop satisfies
  `θ 1 - θ 0 = degree γ * (2 * π)`.
* `Circle.degree_eq_of_homotopy`: the degree is invariant under free homotopies of loops.
* `Circle.degree_eq_of_homotopy_div_norm`: the loops of directions of the two ends of a
  homotopy of closed curves in `ℂ` avoiding `0` have the same degree.
* `Circle.eq_zero_of_homotopy_div_norm_exp`: a curve whose direction turns uniformly through a
  multiple `a` of a full turn is homotopic away from `0` to a curve of constant direction only if
  `a = 0`.
* `Circle.degree_symm_trans_trans`: the degree is invariant under change of basepoint.
* `Circle.degree_trans`, `Circle.degree_symm`: the degree of a concatenation of loops is the sum
  of the degrees, and reversing a loop negates its degree.
* `Circle.degree_mul`: the degree of a pointwise product of loops is the sum of the degrees.
* `Circle.degree_map_pow`: the pointwise `n`-th power of a loop has `n` times its degree.
* `Circle.expLoop`, `Circle.degree_expLoop`: the loop `t ↦ exp(2πit)`, going once
  counterclockwise around the circle, has degree `1`.
* `Circle.degree_eq_of_forall_eq_pow`: for `a`, `b` of the same sign the loop `t ↦ (z / ‖z‖)ⁿ`,
  `z = a cos 2πt + i b sin 2πt`, has degree `n`.
* `Circle.degree_inv`: the pointwise inverse of a loop has the opposite degree.
* `Circle.degree_map_zpow`: the pointwise `n`-th power of a loop, for an integer `n`, has `n`
  times its degree.
* `Circle.degree_eq_of_forall_eq_zpow_mul_zpow`: the loop `t ↦ x(t) ^ a * y(t) ^ b` built from a
  loop `(x, y)` of the torus has degree `a deg x + b deg y`.
* `Circle.degree_congr`: loops agreeing pointwise have the same degree.
* `Circle.degree_eq_zero_of_forall_ne`: a loop avoiding a point of the circle has degree `0`.
* `Circle.degree_eq_of_forall_ne_neg`: two loops that are never antipodal have the same degree.
* `Circle.degree_eq_of_norm_sub_lt`: the loops of directions of two families `z` and `w` of complex
  numbers with `‖z t - w t‖ < ‖w t‖` have the same degree.
* `Circle.exists_lift`: every path in the circle has a continuous lift through `Circle.exp`.
* `Circle.angleChange`: the angle swept by a path in the circle.
* `Circle.angleChange_eq_sub`: it is `θ 1 - θ 0` for every continuous lift `θ`.
* `Circle.angleChange_eq_of_homotopy`, `Circle.angleChange_eq_of_homotopic`: it is invariant
  under homotopies along which the quotient of the endpoints is constant, in particular under
  those fixing the endpoints.
* `Circle.angleChange_trans`, `Circle.angleChange_mul`: it is additive under concatenation and
  pointwise products; the corresponding laws of the degree are derived from these.
* `Circle.angleChange_eq_add_of_halves`: it is the sum of the angles swept by the two halves of
  the path.
* `Circle.sweptAngle`: the angle swept by a map `I → Circle`, `0` unless it is continuous, with
  `Circle.sweptAngle_eq_sub`, `Circle.sweptAngle_const`, `Circle.sweptAngle_mul` and
  `Circle.sweptAngle_comp_symm`.
* `Circle.exists_forall_eq_add_of_exp_eq`: on a preconnected space, two continuous lifts of the
  same map through `Circle.exp` differ by a constant.
* `Circle.exists_int_forall_eq_add_of_exp_eq`: on a preconnected space, two continuous lifts of
  the same map through `Circle.exp` differ by a constant integer multiple of `2π`.
* `IsPreconnected.exists_forall_sub_eq_of_coe_eq`: two real functions continuous on a preconnected
  set and equal there in `Real.Angle` differ by a constant on it.
-/

public section

open Real
open scoped unitInterval

namespace Circle

/-- On a closed interval of length at most one turn, the exponential distinguishes
each interior point from every other point of the interval. -/
theorem exp_eq_exp_iff_of_mem_Icc_of_mem_Ioo {a b x y : ℝ} (hab : b - a ≤ 2 * π)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Ioo a b) : exp x = exp y ↔ x = y := by
  refine ⟨fun h ↦ ?_, congrArg exp⟩
  rcases hx.2.lt_or_eq with hxb | rfl
  · exact exp_injOn_Ico hab ⟨hx.1, hxb⟩ ⟨hy.1.le, hy.2⟩ h
  · exact exp_injOn_Ioc hab ⟨hy.1.trans hy.2, le_rfl⟩ ⟨hy.1, hy.2.le⟩ h

/-- **Lifts through `exp` are unique up to a constant.** On a preconnected space, two continuous
real functions with the same exponential differ by a constant. -/
theorem exists_forall_eq_add_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {G G' : A → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (h : ∀ a, exp (G a) = exp (G' a)) : ∃ c : ℝ, ∀ a, G a = G' a + c := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  refine ⟨G a₀ - G' a₀, fun a ↦ ?_⟩
  have := isCoveringMap_exp.const_of_comp (g := fun a ↦ G a - G' a) (hG.sub hG')
    (fun a a' ↦ by simp [exp_sub, h]) a a₀
  linarith

/-- **Lifts through `exp` are unique up to a full turn.** On a preconnected space, two continuous
real functions with the same exponential differ by a constant integer multiple of `2π`. -/
theorem exists_int_forall_eq_add_of_exp_eq {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {G G' : A → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (h : ∀ a, exp (G a) = exp (G' a)) : ∃ m : ℤ, ∀ a, G a = G' a + m * (2 * π) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨c, hc⟩ := exists_forall_eq_add_of_exp_eq hG hG' h
  have hexp : exp c = 1 := by
    have := h a₀
    rwa [hc a₀, exp_add, mul_eq_left] at this
  obtain ⟨m, hm⟩ := exp_eq_one.1 hexp
  exact ⟨m, fun a ↦ by rw [hc a, hm]⟩

/-- **Continuous lifts of an angle differ by a constant.** Two real functions that are continuous
on a preconnected set and agree there modulo `2π` differ by a constant on it: this is
`Circle.exists_forall_eq_add_of_exp_eq` on the subtype, through `Real.Angle.toCircle`. -/
theorem _root_.IsPreconnected.exists_forall_sub_eq_of_coe_eq {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsPreconnected s) {f g : α → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (h : ∀ x ∈ s, (f x : Real.Angle) = g x) :
    ∃ C, ∀ x ∈ s, f x - g x = C := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq (G := fun x : s ↦ f x)
    (G' := fun x : s ↦ g x) hf.domRestrict hg.domRestrict
    fun x ↦ by
      simpa only [Real.Angle.toCircle_coe] using congrArg Real.Angle.toCircle (h x x.property)
  exact ⟨c, fun x hx ↦ by linarith [hc ⟨x, hx⟩]⟩

/-- Every path in the circle has a continuous lift through `Circle.exp`. -/
theorem exists_lift {x y : Circle} (γ : Path x y) :
    ∃ θ : C(I, ℝ), ∀ t, exp (θ t) = γ t := by
  obtain ⟨θ, hθ, -⟩ := isCoveringMap_exp.exists_path_lifts γ.toContinuousMap (Complex.arg x)
    (by simp [exp_arg])
  exact ⟨θ, fun t => congr_fun hθ t⟩

/-- The closing condition of a loop: along any continuous lift of a loop in the circle, the
angle changes by an integer multiple of `2π`, and this integer is the same for every lift. -/
private theorem exists_forall_sub_eq {x : Circle} (γ : Path x x) :
    ∃ n : ℤ, ∀ θ : I → ℝ, Continuous θ → (∀ t, exp (θ t) = γ t) →
      θ 1 - θ 0 = n * (2 * π) := by
  obtain ⟨Θ, hΘ⟩ := exists_lift γ
  obtain ⟨n, hn⟩ := exp_eq_exp.1 ((hΘ 1).trans (γ.target.trans (hΘ 0 ▸ γ.source).symm))
  refine ⟨n, fun θ hθ hθγ => ?_⟩
  -- Two continuous lifts of the same path differ by a constant.
  obtain ⟨c, hc⟩ := exists_forall_eq_add_of_exp_eq hθ Θ.continuous fun t => by rw [hθγ, hΘ]
  rw [hc 1, hc 0]
  linarith

/-- The **degree** of a loop `γ` in the circle: the integer `n` such that every continuous angle
function `θ` of the loop, `exp (θ t) = γ t`, satisfies `θ 1 - θ 0 = n * (2 * π)`. It counts how
many times the loop runs counterclockwise around the circle. -/
noncomputable def degree {x : Circle} (γ : Path x x) : ℤ :=
  (exists_forall_sub_eq γ).choose

/-- Every continuous lift `θ` of a loop `γ` along `Circle.exp` changes by `degree γ` full turns:
`θ 1 - θ 0 = degree γ * (2 * π)`. -/
theorem sub_eq_degree_mul {x : Circle} (γ : Path x x) {θ : I → ℝ} (hθ : Continuous θ)
    (hθγ : ∀ t, exp (θ t) = γ t) : θ 1 - θ 0 = degree γ * (2 * π) :=
  (exists_forall_sub_eq γ).choose_spec θ hθ hθγ

/-- The degree of a loop can be read off from any one continuous lift. -/
theorem degree_eq_of_sub_eq {x : Circle} (γ : Path x x) {θ : I → ℝ} (hθ : Continuous θ)
    (hθγ : ∀ t, exp (θ t) = γ t) {n : ℤ} (hn : θ 1 - θ 0 = n * (2 * π)) : degree γ = n := by
  have h := (sub_eq_degree_mul γ hθ hθγ).symm.trans hn
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h

/-- The constant loop has degree zero. -/
@[simp]
theorem degree_refl (x : Circle) : degree (Path.refl x) = 0 :=
  degree_eq_of_sub_eq _ continuous_const (fun _ => exp_arg x) (by simp)

/-! ### The angle swept by a path -/

/-- The **angle swept** by a path `γ` in the circle: the difference `θ 1 - θ 0` along a continuous
lift `θ` of `γ` through `Circle.exp`. It does not depend on the lift
(`Circle.angleChange_eq_sub`); for a loop it is `2π` times the degree
(`Circle.angleChange_eq_degree_mul`). -/
noncomputable def angleChange {x y : Circle} (γ : Path x y) : ℝ :=
  isCoveringMap_exp.liftPath γ.toContinuousMap (Complex.arg x) (by simp [exp_arg]) 1 -
    isCoveringMap_exp.liftPath γ.toContinuousMap (Complex.arg x) (by simp [exp_arg]) 0

/-- The angle swept by a path is `θ 1 - θ 0` for every continuous lift `θ` of the path. -/
theorem angleChange_eq_sub {x y : Circle} (γ : Path x y) {θ : I → ℝ} (hθ : Continuous θ)
    (hθγ : ∀ t, exp (θ t) = γ t) : angleChange γ = θ 1 - θ 0 := by
  have hΘ (t : I) : exp (isCoveringMap_exp.liftPath γ.toContinuousMap (Complex.arg x)
      (by simp [exp_arg]) t) = γ t :=
    congr_fun (isCoveringMap_exp.liftPath_lifts γ.toContinuousMap _ (by simp [exp_arg])) t
  obtain ⟨c, hc⟩ := exists_forall_eq_add_of_exp_eq
    (isCoveringMap_exp.liftPath γ.toContinuousMap _ _).continuous hθ fun t => by rw [hΘ, hθγ]
  rw [angleChange, hc 1, hc 0]
  ring

/-- Paths that agree pointwise sweep the same angle, however their endpoints are written. -/
theorem angleChange_congr {x y x' y' : Circle} (γ : Path x y) (γ' : Path x' y')
    (h : ∀ t, γ t = γ' t) : angleChange γ = angleChange γ' := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub γ θ.continuous hθ,
    angleChange_eq_sub γ' θ.continuous fun t => (hθ t).trans (h t)]

/-- Continuously reparametrizing a path with its endpoints fixed preserves its swept angle. -/
theorem angleChange_eq_of_reparam {x y x' y' : Circle} (γ : Path x y) (η : Path x' y')
    (φ : C(I, I)) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) (h : ∀ t, η t = γ (φ t)) :
    angleChange η = angleChange γ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub η (θ := θ ∘ φ) (θ.continuous.comp φ.continuous)
    (fun t ↦ (hθ _).trans (h t).symm), angleChange_eq_sub γ θ.continuous hθ]
  simp only [Function.comp_apply, h₀, h₁]

/-- The exponential of the angle swept by a path from `x` to `y` is `y / x`. -/
theorem exp_angleChange {x y : Circle} (γ : Path x y) : exp (angleChange γ) = y / x := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub γ θ.continuous hθ, exp_sub, hθ, hθ, γ.source, γ.target]

/-- The angle swept by a loop is `2π` times its degree. -/
theorem angleChange_eq_degree_mul {x : Circle} (γ : Path x x) :
    angleChange γ = degree γ * (2 * π) := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub γ θ.continuous hθ, sub_eq_degree_mul γ θ.continuous hθ]

/-- The constant path sweeps no angle. -/
@[simp]
theorem angleChange_refl (x : Circle) : angleChange (Path.refl x) = 0 := by
  rw [angleChange_eq_degree_mul, degree_refl, Int.cast_zero, zero_mul]

/-- **Homotopy invariance of the swept angle.** If `F` is a homotopy from the path `γ₀` to the path
`γ₁` along which the quotient `F (s, 1) / F (s, 0)` of the endpoints stays equal to `y / x` (the
endpoints themselves may move), then the two paths sweep the same angle. -/
theorem angleChange_eq_of_homotopy {x y x' y' : Circle} (γ₀ : Path x y) (γ₁ : Path x' y')
    (F : C(I × I, Circle)) (h₀ : ∀ t, F (0, t) = γ₀ t) (h₁ : ∀ t, F (1, t) = γ₁ t)
    (hF : ∀ s, F (s, 1) / F (s, 0) = y / x) : angleChange γ₀ = angleChange γ₁ := by
  -- Lift `F`, read with the path parameter first, starting from a lift of the path of sources.
  let G : C(I × I, Circle) := F.comp ⟨Prod.swap, continuous_swap⟩
  let β : C(I, Circle) := G.comp ⟨fun s => (0, s), by fun_prop⟩
  have hβ : β 0 = exp (Complex.arg (β 0)) := (exp_arg _).symm
  let f := isCoveringMap_exp.liftPath β _ hβ
  have hG0 (s : I) : G (0, s) = exp (f s) :=
    (congr_fun (isCoveringMap_exp.liftPath_lifts β _ hβ) s).symm
  let Θ := isCoveringMap_exp.liftHomotopy G f hG0
  have hΘ (t s : I) : exp (Θ (t, s)) = F (s, t) :=
    congr_fun (isCoveringMap_exp.liftHomotopy_lifts G f hG0) (t, s)
  -- The swept angle `Θ (1, s) - Θ (0, s)` is a continuous function of `s` with values in a
  -- single fibre of `exp`, hence constant.
  have hconst := isCoveringMap_exp.const_of_comp
    (g := fun s : I => Θ (1, s) - Θ (0, s)) (by fun_prop)
    (fun a b => by simp [exp_sub, hΘ, hF]) 0 1
  rwa [← angleChange_eq_sub γ₀ (θ := fun t => Θ (t, 0)) (by fun_prop)
      (fun t => (hΘ t 0).trans (h₀ t)),
    ← angleChange_eq_sub γ₁ (θ := fun t => Θ (t, 1)) (by fun_prop)
      (fun t => (hΘ t 1).trans (h₁ t))] at hconst

/-- Paths that are homotopic relative to their endpoints sweep the same angle. -/
theorem angleChange_eq_of_homotopic {x y : Circle} {γ₀ γ₁ : Path x y} (h : γ₀.Homotopic γ₁) :
    angleChange γ₀ = angleChange γ₁ := by
  obtain ⟨F⟩ := h
  exact angleChange_eq_of_homotopy γ₀ γ₁ F.toContinuousMap (by simp) (by simp) (by simp)

/-- The angle swept by the concatenation of two paths is the sum of the angles they sweep. -/
@[simp]
theorem angleChange_trans {x y z : Circle} (γ₁ : Path x y) (γ₂ : Path y z) :
    angleChange (γ₁.trans γ₂) = angleChange γ₁ + angleChange γ₂ := by
  obtain ⟨θ₁, hθ₁⟩ := exists_lift γ₁
  obtain ⟨θ₂, hθ₂', hθ₂0⟩ := isCoveringMap_exp.exists_path_lifts γ₂.toContinuousMap (θ₁ 1)
    (by simp [hθ₁])
  have hθ₂ (t : I) : exp (θ₂ t) = γ₂ t := congr_fun hθ₂' t
  -- The lift of `γ₂` starts where the lift of `γ₁` ends, so the two lifts concatenate.
  let Θ₁ : Path (θ₁ 0) (θ₁ 1) := ⟨θ₁, rfl, rfl⟩
  let Θ₂ : Path (θ₁ 1) (θ₂ 1) := ⟨θ₂, hθ₂0, rfl⟩
  rw [angleChange_eq_sub _ (θ := Θ₁.trans Θ₂) (Θ₁.trans Θ₂).continuous (fun t => ?_),
    angleChange_eq_sub γ₁ θ₁.continuous hθ₁, angleChange_eq_sub γ₂ θ₂.continuous hθ₂, hθ₂0]
  · simp
  · simp only [Path.trans_apply]
    split_ifs <;> simp [Θ₁, Θ₂, hθ₁, hθ₂]

/-- Reversing a path negates the angle it sweeps. -/
@[simp]
theorem angleChange_symm {x y : Circle} (γ : Path x y) : angleChange γ.symm = -angleChange γ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub _ (θ := fun t => θ (σ t)) (by fun_prop) (fun t => by simp [hθ]),
    angleChange_eq_sub γ θ.continuous hθ]
  simp

/-- The angle swept by the pointwise product of two paths is the sum of the angles they sweep. -/
@[simp]
theorem angleChange_mul {x₁ y₁ x₂ y₂ : Circle} (γ₁ : Path x₁ y₁) (γ₂ : Path x₂ y₂) :
    angleChange (γ₁.mul γ₂) = angleChange γ₁ + angleChange γ₂ := by
  obtain ⟨θ₁, hθ₁⟩ := exists_lift γ₁
  obtain ⟨θ₂, hθ₂⟩ := exists_lift γ₂
  rw [angleChange_eq_sub _ (θ := fun t => θ₁ t + θ₂ t) (by fun_prop)
      (fun t => by simp [exp_add, hθ₁, hθ₂]),
    angleChange_eq_sub γ₁ θ₁.continuous hθ₁, angleChange_eq_sub γ₂ θ₂.continuous hθ₂]
  ring

/-- Reversing the traversal of a path of directions and taking the opposite directions negates
its swept angle. -/
theorem angleChange_eq_neg_of_forall_eq_neg_symm {x y x' y' : Circle} (γ : Path x y)
    (η : Path x' y')
    (h : ∀ t, η t = -γ (unitInterval.symm t)) :
    angleChange η = -angleChange γ := by
  rw [angleChange_congr η ((Path.refl (-1)).mul γ.symm) (fun t ↦ by simp [h t]),
    angleChange_mul, angleChange_refl, angleChange_symm, zero_add]

/-- Inverting a path pointwise negates the angle it sweeps. -/
@[simp]
theorem angleChange_inv {x y : Circle} (γ : Path x y) : angleChange γ.inv = -angleChange γ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  rw [angleChange_eq_sub _ (θ := fun t => -θ t) (by fun_prop) (fun t => by simp [exp_neg, hθ]),
    angleChange_eq_sub γ θ.continuous hθ]
  ring

/-- **Subdivision of the swept angle.** If `γ₁` runs through the first half of a path `γ` and `γ₂`
through its second half, `γ₁ s = γ (s / 2)` and `γ₂ s = γ ((s + 1) / 2)`, then `γ` sweeps the sum
of the angles that `γ₁` and `γ₂` sweep. The endpoints of `γ₁` and `γ₂` need not be written as
those of `γ`. -/
theorem angleChange_eq_add_of_halves {x y x₁ y₁ x₂ y₂ : Circle} (γ : Path x y)
    (γ₁ : Path x₁ y₁) (γ₂ : Path x₂ y₂) (h₁ : ∀ s t : I, (t : ℝ) = s / 2 → γ₁ s = γ t)
    (h₂ : ∀ s t : I, (t : ℝ) = (s + 1) / 2 → γ₂ s = γ t) :
    angleChange γ = angleChange γ₁ + angleChange γ₂ := by
  obtain ⟨θ, hθ⟩ := exists_lift γ
  -- Reparametrize the lift `θ` of `γ` over each half.
  let k₁ : I → I := fun s => Set.projIcc 0 1 zero_le_one ((s : ℝ) / 2)
  let k₂ : I → I := fun s => Set.projIcc 0 1 zero_le_one (((s : ℝ) + 1) / 2)
  have hk₁ (s : I) : (k₁ s : ℝ) = s / 2 := by
    simp only [k₁, Set.coe_projIcc]
    rw [min_eq_right (by linarith [unitInterval.le_one s]),
      max_eq_right (by linarith [unitInterval.nonneg s])]
  have hk₂ (s : I) : (k₂ s : ℝ) = (s + 1) / 2 := by
    simp only [k₂, Set.coe_projIcc]
    rw [min_eq_right (by linarith [unitInterval.le_one s]),
      max_eq_right (by linarith [unitInterval.nonneg s])]
  have hhalf : k₁ 1 = k₂ 0 := Subtype.ext (by rw [hk₁, hk₂]; simp)
  have h0 : k₁ 0 = 0 := Subtype.ext (by rw [hk₁]; simp)
  have h1 : k₂ 1 = 1 := Subtype.ext (by rw [hk₂]; norm_num)
  rw [angleChange_eq_sub γ θ.continuous hθ,
    angleChange_eq_sub γ₁ (θ := fun s => θ (k₁ s)) (by fun_prop)
      (fun s => by rw [hθ, h₁ s _ (hk₁ s)]),
    angleChange_eq_sub γ₂ (θ := fun s => θ (k₂ s)) (by fun_prop)
      (fun s => by rw [hθ, h₂ s _ (hk₂ s)]), hhalf, h0, h1]
  ring

/-! ### The angle swept by a map from the interval -/

open Classical in
/-- The **angle swept by a map** `w : I → Circle`: the angle `Circle.angleChange` swept by `w`, as
a path from `w 0` to `w 1`, when `w` is continuous, and `0` otherwise. So it is `θ 1 - θ 0` for
every continuous lift `θ` of a continuous `w` (`Circle.sweptAngle_eq_sub`). It names the angle of a
family of points of the circle whose continuity is only proved later. -/
noncomputable def sweptAngle (w : I → Circle) : ℝ :=
  if h : Continuous w then angleChange ⟨⟨w, h⟩, rfl, rfl⟩ else 0

/-- A continuous map sweeps the angle `Circle.angleChange` of its path. -/
theorem sweptAngle_of_continuous {w : I → Circle} (hw : Continuous w) :
    sweptAngle w = angleChange ⟨⟨w, hw⟩, rfl, rfl⟩ :=
  dite_eq_left hw

/-- A discontinuous map sweeps the angle `0` by convention. -/
theorem sweptAngle_of_not_continuous {w : I → Circle} (hw : ¬Continuous w) : sweptAngle w = 0 :=
  dite_eq_right hw

/-- A constant map sweeps no angle. -/
@[simp]
theorem sweptAngle_const (z : Circle) : sweptAngle (fun _ : I ↦ z) = 0 := by
  rw [sweptAngle_of_continuous continuous_const]
  exact angleChange_refl z

/-- The angle swept by a continuous map is `θ 1 - θ 0` for every continuous lift `θ`. -/
theorem sweptAngle_eq_sub {w : I → Circle} (hw : Continuous w) {θ : I → ℝ} (hθ : Continuous θ)
    (hθw : ∀ t, exp (θ t) = w t) : sweptAngle w = θ 1 - θ 0 := by
  rw [sweptAngle_of_continuous hw]
  exact angleChange_eq_sub _ hθ hθw

/-- The exponential of the angle swept by a continuous map `w` is `w 1 / w 0`. -/
theorem exp_sweptAngle {w : I → Circle} (hw : Continuous w) : exp (sweptAngle w) = w 1 / w 0 := by
  rw [sweptAngle_of_continuous hw, exp_angleChange]

/-- The angle swept by a continuous map is the change of one of its continuous lifts. -/
theorem exists_sweptAngle_eq_sub {w : I → Circle} (hw : Continuous w) :
    ∃ θ : I → ℝ, Continuous θ ∧ (∀ t, exp (θ t) = w t) ∧ sweptAngle w = θ 1 - θ 0 := by
  obtain ⟨θ, hθ⟩ := exists_lift (⟨⟨w, hw⟩, rfl, rfl⟩ : Path (w 0) (w 1))
  exact ⟨θ, θ.continuous, hθ, sweptAngle_eq_sub hw θ.continuous hθ⟩

/-- The angle swept by a pointwise product of continuous maps is the sum of the angles they
sweep. -/
theorem sweptAngle_mul {w w' : I → Circle} (hw : Continuous w) (hw' : Continuous w') :
    sweptAngle (w * w') = sweptAngle w + sweptAngle w' := by
  rw [sweptAngle_of_continuous hw, sweptAngle_of_continuous hw',
    sweptAngle_of_continuous (hw.mul hw')]
  exact angleChange_mul (⟨⟨w, hw⟩, rfl, rfl⟩ : Path (w 0) (w 1))
    (⟨⟨w', hw'⟩, rfl, rfl⟩ : Path (w' 0) (w' 1))

/-- Running a continuous map backwards negates the angle it sweeps. -/
theorem sweptAngle_comp_symm {w : I → Circle} (hw : Continuous w) :
    sweptAngle (fun t ↦ w (σ t)) = -sweptAngle w := by
  rw [sweptAngle_of_continuous (w := fun t ↦ w (σ t)) (hw.comp unitInterval.continuous_symm),
    sweptAngle_of_continuous hw, ← angleChange_symm]
  exact angleChange_congr _ _ fun _ ↦ rfl

/-- A loop sweeping the angle `n * (2 * π)` has degree `n`. -/
private theorem degree_eq_of_angleChange_eq {x : Circle} (γ : Path x x) {n : ℤ}
    (h : angleChange γ = n * (2 * π)) : degree γ = n := by
  rw [angleChange_eq_degree_mul] at h
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h

/-! ### Laws of the degree -/

/-- **Homotopy invariance of the degree.** If `F` is a homotopy from the loop `γ₀` to the loop
`γ₁` through loops (`F (s, 0) = F (s, 1)` for every `s`; the basepoint may move), then the two
loops have the same degree. -/
theorem degree_eq_of_homotopy {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y) (F : C(I × I, Circle))
    (h₀ : ∀ t, F (0, t) = γ₀ t) (h₁ : ∀ t, F (1, t) = γ₁ t) (hF : ∀ s, F (s, 0) = F (s, 1)) :
    degree γ₀ = degree γ₁ :=
  degree_eq_of_angleChange_eq _ <|
    (angleChange_eq_of_homotopy γ₀ γ₁ F h₀ h₁ (by simp [hF])).trans (angleChange_eq_degree_mul γ₁)

/-- Loops that agree pointwise have the same degree, however their basepoints are written. -/
theorem degree_congr {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y) (h : ∀ t, γ₀ t = γ₁ t) :
    degree γ₀ = degree γ₁ :=
  degree_eq_of_homotopy γ₀ γ₁ (γ₀.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩)
    (fun _ => rfl) h (fun _ => by simp)

/-- Continuously reparametrizing a based loop with its endpoints fixed preserves its degree. -/
theorem degree_eq_of_reparam {x y : Circle} (γ : Path x x) (η : Path y y)
    (φ : C(I, I)) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) (h : ∀ t, η t = γ (φ t)) :
    degree η = degree γ := by
  have heq := angleChange_eq_of_reparam γ η φ h₀ h₁ h
  rw [angleChange_eq_degree_mul, angleChange_eq_degree_mul] at heq
  exact_mod_cast mul_right_cancel₀ (by positivity : 2 * π ≠ 0) heq

/-- Reversing the traversal of a loop of directions and taking the opposite directions negates
its degree. -/
theorem degree_eq_neg_of_forall_eq_neg_symm {x y : Circle} (γ : Path x x) (η : Path y y)
    (h : ∀ t, η t = -γ (unitInterval.symm t)) :
    degree η = -degree γ := by
  have heq := angleChange_eq_neg_of_forall_eq_neg_symm γ η h
  rw [angleChange_eq_degree_mul, angleChange_eq_degree_mul, ← neg_mul] at heq
  exact_mod_cast mul_right_cancel₀ (by positivity : 2 * π ≠ 0) heq

/-- **Homotopy invariance of the degree of directions.** Let `F` be a homotopy of closed curves in
`ℂ` avoiding `0` (`F (s, 0) = F (s, 1)` for every `s`; the basepoint may move). Then the loops of
directions `F (0, t) / ‖F (0, t)‖` and `F (1, t) / ‖F (1, t)‖` of its two ends have the same
degree. -/
theorem degree_eq_of_homotopy_div_norm {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y)
    (F : C(I × I, ℂ)) (hne : ∀ st, F st ≠ 0) (h₀ : ∀ t, (γ₀ t : ℂ) = F (0, t) / ‖F (0, t)‖)
    (h₁ : ∀ t, (γ₁ t : ℂ) = F (1, t) / ‖F (1, t)‖) (hF : ∀ s, F (s, 0) = F (s, 1)) :
    degree γ₀ = degree γ₁ := by
  let G : C(I × I, Circle) := TauCeti.normalizeToSphere F F.continuous hne
  have hG (st : I × I) : (G st : ℂ) = F st / ‖F st‖ := by
    -- `Circle` is the unit sphere with its own coercion to `ℂ`. The normalization lemma
    -- uses the sphere subtype coercion, so expose that coercion here to allow rewriting.
    change ((TauCeti.normalizeToSphere F F.continuous hne st : Metric.sphere (0 : ℂ) 1) : ℂ) = _
    rw [TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_eq_div]
  exact degree_eq_of_homotopy γ₀ γ₁ G (fun t => Circle.ext (by rw [hG, h₀]))
    (fun t => Circle.ext (by rw [hG, h₁])) (fun s => Circle.ext (by rw [hG, hG, hF]))

/-- If a homotopy of closed curves in `ℂ` avoiding `0` joins a curve whose loop of directions
turns uniformly through the angle `a` from `θ₀`, with `exp a = 1`, to a curve of constant direction
`θ₀`, then `a = 0`. -/
theorem eq_zero_of_homotopy_div_norm_exp {θ₀ a : ℝ} (ha : exp a = 1) (F : C(I × I, ℂ))
    (hne : ∀ st, F st ≠ 0) (h₀ : ∀ s : I, (exp (θ₀ + a * s) : ℂ) = F (0, s) / ‖F (0, s)‖)
    (h₁ : ∀ s : I, (exp θ₀ : ℂ) = F (1, s) / ‖F (1, s)‖) (hF : ∀ s, F (s, 0) = F (s, 1)) :
    a = 0 := by
  let γ₀ : Path (exp θ₀) (exp θ₀) :=
    { toFun := fun s ↦ exp (θ₀ + a * s)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by rw [Set.Icc.coe_one, mul_one, exp_add, ha, mul_one] }
  have hdeg : degree γ₀ = 0 :=
    (degree_eq_of_homotopy_div_norm γ₀ (Path.refl (exp θ₀)) F hne h₀ h₁ hF).trans (degree_refl _)
  have hθ := sub_eq_degree_mul γ₀ (θ := fun s : I ↦ θ₀ + a * s) (by fun_prop) fun _ ↦ rfl
  rw [hdeg] at hθ
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, add_zero, Int.cast_zero,
    zero_mul] at hθ
  linarith

/-- Homotopic loops, relative to their basepoint, have the same degree. -/
theorem degree_eq_of_homotopic {x : Circle} {γ₀ γ₁ : Path x x} (h : γ₀.Homotopic γ₁) :
    degree γ₀ = degree γ₁ :=
  degree_eq_of_angleChange_eq _
    ((angleChange_eq_of_homotopic h).trans (angleChange_eq_degree_mul γ₁))

/-- The degree of the concatenation of two loops is the sum of their degrees. -/
@[simp]
theorem degree_trans {x : Circle} (γ₁ γ₂ : Path x x) :
    degree (γ₁.trans γ₂) = degree γ₁ + degree γ₂ :=
  degree_eq_of_angleChange_eq _ (by
    rw [angleChange_trans, angleChange_eq_degree_mul, angleChange_eq_degree_mul]; push_cast; ring)

/-- Reversing a loop negates its degree. -/
@[simp]
theorem degree_symm {x : Circle} (γ : Path x x) : degree γ.symm = -degree γ :=
  degree_eq_of_angleChange_eq _ (by
    rw [angleChange_symm, angleChange_eq_degree_mul]; push_cast; ring)

/-- Conjugating a loop by a path does not change its degree: `p⁻¹ ⬝ γ ⬝ p` has the degree of `γ`.
This is the invariance of the degree under change of basepoint. -/
theorem degree_symm_trans_trans {x y : Circle} (γ : Path x x) (p : Path x y) :
    degree (p.symm.trans (γ.trans p)) = degree γ :=
  degree_eq_of_angleChange_eq _ (by
    rw [angleChange_trans, angleChange_trans, angleChange_symm, angleChange_eq_degree_mul]; ring)

/-- The degree of the pointwise product of two loops is the sum of their degrees. -/
@[simp]
theorem degree_mul {x y : Circle} (γ₁ : Path x x) (γ₂ : Path y y) :
    degree (γ₁.mul γ₂) = degree γ₁ + degree γ₂ :=
  degree_eq_of_angleChange_eq _ (by
    rw [angleChange_mul, angleChange_eq_degree_mul, angleChange_eq_degree_mul]; push_cast; ring)

/-- The pointwise `n`-th power of a loop has `n` times its degree. -/
@[simp]
theorem degree_map_pow {x : Circle} (γ : Path x x) (n : ℕ) :
    degree (γ.map (continuous_pow n)) = n * degree γ := by
  induction n with
  | zero => simpa using degree_congr _ (Path.refl 1) fun t => by simp
  | succ n ih =>
    rw [degree_congr _ ((γ.map (continuous_pow n)).mul γ) fun t => by simp [pow_succ], degree_mul,
      ih]
    push_cast
    ring

/-- The loop `t ↦ exp(2πit)` at `1`, going once counterclockwise around the unit circle. -/
noncomputable def expLoop : Path (1 : Circle) 1 where
  toFun t := exp (2 * π * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem expLoop_apply (t : I) : expLoop t = exp (2 * π * t) :=
  (rfl)

/-- The counterclockwise loop `t ↦ exp(2πit)` has degree `1`: its angle lift `t ↦ 2πt` gains one
full turn. -/
@[simp]
theorem degree_expLoop : degree expLoop = 1 :=
  degree_eq_of_sub_eq expLoop (θ := fun t => 2 * π * t) (by fun_prop) (fun _ => rfl)
    (n := 1) (by simp)

/-- The numbers `a cos θ` and `b sin θ` do not vanish together for `a ≠ 0` and `b ≠ 0`. -/
private theorem mul_cos_sq_add_mul_sin_sq_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ) :
    0 < (a * cos θ) ^ 2 + (b * sin θ) ^ 2 := by
  have h1 := cos_sq_add_sin_sq θ
  rcases eq_or_ne (sin θ) 0 with hs | hs
  · rw [hs] at h1 ⊢
    rw [mul_pow, show cos θ ^ 2 = 1 by linarith]
    positivity
  · positivity

/-- For `a` and `b` of the same sign, a loop in the circle with values `(z / ‖z‖)ⁿ`, where
`z = a cos 2πt + i b sin 2πt` runs once counterclockwise around an ellipse, has degree `n`, like
the pointwise `n`-th power of `Circle.expLoop`, which is the case `a = b = 1`. -/
theorem degree_eq_of_forall_eq_pow {x : Circle} (γ : Path x x) {a b : ℝ} (hab : 0 < a * b)
    (n : ℕ)
    (hγ : ∀ t : I, (γ t : ℂ) =
      ((((a * cos (2 * π * t) : ℝ) : ℂ) + (b * sin (2 * π * t) : ℝ) * Complex.I) /
        ‖((a * cos (2 * π * t) : ℝ) : ℂ) + (b * sin (2 * π * t) : ℝ) * Complex.I‖) ^ n) :
    degree γ = n := by
  -- For negative `a` and `b` the loop is `(-1) ^ n` times the one for `-a` and `-b`.
  wlog ha : 0 < a generalizing x γ a b
  · have h := this (γ.mul (Path.refl ((-1) ^ n))) (a := -a) (b := -b) (by simpa using hab)
      (fun t ↦ ?_) (neg_pos.2 ((not_lt.1 ha).lt_of_ne (left_ne_zero_of_mul hab.ne')))
    · simpa using h
    · have hz : (((-a * cos (2 * π * t) : ℝ) : ℂ) + (-b * sin (2 * π * t) : ℝ) * Complex.I) =
          -(((a * cos (2 * π * t) : ℝ) : ℂ) + (b * sin (2 * π * t) : ℝ) * Complex.I) := by
        push_cast
        ring
      rw [hz, norm_neg, neg_div, neg_pow ((_ : ℂ) / _), ← hγ t]
      simp [mul_comm]
  have hb : 0 < b := (pos_iff_pos_of_mul_pos hab).1 ha
  -- Deform `a` and `b` linearly to `1`, through the positive numbers `(1 - s) c + s`.
  have hc {c : ℝ} (hc : 0 < c) (s : I) : 0 < (1 - (s : ℝ)) * c + s := by
    rcases s.property.1.eq_or_lt with h | h
    · simpa [← h] using hc
    · nlinarith [mul_nonneg (sub_nonneg.2 s.property.2) hc.le]
  let z : I × I → ℂ := fun p ↦ (((1 - (p.1 : ℝ)) * a + p.1) * cos (2 * π * p.2) : ℝ) +
    (((1 - (p.1 : ℝ)) * b + p.1) * sin (2 * π * p.2) : ℝ) * Complex.I
  have hz (p : I × I) : 0 < ‖z p‖ := by
    refine pos_of_mul_pos_left (a := ‖z p‖) ?_ (norm_nonneg (z p))
    rw [← sq, Complex.sq_norm, Complex.normSq_add_mul_I]
    exact mul_cos_sq_add_mul_sin_sq_pos (hc ha p.1).ne' (hc hb p.1).ne' _
  have hzc : Continuous z := by fun_prop
  let F : C(I × I, Circle) :=
    { toFun p := ⟨z p / ‖z p‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (hz p).ne'])⟩ ^ n
      continuous_toFun := (Continuous.subtype_mk (hzc.div
        (Complex.continuous_ofReal.comp hzc.norm) fun p ↦
          Complex.ofReal_ne_zero.2 (hz p).ne') _).pow n }
  have hF (p : I × I) : (F p : ℂ) = (z p / ‖z p‖) ^ n := coe_pow _ n
  refine (degree_eq_of_homotopy γ (expLoop.map (continuous_pow n)) F (fun t ↦ ?_) (fun t ↦ ?_)
    (fun s ↦ ?_)).trans (by simp)
  · refine coe_injective ?_
    rw [hF, hγ t]
    simp [z]
  · refine coe_injective ?_
    rw [hF]
    have h1 : z (1, t) = Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
      simp [z, Complex.exp_mul_I]
    rw [h1, Complex.norm_exp_ofReal_mul_I]
    simp
  · refine coe_injective ?_
    rw [hF, hF]
    simp [z]

/-- The pointwise inverse of a loop has the opposite degree. -/
@[simp]
theorem degree_inv {x : Circle} (γ : Path x x) : degree γ.inv = -degree γ :=
  degree_eq_of_angleChange_eq _ (by
    rw [angleChange_inv, angleChange_eq_degree_mul]; push_cast; ring)

/-- The pointwise `n`-th power of a loop has `n` times its degree, for an integer `n`. -/
@[simp]
theorem degree_map_zpow {x : Circle} (γ : Path x x) (n : ℤ) :
    degree (γ.map (continuous_zpow n)) = n * degree γ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [degree_congr _ (γ.map (continuous_pow k)) fun t ↦ by simp, degree_map_pow]
  · rw [degree_congr _ (γ.map (continuous_pow k)).inv fun t ↦ by simp, degree_inv,
      degree_map_pow]
    ring

/-- **Degrees of monomials in the coordinates of a torus loop.** If a loop `γ'` of the circle is
`t ↦ x(t) ^ a * y(t) ^ b` for a loop `γ = (x, y)` of the torus, then
`deg γ' = a deg x + b deg y`. -/
theorem degree_eq_of_forall_eq_zpow_mul_zpow {x : Circle × Circle} {y : Circle} (γ : Path x x)
    (γ' : Path y y) (a b : ℤ) (h : ∀ t, γ' t = (γ t).1 ^ a * (γ t).2 ^ b) :
    degree γ' = a * degree (γ.map continuous_fst) + b * degree (γ.map continuous_snd) := by
  rw [degree_congr γ' (((γ.map continuous_fst).map (continuous_zpow a)).mul
      ((γ.map continuous_snd).map (continuous_zpow b))) fun t ↦ by simp [h],
    degree_mul, degree_map_zpow, degree_map_zpow]

/-! ### Loops that avoid a point -/

/-- A loop in the circle that avoids some point `c` has degree zero. -/
theorem degree_eq_zero_of_forall_ne {x c : Circle} (γ : Path x x) (h : ∀ t, γ t ≠ c) :
    degree γ = 0 := by
  set δ := γ.mul (Path.refl (-c⁻¹))
  have hslit (t : I) : (δ t : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ ↦ h t ?_, coe_ne_zero _⟩
    have hδ : δ t = -1 := by
      rw [← exp_arg (δ t), hπ]
      exact Circle.ext (by simp [coe_exp, Complex.exp_pi_mul_I])
    simpa [δ, neg_eq_iff_eq_neg, mul_neg, mul_inv_eq_one] using hδ
  have hδ := degree_eq_of_sub_eq δ (θ := fun t ↦ Complex.arg (δ t))
    (continuous_iff_continuousAt.2 fun t ↦ (Complex.continuousAt_arg (hslit t)).comp
      (f := fun s ↦ (δ s : ℂ)) (by fun_prop))
    (fun t ↦ exp_arg _) (n := 0) (by simp)
  simpa [δ] using hδ

/-- Two loops in the circle that are never antipodal, `γ₀ t ≠ -γ₁ t` for every `t`, have the same
degree. -/
theorem degree_eq_of_forall_ne_neg {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y)
    (h : ∀ t, γ₀ t ≠ -γ₁ t) : degree γ₀ = degree γ₁ := by
  have h₀ := degree_eq_zero_of_forall_ne (γ₀.mul γ₁.inv) (c := -1) fun t ht ↦ h t (by
    simpa [mul_inv_eq_iff_eq_mul] using ht)
  rw [degree_mul, degree_inv] at h₀
  omega

/-- **Dog-on-a-leash.** Let `γ₀` and `γ₁` be the loops of directions `z t / ‖z t‖` and
`w t / ‖w t‖` of two families `z` and `w` of complex numbers. If `z` stays closer to `w` than `w`
is to the origin, `‖z t - w t‖ < ‖w t‖` for every `t`, then the two loops have the same degree. -/
theorem degree_eq_of_norm_sub_lt {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y) {z w : I → ℂ}
    (h₀ : ∀ t, (γ₀ t : ℂ) = z t / ‖z t‖) (h₁ : ∀ t, (γ₁ t : ℂ) = w t / ‖w t‖)
    (h : ∀ t, ‖z t - w t‖ < ‖w t‖) : degree γ₀ = degree γ₁ := by
  refine degree_eq_of_forall_ne_neg γ₀ γ₁ fun t ht ↦ (h t).not_ge ?_
  have hmul {u : ℂ} {v : Circle} (hv : (v : ℂ) = u / ‖u‖) : u = ‖u‖ * (v : ℂ) := by
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu]
    · rw [hv, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hu)]
  have hsub : z t - w t = -((‖z t‖ + ‖w t‖ : ℝ) * (γ₁ t : ℂ)) := by
    have hneg : (γ₀ t : ℂ) = -(γ₁ t : ℂ) := by rw [ht, coe_neg]
    push_cast
    linear_combination hmul (h₀ t) - hmul (h₁ t) + (‖z t‖ : ℂ) * hneg
  rw [hsub, norm_neg, norm_mul, Complex.norm_real, norm_coe, mul_one,
    Real.norm_of_nonneg (by positivity)]
  linarith [norm_nonneg (z t)]

end Circle
