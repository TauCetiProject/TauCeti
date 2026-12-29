/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.UnitInterval
import Mathlib.Analysis.Complex.Isometry

/-!
# The additive circle and the complex unit circle

For a nonzero real period `T`, Mathlib's `AddCircle.homeomorphCircle` identifies `AddCircle T`
with the complex unit circle `Circle`. This file records where that identification sends the
distinguished points: `0 : AddCircle T` is the point `1 : Circle`, so the inverse homeomorphism
carries `1` back to `0`; more generally it carries `exp (2πix / T)` back to the class of `x`.
For every topological space `X`, applying the circle exponential in the second factor gives
a quotient map `X × ℝ → X × Circle`.
In the other direction, `AddCircle.toCircle` sends the class of `t` to
`cos (2πt / T) + i sin (2πt / T)`, and the only points it sends to the real points `±1` of `Circle`
are `0` and the half period `T / 2`.
Applied to both factors, it identifies the torus `S¹ × S¹` with the standard torus
`UnitAddTorus (Fin 2) = ℝ² / ℤ²`. Applied coordinatewise, it identifies the standard torus
`UnitAddTorus ι` with the product of circles `ι → Circle` as topological groups.
Read through `AddCircle.toCircle`, the isometries `θ ↦ a ± θ` of `AddCircle T` are exactly the
restrictions of the real linear isometries of `ℂ`.
A real function whose classes in `AddCircle p` tend to a point along a filter with a basis of
preconnected sets, such as a one-sided neighborhood filter in `ℝ`, tends to one of its lifts: on a
connected set where the classes stay near a point, the function stays near one lift.
Near a point of continuity of a map to `AddCircle p`, the representatives in `[a, a + p)` of its
differences from that value, for `a` nonzero in the circle, vary continuously.
Finally, a continuous family `ψ (θ, ·)` of maps of `AddCircle T` starting at the identity, with
`ψ (-θ, ·)` a right inverse of `ψ (θ, ·)` and without fixed points at small positive times, moves,
at some small time, every point forward by a small continuous amount, and the short secants
`(q τ, q (τ + w))` of a loop `q` stay near the diagonal.
A real number vanishes in `UnitAddCircle = ℝ/ℤ` exactly when it is an integer.
The quotient map `[0, 1] → ℝ/ℤ` identifies only the two endpoints, and it is an open embedding
on `(0, 1)`.

## Main definitions

* `TauCeti.circleProdHomeomorphUnitAddTorus` — the homeomorphism `S¹ × S¹ ≃ₜ ℝ² / ℤ²`.
* `TauCeti.unitAddTorusEquivPiCircle` — the isomorphism of topological groups
  `UnitAddTorus ι ≃ₜ+ Additive (ι → Circle)`.

## Main results

* `TauCeti.isQuotientMap_prodMap_id_circleExp` — the map `id × Circle.exp` is a quotient map.
* `AddCircle.homeomorphCircle_symm_one` — the inverse circle homeomorphism sends `1` to `0` for
  every nonzero real period.
* `AddCircle.homeomorphCircle_symm_exp` — it sends `exp (2πix / T)` to the class of `x`.
* `AddCircle.homeomorphCircle_one_symm_exp` — for the unit period, it sends `exp (2πix)` to the
  class of `x`.
* `AddCircle.re_toCircle_coe`, `AddCircle.im_toCircle_coe` — the real and imaginary parts of
  `AddCircle.toCircle` at the class of `t` are `cos (2πt / T)` and `sin (2πt / T)`.
* `AddCircle.coe_mul_arg_toCircle` — the class of `T / (2π) * arg z` inverts `AddCircle.toCircle`.
* `AddCircle.toCircle_half_period`, `AddCircle.coe_half_period_ne_zero` — the half period is sent
  to `-1`, so it is not `0`.
* `AddCircle.coe_add_half_period_ne` — adding the half period moves every point.
* `AddCircle.im_toCircle_eq_zero_iff` — `0` and the half period are the only points at which
  `AddCircle.toCircle` is real.
* `AddCircle.exists_forall_eq_add_pos` — a continuous family `ψ (θ, ·)` of maps of the circle, the
  identity at time `0`, with `ψ (-θ, ·)` a right inverse of `ψ (θ, ·)` and without fixed points at
  small positive times, moves every point forward by a small continuous amount at some arbitrarily
  small nonzero time.
* `AddCircle.exists_forall_abs_sub_eq_norm_coe_of_isPreconnected`,
  `AddCircle.exists_tendsto_add_int_mul_of_tendsto_coe` — a real function whose classes in the
  circle stay near, or tend to, a point lifts near, or tends to, one of its lifts, on a
  preconnected set or along a filter with a preconnected basis.
* `AddCircle.continuousAt_equivIco_sub` — the representative in `[a, a + p)` of `f y - f x`
  depends continuously on `y` at a point `x` where `f` is continuous, when `a` is nonzero in the
  circle.
* `Function.Periodic.exists_uniformContinuous_eq_comp_circleExp` — a continuous function of nonzero
  period `T` factors through `t ↦ exp (2πit / T)` by a uniformly continuous function on `Circle`.
* `Function.Injective.secant_ne_zero` — a short forward secant of an injective circle map is nonzero
  when its defining function has no zeros off the diagonal.
* `UnitAddCircle.coe_eq_zero_iff` — a real number vanishes in `ℝ/ℤ` exactly when it is an
  integer.
* `unitInterval.eq_of_coe_addCircle_eq_of_mem_Ioo`,
  `unitInterval.isOpenEmbedding_coe_addCircle_Ioo` — the quotient map `[0, 1] → ℝ/ℤ` is injective
  at the points of `(0, 1)`, and an open embedding on `(0, 1)`.
* `ContinuousMap.exists_pos_forall_secant_mem` — the short secants `(q τ, q (τ + w))` of a loop
  `q` lie in any given open neighborhood of the diagonal.
* `TauCeti.circleProdHomeomorphUnitAddTorus_apply`,
  `TauCeti.circleProdHomeomorphUnitAddTorus_symm_apply` — the torus homeomorphism and its inverse
  act factorwise through `AddCircle.homeomorphCircle`.
* `TauCeti.circleProdHomeomorphUnitAddTorus_exp` — the torus homeomorphism sends
  `(exp (2πia), exp (2πib))` to the class of `(a, b)`.
* `AddCircle.exists_eq_add_zsmul_iff_exists_linearIsometryEquiv` — a self-map of `AddCircle T` is
  one of the isometries `θ ↦ a ± θ` exactly when, read through `AddCircle.toCircle`, it is the
  restriction of a real linear isometry of `ℂ`.
* `TauCeti.toMul_unitAddTorusEquivPiCircle_apply`,
  `TauCeti.unitAddTorusEquivPiCircle_symm_apply` — the torus isomorphism and its inverse act
  coordinatewise through `AddCircle.homeomorphCircle`.
-/

public section

/-- Applying the circle exponential in the second factor is a quotient map. -/
theorem TauCeti.isQuotientMap_prodMap_id_circleExp {X : Type*} [TopologicalSpace X] :
    Topology.IsQuotientMap (Prod.map (id : X → X) Circle.exp) :=
  (IsOpenQuotientMap.id.prodMap
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap).isQuotientMap

namespace AddCircle

/-- For a nonzero period, every point of the unit circle has an additive representative. -/
theorem surjective_toCircle {T : ℝ} (hT : T ≠ 0) : Function.Surjective (@toCircle T) := by
  simpa only [Function.Surjective, homeomorphCircle_apply] using (homeomorphCircle hT).surjective

/-- The inverse homeomorphism `AddCircle.homeomorphCircle.symm` carries `1 : Circle` to `0`. -/
@[simp]
theorem homeomorphCircle_symm_one {T : ℝ} (hT : T ≠ 0) :
    (AddCircle.homeomorphCircle hT).symm 1 = 0 := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

/-- The inverse homeomorphism `AddCircle.homeomorphCircle.symm` carries `exp (2πix / T)` to the
class of `x`. -/
@[simp]
theorem homeomorphCircle_symm_exp {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    (AddCircle.homeomorphCircle hT).symm (Circle.exp (2 * Real.pi / T * x)) = x := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

/-- For the unit period, the inverse homeomorphism `AddCircle.homeomorphCircle.symm` carries
`exp (2πix)` to the class of `x`. -/
@[simp]
theorem homeomorphCircle_one_symm_exp (x : ℝ) :
    (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * x)) =
      (x : UnitAddCircle) := by
  simpa using homeomorphCircle_symm_exp one_ne_zero x

open Real in
/-- On any circle of nonzero period `T`, the class of `T / (2 * π) * arg z` inverts
`AddCircle.toCircle`. -/
@[simp]
theorem coe_mul_arg_toCircle {T : ℝ} (hT : T ≠ 0) (t : AddCircle T) :
    ((T / (2 * π) * Complex.arg (toCircle t) : ℝ) : AddCircle T) = t := by
  refine injective_toCircle hT ?_
  rw [toCircle_apply_mk, ← mul_assoc, div_mul_div_cancel₀' two_pi_pos.ne',
    div_self hT, one_mul, Circle.exp_arg]

/-- The real part of `AddCircle.toCircle` at the class of `t` is `cos (2πt / T)`. -/
@[simp]
theorem re_toCircle_coe (T t : ℝ) :
    (toCircle (t : AddCircle T) : ℂ).re = Real.cos (2 * Real.pi / T * t) := by
  rw [toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `AddCircle.toCircle` at the class of `t` is `sin (2πt / T)`. -/
@[simp]
theorem im_toCircle_coe (T t : ℝ) :
    (toCircle (t : AddCircle T) : ℂ).im = Real.sin (2 * Real.pi / T * t) := by
  rw [toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The half period `T / 2` of `AddCircle T` is sent to `-1` by `AddCircle.toCircle`. -/
@[simp]
theorem toCircle_half_period {T : ℝ} (hT : T ≠ 0) : toCircle ((T / 2 : ℝ) : AddCircle T) = -1 := by
  have hangle : 2 * Real.pi / T * (T / 2) = Real.pi := by field_simp
  ext1
  rw [toCircle_apply_mk, Circle.coe_exp, Circle.coe_neg, Circle.coe_one, hangle]
  exact Complex.exp_pi_mul_I

/-- For a nonzero period `T`, the half period `T / 2` is a nonzero point of `AddCircle T`. -/
theorem coe_half_period_ne_zero {T : ℝ} (hT : T ≠ 0) : ((T / 2 : ℝ) : AddCircle T) ≠ 0 :=
  fun h ↦ by
    have := congrArg (fun x ↦ (toCircle x : ℂ).re) h
    norm_num [hT] at this

/-- For a nonzero period `T`, the points `a + T / 2` and `a` of `AddCircle T` are different. -/
theorem coe_add_half_period_ne {T : ℝ} (hT : T ≠ 0) (a : ℝ) :
    ((a + T / 2 : ℝ) : AddCircle T) ≠ a :=
  fun h ↦ coe_half_period_ne_zero hT <| by
    rw [show T / 2 = a + T / 2 - a by ring, coe_sub, h, sub_self]

/-- **The real points of the circle.** For a nonzero period `T`, the value of `AddCircle.toCircle`
at `x` is real exactly when `x` is `0` or the half period `T / 2`; these are sent to `1` and `-1`.
-/
theorem im_toCircle_eq_zero_iff {T : ℝ} (hT : T ≠ 0) {x : AddCircle T} :
    (toCircle x : ℂ).im = 0 ↔ x = 0 ∨ x = ((T / 2 : ℝ) : AddCircle T) := by
  -- The real points of the circle are `1` and `-1`, and `0` and `T / 2` are their unique
  -- preimages, by injectivity of `toCircle`.
  rw [Circle.im_coe_eq_zero_iff, ← toCircle_half_period hT, ← toCircle_zero (T := T),
    (injective_toCircle hT).eq_iff, (injective_toCircle hT).eq_iff]

section Displacement

open Set Filter
open scoped Topology

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Maps moving the circle forward.** A continuous family `ψ (θ, ·)` of maps of `AddCircle T`,
equal to the identity at `θ = 0`, with `ψ (-θ, ·)` a right inverse of `ψ (θ, ·)`, and without fixed
points for small `θ > 0`, moves every point forward by a continuous amount `d τ ∈ (0, δ)` at some
time `c ≠ 0` satisfying any property `P` holding near `0`. For small `θ` the displacement
`ψ (θ, τ) - τ` lifts continuously to a small real number, which never vanishes and hence, the circle
being connected, has constant sign; if it is negative, the time `-θ` moves points forward. -/
theorem exists_forall_eq_add_pos (ψ : ℝ × AddCircle T → AddCircle T)
    (hψ : Continuous ψ) (hψ0 : ∀ τ, ψ (0, τ) = τ) (hψinv : ∀ θ τ, ψ (θ, ψ (-θ, τ)) = τ)
    (hψne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ τ, ψ (θ, τ) ≠ τ) {δ : ℝ} (hδ : 0 < δ)
    {P : ℝ → Prop} (hP : ∀ᶠ θ in 𝓝 (0 : ℝ), P θ) :
    ∃ c : ℝ, c ≠ 0 ∧ P c ∧ ∃ d : AddCircle T → ℝ, Continuous d ∧
      ∀ τ, d τ ∈ Ioo 0 δ ∧ ψ (c, τ) = τ + d τ := by
  wlog hδT : δ ≤ T / 2 generalizing δ
  · obtain ⟨c, hc0, hcP, d, hdc, hd⟩ := this (half_pos hT.out) le_rfl
    exact ⟨c, hc0, hcP, d, hdc, fun τ ↦
      ⟨⟨(hd τ).1.1, (hd τ).1.2.trans (not_le.1 hδT)⟩, (hd τ).2⟩⟩
  let N : Set (AddCircle T) := (↑) '' Ioo (-δ) δ
  have hnear : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ τ ∈ (univ : Set (AddCircle T)), ψ (c, τ) - τ ∈ N :=
    isCompact_univ.eventually_forall_of_forall_eventually fun τ _ ↦
      ((by fun_prop : Continuous fun cτ : ℝ × AddCircle T ↦ ψ cτ - cτ.2)
        |>.continuousAt.preimage_mem_nhds <| (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds
          ⟨0, ⟨neg_lt_zero.2 hδ, hδ⟩, by simp [hψ0]⟩)
  have hPneg : ∀ᶠ θ in 𝓝 (0 : ℝ), P (-θ) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hP
  obtain ⟨θ, hθ0, ⟨hθP, hθPneg, hθnear⟩, hθne⟩ := (eventually_mem_nhdsWithin.and <|
    ((hP.and (hPneg.and hnear)).filter_mono nhdsWithin_le_nhds).and hψne).exists
  have hIco {w : ℝ} (hw : w ∈ Ioo (-δ) δ) : w ∈ Ico (-(T / 2)) (-(T / 2) + T) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  let d : AddCircle T → ℝ := fun τ ↦ AddCircle.equivIco T (-(T / 2)) (ψ (θ, τ) - τ)
  have hd (τ : AddCircle T) : d τ ∈ Ioo (-δ) δ ∧ ψ (θ, τ) = τ + d τ := by
    obtain ⟨w, hw, hwψ⟩ := hθnear τ (mem_univ τ)
    have hdw : d τ = w := by simp only [d, ← hwψ, AddCircle.equivIco_coe_eq (hIco hw)]
    exact ⟨hdw ▸ hw, by rw [hdw, hwψ, add_sub_cancel]⟩
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun τ ↦ by
    obtain ⟨w, hw, hwψ⟩ := hθnear τ (mem_univ τ)
    refine continuous_subtypeVal.continuousAt.comp <|
      (AddCircle.continuousAt_equivIco T _ fun h ↦ ?_).comp (by fun_prop)
    rw [← hwψ, AddCircle.coe_eq_coe_iff_of_mem_Ico (hIco hw)
      ⟨le_rfl, by linarith [hT.out]⟩] at h
    linarith [hw.1]
  have hdne (τ : AddCircle T) : d τ ≠ 0 := fun h ↦ hθne τ (by simp [(hd τ).2, h])
  have hsign {a b : AddCircle T} (ha : d a < 0) : d b < 0 := not_le.1 fun hb ↦
    let ⟨τ, hτ⟩ := intermediate_value_univ a b hdc ⟨ha.le, hb⟩
    hdne τ hτ
  by_cases hpos : ∀ τ, 0 < d τ
  · exact ⟨θ, hθ0.ne', hθP, d, hdc, fun τ ↦ ⟨⟨hpos τ, (hd τ).1.2⟩, (hd τ).2⟩⟩
  obtain ⟨a, ha⟩ := not_forall.1 hpos
  have hneg (τ : AddCircle T) : d τ < 0 := hsign ((not_lt.1 ha).lt_of_ne (hdne a))
  refine ⟨-θ, neg_ne_zero.2 hθ0.ne', hθPneg, fun τ ↦ -d (ψ (-θ, τ)),
    (hdc.comp (by fun_prop)).neg, fun τ ↦ ⟨⟨neg_pos.2 (hneg _), ?_⟩, ?_⟩⟩
  · linarith [(hd (ψ (-θ, τ))).1.1]
  · have h := (hd (ψ (-θ, τ))).2
    rw [hψinv] at h
    rw [AddCircle.coe_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact h.symm

end Displacement

section Lift

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {p : ℝ}

/-- **Lifting on a connected set.** If a function `f` with values in `ℝ`, continuous on a
preconnected set `s`, stays within `p / 2` of the class of `y` in `AddCircle p`, then on `s` it
stays near one lift `y + n p` of that class: its distance to `y + n p` is the distance in the
circle. -/
theorem exists_forall_abs_sub_eq_norm_coe_of_isPreconnected (hp : 0 < p) {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) {y : ℝ}
    (hsmall : ∀ x ∈ s, ‖((f x - y : ℝ) : AddCircle p)‖ < p / 2) :
    ∃ n : ℤ, ∀ x ∈ s, |f x - (y + n * p)| = ‖((f x - y : ℝ) : AddCircle p)‖ := by
  set k : X → ℤ := fun x ↦ round (p⁻¹ * (f x - y))
  have hk (x : X) : ‖((f x - y : ℝ) : AddCircle p)‖ = |f x - (y + k x * p)| := by
    rw [norm_eq, sub_sub]
  -- Two points of `s` cannot have different nearest multiples of the period: the image of `s`
  -- is an interval, which would contain a point at distance `p / 2` from `y + p ℤ`.
  have hle {x₁ x₂ : X} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) : ¬k x₁ < k x₂ := by
    intro hlt
    have h₁ := hsmall x₁ hx₁
    have h₂ := hsmall x₂ hx₂
    rw [hk, abs_lt] at h₁ h₂
    have hk' : (k x₁ : ℝ) + 1 ≤ k x₂ := by exact_mod_cast hlt
    obtain ⟨x, hx, hfx⟩ : y + (k x₁ + 1 / 2) * p ∈ f '' s :=
      (hs.image f hf).Icc_subset (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂)
        ⟨by nlinarith, by nlinarith⟩
    have h := hsmall x hx
    rw [hfx, show y + (k x₁ + 1 / 2) * p - y = p / 2 + (k x₁ : ℤ) * p by ring,
      coe_add_int_mul_period, norm_half_period_eq, abs_of_pos hp] at h
    linarith
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  refine ⟨k x₀, fun x hx ↦ ?_⟩
  rw [hk, le_antisymm (not_lt.1 (hle hx₀ hx)) (not_lt.1 (hle hx hx₀))]

/-- **Lifting a limit from the circle.** Let `l` be a filter with a basis of preconnected sets,
for instance a one-sided neighborhood filter `𝓝[>] a` in `ℝ`, and `f` a real function continuous on
a set of `l`. If the classes of `f` in `AddCircle p` tend to the class of `y` along `l`, then `f`
itself tends to one of its lifts `y + n p`. -/
theorem exists_tendsto_add_int_mul_of_tendsto_coe (hp : 0 < p) {l : Filter X}
    (hl : ∀ u ∈ l, ∃ v ∈ l, v ⊆ u ∧ IsPreconnected v) {f : X → ℝ} {u : Set X} (hu : u ∈ l)
    (hf : ContinuousOn f u) {y : ℝ}
    (h : Tendsto (fun x ↦ (f x : AddCircle p)) l (𝓝 (y : AddCircle p))) :
    ∃ n : ℤ, Tendsto f l (𝓝 (y + n * p)) := by
  have hnorm : Tendsto (fun x ↦ ‖((f x - y : ℝ) : AddCircle p)‖) l (𝓝 0) := by
    simpa [coe_sub] using tendsto_iff_norm_sub_tendsto_zero.1 h
  obtain ⟨v, hv, hvu, hvc⟩ := hl _ (inter_mem hu
    (hnorm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < p / 2))))
  obtain ⟨n, hn⟩ := exists_forall_abs_sub_eq_norm_coe_of_isPreconnected hp hvc
    (hf.mono fun x hx ↦ (hvu hx).1) fun x hx ↦ (hvu hx).2
  refine ⟨n, tendsto_iff_norm_sub_tendsto_zero.2 (hnorm.congr' ?_)⟩
  filter_upwards [hv] with x hx
  rw [Real.norm_eq_abs, hn x hx]

end Lift

/-- For a map `f` to `AddCircle p` continuous at `x`, and `a` with nonzero class, the representative
in `[a, a + p)` of `f y - f x` depends continuously on `y` at `x`. -/
theorem continuousAt_equivIco_sub {X : Type*} [TopologicalSpace X] {p : ℝ} [Fact (0 < p)]
    {f : X → AddCircle p} {x : X} (hf : ContinuousAt f x) {a : ℝ}
    (ha : (a : AddCircle p) ≠ 0) :
    ContinuousAt (fun y ↦ (equivIco p a (f y - f x) : ℝ)) x :=
  continuous_subtypeVal.continuousAt.comp <|
    (continuousAt_equivIco p a ha.symm).comp_of_eq (hf.sub continuousAt_const) (sub_self _)

end AddCircle

/-- A real number is zero in `ℝ/ℤ` exactly when it is an integer. -/
theorem UnitAddCircle.coe_eq_zero_iff {a : ℝ} :
    (a : UnitAddCircle) = 0 ↔ ∃ n : ℤ, a = n := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one, eq_comm]

/-- Two real numbers are equal in `ℝ/ℤ` exactly when their difference is an integer. -/
theorem UnitAddCircle.coe_eq_coe_iff {a b : ℝ} :
    (a : UnitAddCircle) = b ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, UnitAddCircle.coe_eq_zero_iff]

namespace ContinuousMap

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {T : ℝ} [Fact (0 < T)]

/-- **Short secants of a loop.** The pairs `(q τ, q (τ + w))` of points of a loop `q` in `X`,
parametrized by `AddCircle T`, with a short step `w`, lie in any given open neighborhood `U` of the
diagonal, uniformly in `τ`. -/
theorem exists_pos_forall_secant_mem (q : C(AddCircle T, X)) {U : Set (X × X)}
    (hU : IsOpen U) (hdiag : ∀ x, (x, x) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, |w| < δ → ∀ τ : AddCircle T, (q τ, q (τ + w)) ∈ U := by
  have hnear : ∀ᶠ w : ℝ in 𝓝 0, ∀ τ ∈ (univ : Set (AddCircle T)), (q τ, q (τ + w)) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun τ _ ↦
      ((by fun_prop : Continuous fun z : ℝ × AddCircle T ↦ (q z.2, q (z.2 + z.1)))
        |>.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hdiag (q τ))))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hnear
  exact ⟨δ, hδ, fun w hw τ ↦ hsub (by rwa [Real.dist_eq, sub_zero]) τ (mem_univ τ)⟩

end ContinuousMap

namespace Function.Injective

open Set

/-- A secant of an injective map from `AddCircle T` with a step in `(0, T)` is nonzero if `S`
has no zeros off the diagonal in the neighborhood containing the pair. -/
theorem secant_ne_zero {X Y : Type*} [Zero Y] {T : ℝ} [Fact (0 < T)]
    {q : AddCircle T → X} (hq : Function.Injective q) {S : X × X → Y} {U : Set (X × X)}
    (hzero : ∀ x y, (x, y) ∈ U → S (x, y) = 0 → x = y)
    {w : ℝ} (hw : w ∈ Ioo 0 T) {τ : AddCircle T} (hU : (q τ, q (τ + w)) ∈ U) :
    S (q τ, q (τ + w)) ≠ 0 := by
  intro h
  have hw0 : ((w : ℝ) : AddCircle T) = 0 := by
    simpa using (hq (hzero _ _ hU h)).symm
  exact hw.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hw.1.le, hw.2⟩).1 hw0)

end Function.Injective

namespace Function.Periodic

/-- **A continuous periodic function is uniformly continuous on the circle.** A continuous function
`g` of nonzero period `T` on `ℝ` factors through `t ↦ exp (2π i t / T)` by a uniformly continuous
function on the circle: points `t`, `t'` whose images on the circle are close have close values. -/
theorem exists_uniformContinuous_eq_comp_circleExp {E : Type*} [UniformSpace E]
    {g : ℝ → E} {T : ℝ} (hT : T ≠ 0) (hp : Periodic g T) (hg : Continuous g) :
    ∃ G : Circle → E, UniformContinuous G ∧ ∀ t, g t = G (Circle.exp (2 * Real.pi / T * t)) := by
  -- `g` descends to `AddCircle T ≃ₜ Circle`, which is compact.
  have hl : Continuous hp.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.2 hg
  refine ⟨hp.lift ∘ (AddCircle.homeomorphCircle hT).symm,
    CompactSpace.uniformContinuous_of_continuous
      (hl.comp (AddCircle.homeomorphCircle hT).symm.continuous), fun t ↦ ?_⟩
  rw [Function.comp_apply, AddCircle.homeomorphCircle_symm_exp hT, hp.lift_coe]

end Function.Periodic

namespace TauCeti

/-- The torus `S¹ × S¹` is homeomorphic to the standard torus `UnitAddTorus (Fin 2) = ℝ² / ℤ²`,
each circle factor being identified with `ℝ / ℤ` by `AddCircle.homeomorphCircle`. -/
noncomputable def circleProdHomeomorphUnitAddTorus : Circle × Circle ≃ₜ UnitAddTorus (Fin 2) :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans Homeomorph.finTwoArrow.symm

/-- The identification of `S¹ × S¹` with `ℝ² / ℤ²` reads each circle factor through
`AddCircle.homeomorphCircle.symm`. -/
@[simp]
theorem circleProdHomeomorphUnitAddTorus_apply (z : Circle × Circle) :
    circleProdHomeomorphUnitAddTorus z =
      ![(AddCircle.homeomorphCircle one_ne_zero).symm z.1,
        (AddCircle.homeomorphCircle one_ne_zero).symm z.2] := by
  ext i
  fin_cases i <;> simp [circleProdHomeomorphUnitAddTorus]

/-- The inverse identification of `ℝ² / ℤ²` with `S¹ × S¹` sends the coordinates of a point to the
circle by `AddCircle.toCircle`. -/
@[simp]
theorem circleProdHomeomorphUnitAddTorus_symm_apply (x : UnitAddTorus (Fin 2)) :
    circleProdHomeomorphUnitAddTorus.symm x =
      (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)) := by
  simp [circleProdHomeomorphUnitAddTorus, AddCircle.homeomorphCircle_apply]

/-- The identification of `S¹ × S¹` with `ℝ² / ℤ²` sends `(exp (2πia), exp (2πib))` to the class
of `(a, b)`. -/
theorem circleProdHomeomorphUnitAddTorus_exp (a b : ℝ) :
    circleProdHomeomorphUnitAddTorus
        (Circle.exp (2 * Real.pi * a), Circle.exp (2 * Real.pi * b)) =
      ![(a : UnitAddCircle), (b : UnitAddCircle)] := by
  ext i
  fin_cases i <;> simp [circleProdHomeomorphUnitAddTorus]

/-- The standard torus `UnitAddTorus ι = (ℝ / ℤ)^ι` is isomorphic as a topological group to the
product `ι → Circle` of unit circles, each coordinate being identified with `Circle` by
`AddCircle.homeomorphCircle`. The group `ι → Circle` is multiplicative, so it appears as
`Additive (ι → Circle)`. -/
noncomputable def unitAddTorusEquivPiCircle {ι : Type*} : UnitAddTorus ι ≃ₜ+ Additive (ι → Circle)
    where
  toEquiv := (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toEquiv.trans Additive.ofMul
  map_add' x y := by
    ext i
    simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun := continuous_ofMul.comp (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous
  continuous_invFun := (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp continuous_toMul

/-- The torus isomorphism `TauCeti.unitAddTorusEquivPiCircle` sends each coordinate to the circle
by `AddCircle.toCircle`. -/
@[simp]
theorem toMul_unitAddTorusEquivPiCircle_apply {ι : Type*} (x : UnitAddTorus ι) (i : ι) :
    (unitAddTorusEquivPiCircle x).toMul i = AddCircle.toCircle (x i) := by
  simp [unitAddTorusEquivPiCircle, AddCircle.homeomorphCircle_apply]

/-- The inverse of the torus isomorphism `TauCeti.unitAddTorusEquivPiCircle` reads each coordinate
through `AddCircle.homeomorphCircle.symm`. -/
@[simp]
theorem unitAddTorusEquivPiCircle_symm_apply {ι : Type*} (z : ι → Circle) (i : ι) :
    unitAddTorusEquivPiCircle.symm (Additive.ofMul z) i =
      (AddCircle.homeomorphCircle one_ne_zero).symm (z i) := by
  rw [Homeomorph.eq_symm_apply, AddCircle.homeomorphCircle_apply,
    ← toMul_unitAddTorusEquivPiCircle_apply, ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]

end TauCeti

namespace AddCircle

/-- A self-map `f` of the circle `AddCircle T`, `T ≠ 0`, is one of the isometries `θ ↦ a + e • θ`,
`e = ±1`, exactly when, read through `AddCircle.toCircle : AddCircle T → Circle ⊆ ℂ`, it is the
restriction of a real linear isometry of `ℂ`: a rotation `z ↦ u * z` for `θ ↦ a + θ`, and a
rotation composed with conjugation for `θ ↦ a - θ`, where `u = toCircle a`. -/
theorem exists_eq_add_zsmul_iff_exists_linearIsometryEquiv {T : ℝ} (hT : T ≠ 0)
    (f : AddCircle T → AddCircle T) :
    (∃ (a : AddCircle T) (e : ℤ), e * e = 1 ∧ ∀ θ, f θ = a + e • θ) ↔
      ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ θ, ((f θ).toCircle : ℂ) = L θ.toCircle := by
  constructor
  · rintro ⟨a, e, he, hf⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl
    · exact ⟨rotation a.toCircle, fun θ ↦ by simp [hf, toCircle_add]⟩
    · exact ⟨Complex.conjLIE.trans (rotation a.toCircle), fun θ ↦ by
        simp [hf, toCircle_add, toCircle_neg, Complex.inv_eq_conj]⟩
  · rintro ⟨L, hL⟩
    obtain ⟨u, hu⟩ := linear_isometry_complex L
    -- Every point of the circle is `toCircle a` for some `a`.
    obtain ⟨a, rfl⟩ := surjective_toCircle hT u
    rcases hu with rfl | rfl
    · exact ⟨a, 1, rfl, fun θ ↦ injective_toCircle hT (Circle.ext (by simp [hL, toCircle_add]))⟩
    · exact ⟨a, -1, rfl, fun θ ↦ injective_toCircle hT (Circle.ext (by
        simp [hL, toCircle_add, toCircle_neg, Complex.inv_eq_conj]))⟩

end AddCircle

namespace unitInterval

open Set Topology

/-- The quotient map `[0, 1] → ℝ / ℤ` identifies only the two endpoints: a point of `(0, 1)` is
the only point of `[0, 1]` with its image. -/
theorem eq_of_coe_addCircle_eq_of_mem_Ioo {s t : I} (ht : t ∈ Ioo (0 : I) 1)
    (h : ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))) : s = t := by
  have ht' : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨t.prop.1, (zero_add (1 : ℝ)).symm ▸ ht.2⟩
  rcases eq_or_ne s 1 with rfl | hs
  · -- The endpoint `1` has the image `[0]` of `0`, which no point of `(0, 1)` has.
    refine absurd (AddCircle.injOn_coe_Ico 1 0 (left_mem_Ico.2 (lt_add_one 0)) ht' ?_)
      (ne_of_lt (show (0 : ℝ) < t from ht.1))
    rw [← h, Set.Icc.coe_one, QuotientAddGroup.mk_zero, AddCircle.coe_period]
  · exact Subtype.ext (AddCircle.injOn_coe_Ico 1 0
      ⟨s.prop.1, (zero_add (1 : ℝ)).symm ▸ lt_of_le_of_ne s.prop.2 fun h ↦ hs (Subtype.ext h)⟩
      ht' h)

/-- The quotient map `[0, 1] → ℝ / ℤ` is an open embedding on `(0, 1)`. -/
theorem isOpenEmbedding_coe_addCircle_Ioo :
    IsOpenEmbedding fun s : Ioo (0 : I) 1 ↦ (((s : I) : ℝ) : AddCircle (1 : ℝ)) :=
  .of_continuous_injective_isOpenMap (by fun_prop)
    (fun s s' hss' ↦ Subtype.ext (eq_of_coe_addCircle_eq_of_mem_Ioo s'.prop hss'))
    (QuotientAddGroup.isOpenMap_coe.comp isOpenEmbedding_coe_Ioo.isOpenMap)

end unitInterval
