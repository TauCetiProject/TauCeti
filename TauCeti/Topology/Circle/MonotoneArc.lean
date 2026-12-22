/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected

/-!
# Arcs of the circle bounded in real part

Every point `z` of the unit circle is joined to `-1` by an arc on which the real part is at most
`Re z` (`Circle.joinedIn_setOf_re_le_re_neg_one`), and to `1` by an arc on which the real part is at
least `Re z` (`Circle.joinedIn_setOf_re_le_re_one`). Writing `z = exp (i θ)` with
`θ = arg z ∈ (-π, π]`, the arcs turn the angle `|θ|` monotonically to `π`, respectively to `0`, on
the side of `θ`; the real part is `cos` of that angle (`Circle.re_eq_cos_abs_arg`), which is
antitone on `[0, π]`.

These arcs move a point of the circle while controlling a quantity that is monotone in its real
part, such as the trace `Re z · trace √(A Aᵀ)` of a symplectic `2 × 2` matrix with polar coordinate
`z`.
-/

public section

namespace Circle

/-- The sign `ε = ±1` with `arg z = ε |arg z|`. -/
private theorem exists_sign_mul_abs_arg (z : Circle) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * |(z : ℂ).arg| = (z : ℂ).arg := by
  rcases lt_or_ge (z : ℂ).arg 0 with h | h
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩

/-- The real part of `exp (i t)` is `cos t`. -/
theorem re_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The real part of a point `z` of the circle is the cosine of `|arg z|`. -/
theorem re_eq_cos_abs_arg (z : Circle) : (z : ℂ).re = Real.cos |(z : ℂ).arg| := by
  rw [Real.cos_abs, ← re_exp, Circle.exp_arg]

/-- The arc `t ↦ exp (i ε t)`, for `t` between `|arg z|` and `b`, joins `z` to `exp (i ε b)` when
`arg z = ε |arg z|`. -/
private theorem joinedIn_exp_sign_mul (z : Circle) {ε : ℝ}
    (hεz : ε * |(z : ℂ).arg| = (z : ℂ).arg) (b : ℝ) :
    JoinedIn (Circle.exp '' ((fun t ↦ ε * t) '' Set.uIcc |(z : ℂ).arg| b)) z
      (Circle.exp (ε * b)) := by
  have hJ : JoinedIn (Set.uIcc |(z : ℂ).arg| b) |(z : ℂ).arg| b :=
    (convex_uIcc _ _).isPathConnected Set.nonempty_uIcc |>.joinedIn _ Set.left_mem_uIcc _
      Set.right_mem_uIcc
  have h := (hJ.map (f := fun t ↦ ε * t) (continuous_const.mul continuous_id).continuousOn).map
    (f := Circle.exp) Circle.exp.continuous.continuousOn
  rwa [hεz, Circle.exp_arg] at h

/-- The real part of `exp (i ε t)` is `cos t` for `ε = ±1`. -/
private theorem re_exp_sign_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
    ((Circle.exp (ε * t) : Circle) : ℂ).re = Real.cos t := by
  rcases hε with rfl | rfl <;> rw [re_exp] <;> simp

/-- **A point `z` of the circle is joined to `-1` by an arc on which the real part stays at most
`Re z`**: the arc stays in `{w | Re w ≤ Re z}`. -/
theorem joinedIn_setOf_re_le_re_neg_one (z : Circle) :
    JoinedIn {w : Circle | (w : ℂ).re ≤ (z : ℂ).re} z (-1) := by
  obtain ⟨ε, hε, hεz⟩ := exists_sign_mul_abs_arg z
  have ha := Complex.abs_arg_le_pi (z : ℂ)
  have h₁ : Circle.exp (ε * Real.pi) = -1 := by
    ext
    rcases hε with rfl | rfl <;> simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  refine h₁ ▸ (joinedIn_exp_sign_mul z hεz Real.pi).mono ?_
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  rw [Set.uIcc_of_le ha] at hθ
  rw [Set.mem_ofPred_eq, re_exp_sign_mul hε, re_eq_cos_abs_arg z]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.2 hθ.1

/-- **A point `z` of the circle is joined to `1` by an arc on which the real part stays at least
`Re z`**: the arc stays in `{w | Re z ≤ Re w}`. -/
theorem joinedIn_setOf_re_le_re_one (z : Circle) :
    JoinedIn {w : Circle | (z : ℂ).re ≤ (w : ℂ).re} z 1 := by
  obtain ⟨ε, hε, hεz⟩ := exists_sign_mul_abs_arg z
  have h := joinedIn_exp_sign_mul z hεz 0
  rw [mul_zero, Circle.exp_zero] at h
  refine h.mono ?_
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  rw [Set.uIcc_of_ge (abs_nonneg _)] at hθ
  rw [Set.mem_ofPred_eq, re_exp_sign_mul hε, re_eq_cos_abs_arg z]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (Complex.abs_arg_le_pi _) hθ.2

end Circle
