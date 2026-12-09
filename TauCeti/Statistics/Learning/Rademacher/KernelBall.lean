/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Learning.Rademacher.Linear

/-!
# Rademacher complexity of kernel balls

By the reproducing property, the ball of radius `B` of a reproducing kernel Hilbert space of
real functions is a linear class with feature map `x ↦ K(·, x)`. The bounds for linear classes
therefore give complexity at most `(B / n) √(∑ i, ‖K(x i, x i)‖)`, and at most `B r / √n` when
`‖K(x i, x i)‖ ≤ r ^ 2` on the sample with `r ≥ 0`.

## Main results

* `TauCeti.empiricalRademacherComplexity_closedBall_le`: the two bounds for the ball of radius
  `B` of a reproducing kernel Hilbert space.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Thm. 6.12 (p. 118).
-/

public section

noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace TauCeti

/-! ### Kernel balls -/

open Metric in
/-- **Rademacher complexity of a kernel ball.** The ball of radius `B` of a reproducing kernel
Hilbert space `H` of real functions on `X`, with kernel `K`, has empirical Rademacher complexity
at most `(B / n) √(∑ i, ‖K(x i, x i)‖)` on a sample `x` of size `n`, and at most `B r / √n` when
`‖K(x i, x i)‖ ≤ r ^ 2` on the sample with `r ≥ 0`. For `B < 0` the ball is empty and the
complexity is `⊥`. -/
theorem empiricalRademacherComplexity_closedBall_le {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (B : ℝ) (x : Fin n → X) :
    empiricalRademacherComplexity (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w) x ≤
        ((B / n * √(∑ i, ‖RKHS.kernel H (x i) (x i)‖) : ℝ) : EReal) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ i, ‖RKHS.kernel H (x i) (x i)‖ ≤ r ^ 2) →
        empiricalRademacherComplexity (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w)
          x ≤ ((B * r / √n : ℝ) : EReal) := by
  rcases lt_or_ge B 0 with hB | hB
  · have : IsEmpty (closedBall (0 : H) B) := Set.isEmpty_coe_sort.2 (closedBall_eq_empty.2 hB)
    simp
  have hclass : (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w) =
      fun (h : closedBall (0 : H) B) (w : X) ↦ ⟪(h : H), RKHS.kerFun H w 1⟫ := by
    funext h w
    simp [RKHS.inner_kerFun]
  have hw (h : closedBall (0 : H) B) : ‖(h : H)‖ ≤ B := mem_closedBall_zero_iff.1 h.property
  have hker (u : X) : ‖RKHS.kerFun H u (1 : ℝ)‖ ≤ √‖RKHS.kernel H u u‖ := by
    rw [← RKHS.norm_kerFun_eq_sqrt_norm_kernel]
    exact ((RKHS.kerFun H u).le_opNorm 1).trans_eq (by rw [norm_one, mul_one])
  rw [hclass]
  refine ⟨(empiricalRademacherComplexity_inner_le _ hw _ x).trans
    (EReal.coe_le_coe_iff.2 ?_), fun r hr hK ↦
      empiricalRademacherComplexity_inner_le_of_norm_le _ hw _ x fun i ↦ (hker (x i)).trans
        (Real.sqrt_le_iff.2 ⟨hr, hK i⟩)⟩
  gcongr with i
  exact (pow_le_pow_left₀ (norm_nonneg _) (hker (x i)) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

end TauCeti
