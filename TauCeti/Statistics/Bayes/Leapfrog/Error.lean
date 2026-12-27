/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.HamiltonianFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import TauCeti.Analysis.Optimization.LipschitzSmooth

/-!
# Error bounds for the leapfrog method

Let `U : E → ℝ` be a potential with `L`-Lipschitz gradient `g` and `m ≤ U`, and let `γ` solve
Hamilton's equations `q' = p`, `p' = -g q`. Let its energy be at most `m + V ^ 2 / 2`; since the
energy is conserved, this is a condition at time `0`, and the least such `V ≥ 0` is
`√(2 * (H (γ 0) - m))`. This file bounds the distance of `γ` from the leapfrog method, with explicit
constants. The space `E` need not be complete, and the step size `h` may be negative.

* One step has a position error of at most `L * V * |h| ^ 3 / 6`
  (`TauCeti.norm_fst_sub_leapfrogStep_le`) and, if `g` has an `M`-Lipschitz derivative, a momentum
  error of at most `(M * V ^ 2 + L * √L * V) * |h| ^ 3 / 12 + L ^ 2 * V * h ^ 4 / 12`
  (`TauCeti.norm_snd_sub_leapfrogStep_le`).
* After `n` steps, `√L` times the position error is at most
  `B = h ^ 2 / 12 * (3 * L * V + M * V ^ 2 / √L + L * √L * V * |h|) * (exp (√L * n * |h|) - 1)`
  (`TauCeti.sqrt_mul_norm_fst_sub_iterate_leapfrogStep_le`), and the momentum error is at most
  `√(1 + L * h ^ 2 / 4) * B` (`TauCeti.norm_snd_sub_iterate_leapfrogStep_le`). On a fixed time
  interval both are of order `h ^ 2`. The bound `B` is `TauCeti.leapfrogErrorBound`.
* The energy error after `n` steps is bounded in the same way
  (`TauCeti.abs_hamiltonian_iterate_leapfrogStep_sub_le`).

The bound on the energy bounds the momentum by `V` and the force by `√L * V` all along `γ`. The
local errors are then the errors of a Taylor expansion of the position and of the trapezoidal rule
for the momentum. For the global error, let `a` be `√L` times the position error, `b` the momentum
error, `θ = √L * |h|` and `s = √(1 + θ ^ 2 / 4)`. One step multiplies `max a (b / s)` by at most
`1 + θ ^ 2 / 2 + θ * s ≤ exp θ`, and adds the local error.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), (3.13), (3.14) and Theorem 3.1, for the orders of the errors,
  without constants.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {g : E → E}
  {L : ℝ≥0} {m : ℝ}

section Energy

omit [InnerProductSpace ℝ E] in
/-- **The energy bounds the momentum.** If the potential is at least `m`, then a state with energy
at most `m + V ^ 2 / 2` has a momentum of norm at most `V`. -/
theorem norm_snd_le_of_hamiltonian_le {z : E × E} {V : ℝ} (hm : m ≤ U z.1) (hV0 : 0 ≤ V)
    (hV : hamiltonian U z ≤ m + V ^ 2 / 2) : ‖z.2‖ ≤ V := by
  rw [hamiltonian_apply] at hV
  exact le_of_sq_le_sq (by linarith) hV0

/-- **The energy bounds the force.** If the gradient `g` of the potential is `L`-Lipschitz and the
potential is at least `m`, then in a state with energy at most `m + V ^ 2 / 2` the gradient has norm
at most `√L * V`. -/
theorem norm_apply_fst_le_of_hamiltonian_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hm : ∀ x, m ≤ U x) {z : E × E} {V : ℝ} (hV0 : 0 ≤ V)
    (hV : hamiltonian U z ≤ m + V ^ 2 / 2) : ‖g z.1‖ ≤ √L * V := by
  have h := (LipschitzSmoothWith.of_hasFDerivAt_innerSL hU hg).norm_fderiv_sq_le hm z.1
  rw [(hU z.1).fderiv, innerSL_apply_norm] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt L.coe_nonneg]
  rw [hamiltonian_apply] at hV
  refine h.trans ?_
  rw [mul_right_comm, mul_comm _ (L : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  linarith [sq_nonneg ‖z.2‖]

end Energy

section Local

variable {γ : ℝ → E × E} {V : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem hasDerivAt_fst_of_solution [NormedSpace ℝ E]
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
  simpa using (hγ t).hasFDerivAt.fst.hasDerivAt

omit [InnerProductSpace ℝ E] in
private theorem hasDerivAt_snd_of_solution [NormedSpace ℝ E]
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s).2) (-g (γ t).1) t := by
  simpa using (hγ t).hasFDerivAt.snd.hasDerivAt

/-- Along a solution of energy at most `m + V ^ 2 / 2` the position is `V`-Lipschitz in time. -/
private theorem lipschitzWith_fst_of_solution {V : ℝ≥0}
    (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q) (hm : ∀ x, m ≤ U x)
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV : hamiltonian U (γ 0) ≤ m + (V : ℝ) ^ 2 / 2) : LipschitzWith V fun t ↦ (γ t).1 := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_fst_of_solution hγ t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_fst_of_solution hγ t).deriv]
  exact norm_snd_le_of_hamiltonian_le (hm _) V.coe_nonneg
    ((hamiltonian_eq_of_hasDerivAt hγ (fun _ ↦ hU _) t).trans_le hV)

/-- **The local error of the position.** Let the gradient `g` of the potential `U ≥ m` be
`L`-Lipschitz. Along a solution of Hamilton's equations of energy at most `m + V ^ 2 / 2`, one
leapfrog step of size `h`, of either sign, has a position error of at most `L * V * |h| ^ 3 / 6`. -/
theorem norm_fst_sub_leapfrogStep_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hm : ∀ x, m ≤ U x)
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t) (hV0 : 0 ≤ V)
    (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) :
    ‖(γ h).1 - (leapfrogStep g h (γ 0)).1‖ ≤ L * V * |h| ^ 3 / 6 := by
  lift V to ℝ≥0 using hV0
  have hq (t : ℝ) : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := hasDerivAt_fst_of_solution hγ t
  have hp (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2) (-g (γ t).1) t := hasDerivAt_snd_of_solution hγ t
  have hqL := lipschitzWith_fst_of_solution hU hm hγ hV
  have hmem : (0 : ℝ) ∈ Icc (-|h|) |h| := by simp
  have key := norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith (fun r _ ↦ (hq r).hasDerivWithinAt)
    (fun r _ ↦ (hp r).hasDerivWithinAt) ((hg.comp hqL).neg.lipschitzOnWith (s := Icc (-|h|) |h|))
    hmem (abs_le.1 le_rfl)
  convert key using 2
  · simp only [leapfrogStep_apply, sub_zero]
    module
  · simp

/-- Along a solution of energy at most `m + V ^ 2 / 2` the second derivative of the momentum is
Lipschitz in time, if the gradient of the potential has an `M`-Lipschitz derivative. -/
private theorem lipschitzWith_deriv_deriv_snd_of_solution {g' : E → E →L[ℝ] E} {M V : ℝ≥0}
    (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV : hamiltonian U (γ 0) ≤ m + (V : ℝ) ^ 2 / 2) :
    LipschitzWith (M * V * V + L * (NNReal.sqrt L * V)) fun t ↦ -(g' (γ t).1) (γ t).2 := by
  have hp (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2) (-g (γ t).1) t := hasDerivAt_snd_of_solution hγ t
  have hqL := lipschitzWith_fst_of_solution hU hm hγ hV
  have hE (t : ℝ) : hamiltonian U (γ t) ≤ m + (V : ℝ) ^ 2 / 2 :=
    (hamiltonian_eq_of_hasDerivAt hγ (fun _ ↦ hU _) t).trans_le hV
  have hpL : LipschitzWith (NNReal.sqrt L * V) fun t ↦ (γ t).2 := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hp t).differentiableAt) fun t ↦ ?_
    rw [(hp t).deriv, nnNorm_neg, ← NNReal.coe_le_coe]
    simpa using norm_apply_fst_le_of_hamiltonian_le hU hg hm V.coe_nonneg (hE t)
  refine (LipschitzWith.of_dist_le_mul fun s t ↦ ?_).neg
  have h₁ : ‖g' (γ s).1 - g' (γ t).1‖ ≤ M * V * dist s t := by
    simpa [dist_eq_norm] using (hM.comp hqL).dist_le_mul s t
  have h₂ : ‖(γ s).2 - (γ t).2‖ ≤ √L * V * dist s t := by
    simpa [dist_eq_norm] using hpL.dist_le_mul s t
  have h₃ : ‖g' (γ t).1‖ ≤ L := (hg' _).le_of_lipschitz hg
  have h₄ : ‖(γ s).2‖ ≤ V := norm_snd_le_of_hamiltonian_le (hm _) V.coe_nonneg (hE s)
  calc dist (g' (γ s).1 (γ s).2) (g' (γ t).1 (γ t).2)
      = ‖(g' (γ s).1 - g' (γ t).1) (γ s).2 + g' (γ t).1 ((γ s).2 - (γ t).2)‖ := by
        rw [dist_eq_norm, map_sub]
        simp
    _ ≤ M * V * dist s t * V + L * (√L * V * dist s t) :=
        (norm_add_le _ _).trans <| add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
    _ = _ := by push_cast; ring

/-- **The local error of the momentum.** Let the gradient `g` of the potential `U ≥ m` be
`L`-Lipschitz, with an `M`-Lipschitz derivative `g'`. Along a solution of Hamilton's equations of
energy at most `m + V ^ 2 / 2`, one leapfrog step of size `h`, of either sign, has a momentum error
of at most `(M * V ^ 2 + L * √L * V) * |h| ^ 3 / 12 + L ^ 2 * V * h ^ 4 / 12`. -/
theorem norm_snd_sub_leapfrogStep_le {g' : E → E →L[ℝ] E} {M : ℝ≥0}
    (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) :
    ‖(γ h).2 - (leapfrogStep g h (γ 0)).2‖ ≤
      (M * V ^ 2 + L * √L * V) * |h| ^ 3 / 12 + L ^ 2 * V * h ^ 4 / 12 := by
  have hloc := norm_fst_sub_leapfrogStep_le hU hg hm hγ hV0 hV h
  lift V to ℝ≥0 using hV0
  have hq (t : ℝ) : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := hasDerivAt_fst_of_solution hγ t
  have hp (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2) (-g (γ t).1) t := hasDerivAt_snd_of_solution hγ t
  have hK := lipschitzWith_deriv_deriv_snd_of_solution hU hg hg' hM hm hγ hV
  have hmem : (0 : ℝ) ∈ Icc (-|h|) |h| := by simp
  have key := norm_sub_sub_half_smul_add_le_of_lipschitzOnWith
    (fun r _ ↦ (hp r).hasDerivWithinAt)
    (fun r _ ↦ (((hg' _).comp_hasDerivAt r (hq r)).neg).hasDerivWithinAt)
    (hK.lipschitzOnWith (s := Icc (-|h|) |h|)) hmem (abs_le.1 le_rfl)
  have hforce : ‖(h / 2) • (g (γ h).1 - g (leapfrogStep g h (γ 0)).1)‖ ≤
      L ^ 2 * V * h ^ 4 / 12 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    calc |h| / 2 * ‖g (γ h).1 - g (leapfrogStep g h (γ 0)).1‖
        ≤ |h| / 2 * (L * (L * V * |h| ^ 3 / 6)) := by
          gcongr
          exact (hg.norm_sub_le _ _).trans (by gcongr)
      _ = L ^ 2 * V * |h| ^ 4 / 12 := by ring
      _ = L ^ 2 * V * h ^ 4 / 12 := by rw [(by decide : Even 4).pow_abs]
  have hsplit : (γ h).2 - (leapfrogStep g h (γ 0)).2 =
      ((γ h).2 - (γ 0).2 - ((h - 0) / 2) • (-g (γ 0).1 + -g (γ h).1)) -
        (h / 2) • (g (γ h).1 - g (leapfrogStep g h (γ 0)).1) := by
    simp only [leapfrogStep_apply]
    module
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add (key.trans_eq ?_) hforce)
  push_cast
  rw [sub_zero]
  ring

end Local

section Global

/-- **Stability of the leapfrog step**, the position part: if `g` is `L`-Lipschitz, one step
increases the distance of the positions to at most `(1 + L * h ^ 2 / 2) * a + |h| * b`, where `a`
and `b` are the distances of the positions and of the momenta before it. -/
theorem norm_fst_leapfrogStep_sub_le (hg : LipschitzWith L g) (h : ℝ) (z w : E × E) :
    ‖(leapfrogStep g h z).1 - (leapfrogStep g h w).1‖ ≤
      (1 + L * h ^ 2 / 2) * ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖ := by
  have hsplit : (leapfrogStep g h z).1 - (leapfrogStep g h w).1 =
      (z.1 - w.1) + h • (z.2 - w.2) - (h ^ 2 / 2) • (g z.1 - g w.1) := by
    simp only [leapfrogStep_apply]
    module
  rw [hsplit]
  calc _ ≤ ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖ + h ^ 2 / 2 * (L * ‖z.1 - w.1‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact hg.norm_sub_le _ _
    _ = _ := by ring

/-- **Stability of the leapfrog step**, the momentum part: if `g` is `L`-Lipschitz, one step
increases the distance of the momenta to at most
`L * |h| * (1 + L * h ^ 2 / 4) * a + (1 + L * h ^ 2 / 2) * b`, where `a` and `b` are the distances
of the positions and of the momenta before it. -/
theorem norm_snd_leapfrogStep_sub_le (hg : LipschitzWith L g) (h : ℝ) (z w : E × E) :
    ‖(leapfrogStep g h z).2 - (leapfrogStep g h w).2‖ ≤
      L * |h| * (1 + L * h ^ 2 / 4) * ‖z.1 - w.1‖ + (1 + L * h ^ 2 / 2) * ‖z.2 - w.2‖ := by
  have hsplit : (leapfrogStep g h z).2 - (leapfrogStep g h w).2 =
      (z.2 - w.2) - ((h / 2) • (g z.1 - g w.1) +
        (h / 2) • (g (leapfrogStep g h z).1 - g (leapfrogStep g h w).1)) := by
    simp only [leapfrogStep_apply]
    module
  have hhalf : ‖h / 2‖ = |h| / 2 := by rw [Real.norm_eq_abs, abs_div, abs_two]
  rw [hsplit]
  calc _ ≤ ‖z.2 - w.2‖ + (|h| / 2 * (L * ‖z.1 - w.1‖) + |h| / 2 *
        (L * ((1 + L * h ^ 2 / 2) * ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖))) := by
        refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
        rw [norm_smul, norm_smul, hhalf]
        gcongr
        · exact hg.norm_sub_le _ _
        · exact (hg.norm_sub_le _ _).trans (by gcongr; exact norm_fst_leapfrogStep_sub_le hg h z w)
    _ = _ := by linear_combination L * ‖z.2 - w.2‖ / 2 * sq_abs h

/-- The bound of `TauCeti.sqrt_mul_norm_fst_sub_iterate_leapfrogStep_le` for the error of `n`
leapfrog steps of size `h`: `h ^ 2` times a factor that grows exponentially with the time `n * h`.
It is for a potential whose gradient is `L`-Lipschitz with an `M`-Lipschitz derivative, and for
trajectories of energy at most `V ^ 2 / 2` above a lower bound of the potential. -/
noncomputable def leapfrogErrorBound (L M V h : ℝ) (n : ℕ) : ℝ :=
  h ^ 2 / 12 * (3 * L * V + M * V ^ 2 / √L + L * √L * V * |h|) * (Real.exp (√L * n * |h|) - 1)

theorem leapfrogErrorBound_def (L M V h : ℝ) (n : ℕ) :
    leapfrogErrorBound L M V h n = h ^ 2 / 12 * (3 * L * V + M * V ^ 2 / √L + L * √L * V * |h|) *
      (Real.exp (√L * n * |h|) - 1) := (rfl)

/-- Without steps there is no error. -/
@[simp]
theorem leapfrogErrorBound_zero_right (L M V h : ℝ) : leapfrogErrorBound L M V h 0 = 0 := by
  simp [leapfrogErrorBound_def]

/-- The error bound is nonnegative. No sign of `L` is needed, since for `L ≤ 0` the bound is `0`. -/
theorem leapfrogErrorBound_nonneg {M V : ℝ} (L : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V) (h : ℝ) (n : ℕ) :
    0 ≤ leapfrogErrorBound L M V h n := by
  rw [leapfrogErrorBound_def]
  rcases le_total L 0 with hL | hL
  · simp [Real.sqrt_eq_zero_of_nonpos hL]
  · have : 0 ≤ Real.exp (√L * n * |h|) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    positivity

/-- The growth factor of one step is at most `exp θ`. -/
private theorem one_add_sq_div_two_add_mul_sqrt_le_exp {θ : ℝ} (hθ : 0 ≤ θ) :
    1 + θ ^ 2 / 2 + θ * √(1 + θ ^ 2 / 4) ≤ Real.exp θ := by
  have hs : √(1 + θ ^ 2 / 4) ≤ 1 + θ ^ 2 / 8 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (θ ^ 2)]⟩
  have he := Real.sum_le_exp_of_nonneg hθ 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_left hs hθ, pow_nonneg hθ 3]

/-- The error bound absorbs one more step: with `θ = √L * |h|`, `s = √(1 + θ ^ 2 / 4)` and a local
error of `T`, `(1 + θ ^ 2 / 2 + θ * s) * B n + T ≤ B (n + 1)`. -/
private theorem mul_leapfrogErrorBound_add_le {L M V : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hLM : L = 0 → M = 0) (h : ℝ) (n : ℕ) :
    (1 + (√L * |h|) ^ 2 / 2 + √L * |h| * √(1 + (√L * |h|) ^ 2 / 4)) * leapfrogErrorBound L M V h n +
      |h| ^ 3 / 12 * (3 * L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|) ≤
        leapfrogErrorBound L M V h (n + 1) := by
  set θ := √L * |h| with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set D := h ^ 2 / 12 * (3 * L * V + M * V ^ 2 / √L + L * √L * V * |h|) with hD
  have hD0 : 0 ≤ D := by positivity
  have hT : |h| ^ 3 / 12 * (3 * L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|) = D * θ := by
    have h₁ : M * V ^ 2 / √L * √L = M * V ^ 2 := by
      rcases hL.eq_or_lt with h0 | h0
      · simp [hLM h0.symm]
      · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 h0).ne'
    have h₂ : √L * √L = L := Real.mul_self_sqrt hL
    rw [hD, hθ, ← sq_abs h]
    linear_combination (-(|h| ^ 3 / 12)) * h₁ - |h| ^ 4 * L * V / 12 * h₂
  have hB (k : ℕ) : leapfrogErrorBound L M V h k = D * (Real.exp (k * θ) - 1) := by
    rw [leapfrogErrorBound_def, ← hD, hθ]
    ring_nf
  set ρ := 1 + θ ^ 2 / 2 + θ * √(1 + θ ^ 2 / 4)
  have hρ : ρ ≤ Real.exp θ := one_add_sq_div_two_add_mul_sqrt_le_exp hθ0
  have hρ1 : 1 + θ ≤ ρ := by
    have : (1 : ℝ) ≤ √(1 + θ ^ 2 / 4) := Real.one_le_sqrt.2 (by linarith [sq_nonneg θ])
    simp only [ρ]
    nlinarith [sq_nonneg θ, mul_le_mul_of_nonneg_left this hθ0]
  rw [hT, hB, hB, Nat.cast_succ, add_one_mul, Real.exp_add]
  have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos (n * θ)).le
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add this hρ1) hD0]

/-- One step in numbers: if the position error `a` and the momentum error `b` satisfy `√L * a ≤ B`
and `b ≤ s * B`, where `θ = √L * |h|` and `s = √(1 + θ ^ 2 / 4)`, then after one more step, with the
local errors added, the same holds with `(1 + θ ^ 2 / 2 + θ * s) * B + T` in place of `B`. -/
private theorem leapfrogStep_error_le_aux {L M V a b B θ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (h : ℝ) (hθ : θ = √L * |h|) (ha : √L * a ≤ B) (hb : b ≤ √(1 + θ ^ 2 / 4) * B) :
    √L * (L * V * |h| ^ 3 / 6 + ((1 + L * h ^ 2 / 2) * a + |h| * b)) ≤
        (1 + θ ^ 2 / 2 + θ * √(1 + θ ^ 2 / 4)) * B +
          |h| ^ 3 / 12 * (3 * L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|) ∧
      ((M * V ^ 2 + L * √L * V) * |h| ^ 3 / 12 + L ^ 2 * V * h ^ 4 / 12) +
          (L * |h| * (1 + L * h ^ 2 / 4) * a + (1 + L * h ^ 2 / 2) * b) ≤
        √(1 + θ ^ 2 / 4) * ((1 + θ ^ 2 / 2 + θ * √(1 + θ ^ 2 / 4)) * B +
          |h| ^ 3 / 12 * (3 * L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|)) := by
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hsq : √L * √L = L := Real.mul_self_sqrt hL
  have hθsq : L * h ^ 2 = θ ^ 2 := by rw [hθ, mul_pow, sq_abs, Real.sq_sqrt hL]
  have hθs : L * h ^ 2 / 4 = θ ^ 2 / 4 := by rw [hθsq]
  rw [hθs]
  set s := √(1 + θ ^ 2 / 4)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [sq_nonneg θ])
  have hs2 : s ^ 2 = 1 + θ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  set T := |h| ^ 3 / 12 * (3 * L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|) with hT
  have hT0 : 0 ≤ T := by positivity
  constructor
  · calc _ = √L * (L * V * |h| ^ 3 / 6) + (1 + θ ^ 2 / 2) * (√L * a) + θ * b := by
          rw [hθsq, hθ]; ring
      _ ≤ T + (1 + θ ^ 2 / 2) * B + θ * (s * B) := by
          gcongr
          have : 0 ≤ |h| ^ 3 / 12 * (L * √L * V + M * V ^ 2 + L ^ 2 * V * |h|) := by positivity
          linear_combination this
      _ = _ := by ring
  · calc _ = ((M * V ^ 2 + L * √L * V) * |h| ^ 3 / 12 + L ^ 2 * V * h ^ 4 / 12) +
            (θ * s ^ 2 * (√L * a) + (1 + θ ^ 2 / 2) * b) := by
          rw [hθsq, hs2, hθ]
          linear_combination (-(|h| * (1 + (√L * |h|) ^ 2 / 4) * a)) * hsq
      _ ≤ s * T + (θ * s ^ 2 * B + (1 + θ ^ 2 / 2) * (s * B)) := by
          gcongr
          refine le_trans ?_ (le_mul_of_one_le_left hT0 hs1)
          have : 0 ≤ |h| ^ 3 / 12 * (2 * L * √L * V) := by positivity
          have h4 : h ^ 4 = |h| ^ 4 := ((by decide : Even 4).pow_abs h).symm
          rw [h4, hT]
          linear_combination this
      _ = _ := by ring

section Trajectory

variable {γ : ℝ → E × E} {V : ℝ} {g' : E → E →L[ℝ] E} {M : ℝ≥0}

/-- The global error bounds, when `M = 0` in the degenerate case `L = 0`. -/
private theorem iterate_leapfrogStep_error_le_aux (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (hLM : (L : ℝ) = 0 → (M : ℝ) = 0)
    (h : ℝ) (n : ℕ) :
    √L * ‖(γ (n * h)).1 - ((leapfrogStep g h)^[n] (γ 0)).1‖ ≤ leapfrogErrorBound L M V h n ∧
      ‖(γ (n * h)).2 - ((leapfrogStep g h)^[n] (γ 0)).2‖ ≤
        √(1 + L * h ^ 2 / 4) * leapfrogErrorBound L M V h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set w := (leapfrogStep g h)^[n] (γ 0)
    set z := γ (n * h) with hz
    obtain ⟨ha, hb⟩ := ih
    have hrec := mul_leapfrogErrorBound_add_le L.coe_nonneg M.coe_nonneg hV0 hLM h n
    have hθs : L * h ^ 2 / 4 = (√L * |h|) ^ 2 / 4 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt L.coe_nonneg]
    rw [hθs] at hb ⊢
    obtain ⟨h₁, h₂⟩ :=
      leapfrogStep_error_le_aux L.coe_nonneg M.coe_nonneg hV0 h rfl ha hb
    -- The solution, started again at the time `n * h`, has the same energy.
    have hγ' (t : ℝ) : HasDerivAt (fun r ↦ γ (n * h + r))
        (separableHamiltonianField g (γ (n * h + t))) t := by
      simpa [Function.comp_def] using (hγ _).scomp t ((hasDerivAt_id' t).const_add (n * h))
    have hV' : hamiltonian U (γ (n * h + 0)) ≤ m + V ^ 2 / 2 :=
      (hamiltonian_eq_of_hasDerivAt hγ (fun _ ↦ hU _) _).trans_le hV
    have hl₁ := norm_fst_sub_leapfrogStep_le hU hg hm hγ' hV0 hV' h
    have hl₂ := norm_snd_sub_leapfrogStep_le hU hg hg' hM hm hγ' hV0 hV' h
    have hs₁ := norm_fst_leapfrogStep_sub_le hg h z w
    have hs₂ := norm_snd_leapfrogStep_sub_le hg h z w
    simp only [add_zero, ← hz] at hl₁ hl₂
    have hnode : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
    rw [hnode]
    refine ⟨le_trans ?_ hrec, le_trans ?_ (mul_le_mul_of_nonneg_left hrec (by positivity))⟩
    · refine le_trans ?_ h₁
      gcongr
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hl₁ hs₁)
    · exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hl₂ hs₂)).trans h₂

/-- If the gradient is constant, then `M = 0` is admissible. -/
private theorem iterate_leapfrogStep_error_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    √L * ‖(γ (n * h)).1 - ((leapfrogStep g h)^[n] (γ 0)).1‖ ≤ leapfrogErrorBound L M V h n ∧
      ‖(γ (n * h)).2 - ((leapfrogStep g h)^[n] (γ 0)).2‖ ≤
        √(1 + L * h ^ 2 / 4) * leapfrogErrorBound L M V h n := by
  rcases eq_or_ne L 0 with rfl | hL
  · have h0 (q : E) : g' q = 0 := by
      simpa using (hg' q).le_of_lipschitz hg
    have hM0 : LipschitzWith 0 g' := by
      rw [funext h0]
      exact LipschitzWith.const 0
    have := iterate_leapfrogStep_error_le_aux hU hg hg' hM0 hm hγ hV0 hV (by simp) h n
    simpa [leapfrogErrorBound_def] using this
  · exact iterate_leapfrogStep_error_le_aux hU hg hg' hM hm hγ hV0 hV
      (fun h0 ↦ absurd (NNReal.coe_eq_zero.1 h0) hL) h n

/-- **The global error of the position.** Let the gradient `g` of the potential `U ≥ m` be
`L`-Lipschitz, with an `M`-Lipschitz derivative. Along a solution of Hamilton's equations of energy
at most `m + V ^ 2 / 2`, `√L` times the position error of `n` leapfrog steps of size `h` is at most
`TauCeti.leapfrogErrorBound L M V h n`, which for a bounded time `n * |h|` is of order `h ^ 2`. -/
theorem sqrt_mul_norm_fst_sub_iterate_leapfrogStep_le
    (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    √L * ‖(γ (n * h)).1 - ((leapfrogStep g h)^[n] (γ 0)).1‖ ≤ leapfrogErrorBound L M V h n :=
  (iterate_leapfrogStep_error_le hU hg hg' hM hm hγ hV0 hV h n).1

/-- **The global error of the momentum.** Under the hypotheses of
`TauCeti.sqrt_mul_norm_fst_sub_iterate_leapfrogStep_le`, the momentum error of `n` leapfrog steps of
size `h` is at most `√(1 + L * h ^ 2 / 4) * TauCeti.leapfrogErrorBound L M V h n`. -/
theorem norm_snd_sub_iterate_leapfrogStep_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    ‖(γ (n * h)).2 - ((leapfrogStep g h)^[n] (γ 0)).2‖ ≤
      √(1 + L * h ^ 2 / 4) * leapfrogErrorBound L M V h n :=
  (iterate_leapfrogStep_error_le hU hg hg' hM hm hγ hV0 hV h n).2

/-- **The energy is locally Lipschitz.** If the gradient of the potential `U ≥ m` is `L`-Lipschitz
and the state `z` has energy at most `m + V ^ 2 / 2`, where `0 ≤ V`, then the energy of a state `w`
differs from that of `z` by at most `V * (a + b) + (a ^ 2 + b ^ 2) / 2`, where `a` is `√L` times the
distance of the positions and `b` the distance of the momenta. -/
theorem abs_hamiltonian_sub_hamiltonian_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hm : ∀ x, m ≤ U x) (hV0 : 0 ≤ V) {z w : E × E}
    (hV : hamiltonian U z ≤ m + V ^ 2 / 2) :
    |hamiltonian U w - hamiltonian U z| ≤ V * (√L * ‖w.1 - z.1‖ + ‖w.2 - z.2‖) +
      ((√L * ‖w.1 - z.1‖) ^ 2 + ‖w.2 - z.2‖ ^ 2) / 2 := by
  have h₁ := (LipschitzSmoothWith.of_hasFDerivAt_innerSL hU hg).fderiv_norm_le z.1 w.1
  rw [(hU z.1).fderiv, innerSL_apply_apply, Real.norm_eq_abs, dist_comm, dist_eq_norm] at h₁
  have h₂ : |⟪g z.1, w.1 - z.1⟫_ℝ| ≤ √L * V * ‖w.1 - z.1‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by gcongr; exact norm_apply_fst_le_of_hamiltonian_le hU hg hm hV0 hV)
  have h₃ : |⟪z.2, w.2 - z.2⟫_ℝ| ≤ V * ‖w.2 - z.2‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by gcongr; exact norm_snd_le_of_hamiltonian_le (hm _) hV0 hV)
  have h₄ : ‖w.2‖ ^ 2 = ‖z.2‖ ^ 2 + 2 * ⟪z.2, w.2 - z.2⟫_ℝ + ‖w.2 - z.2‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h₅ : (√L * ‖w.1 - z.1‖) ^ 2 = L * ‖w.1 - z.1‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt L.coe_nonneg]
  rw [hamiltonian_apply, hamiltonian_apply, h₄, h₅]
  rw [abs_le] at *
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, sq_nonneg ‖w.2 - z.2‖]

/-- **The global error of the energy.** Under the hypotheses of
`TauCeti.sqrt_mul_norm_fst_sub_iterate_leapfrogStep_le`, `n` leapfrog steps of size `h` change the
energy by at most `V * (1 + s) * B + (1 + s ^ 2) * B ^ 2 / 2`, where
`s = √(1 + L * h ^ 2 / 4)` and `B = TauCeti.leapfrogErrorBound L M V h n`. -/
theorem abs_hamiltonian_iterate_leapfrogStep_sub_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV0 : 0 ≤ V) (hV : hamiltonian U (γ 0) ≤ m + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    |hamiltonian U ((leapfrogStep g h)^[n] (γ 0)) - hamiltonian U (γ 0)| ≤
      V * (1 + √(1 + L * h ^ 2 / 4)) * leapfrogErrorBound L M V h n +
        (1 + √(1 + L * h ^ 2 / 4) ^ 2) * leapfrogErrorBound L M V h n ^ 2 / 2 := by
  obtain ⟨ha, hb⟩ := iterate_leapfrogStep_error_le hU hg hg' hM hm hγ hV0 hV h n
  rw [norm_sub_rev] at ha hb
  have hE := hamiltonian_eq_of_hasDerivAt hγ (fun _ ↦ hU _) (n * h)
  rw [← hE]
  refine (abs_hamiltonian_sub_hamiltonian_le hU hg hm hV0 (hE.trans_le hV)).trans ?_
  calc _ ≤ V * (leapfrogErrorBound L M V h n +
        √(1 + L * h ^ 2 / 4) * leapfrogErrorBound L M V h n) +
        (leapfrogErrorBound L M V h n ^ 2 +
          (√(1 + L * h ^ 2 / 4) * leapfrogErrorBound L M V h n) ^ 2) / 2 := by gcongr
    _ = _ := by ring

end Trajectory

end Global

end TauCeti
