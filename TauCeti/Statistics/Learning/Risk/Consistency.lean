/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.ENNReal

/-!
# Consistency from an oracle inequality

A regularized learning rule trained on `n` points with regularization parameter `λₙ > 0`
typically satisfies an *oracle inequality*: for every comparison element `h` of its hypothesis
space, its expected risk `e n` and the least risk `t` satisfy
`e n ≤ t + ((A h + ENNReal.ofReal (λₙ N h + c / (λₙ n))) - ⨅ A)`. When `⨅ A` is finite, this
says that the excess risk is at most the approximation error `A h - ⨅ A` of `h`, plus a
regularization term `λₙ N h` and an estimation term `c / (λₙ n)`. For instance, the
expected hinge risk of the kernel support vector machine without offset is at most
`R(h) + λ ‖h‖² + 2 r² / (λ n)` for every `h` when `K(x, x) ≤ r²` (Shalev-Shwartz and Ben-David,
Cor. 15.7).

This file proves the limit argument that turns such an inequality into consistency: if
`λₙ → 0` and `n λₙ → ∞`, the expected risk tends to the least risk. Given `ε > 0`, one fixes
`h` whose approximation error is at most `ε / 2`; then the regularization and estimation terms,
which tend to `0` for this fixed `h`, are eventually at most `ε / 2`. The risks are valued in
`ℝ≥0∞`, the codomain of expected risks written as lower Lebesgue integrals. The argument for
general error terms is `TauCeti.tendsto_of_eventually_le_add_tsub_iInf`, in
`TauCeti.Topology.Instances.ENNReal`.

## Main results

* `TauCeti.tendsto_of_le_add_ofReal_tsub_iInf`: the case of a regularized rule, whose error
  terms are `λₙ N h + c / (λₙ n)` with `λₙ → 0` and `n λₙ → ∞`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, Cor. 13.8, p. 179, and Cor. 15.7, p. 208, for oracle inequalities of this shape.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TauCeti

/-- **Consistency of a regularized learning rule.** Let `e n` be the expected risk of a learning
rule trained on `n` points with regularization parameter `λₙ`, and let `t` be the least risk,
with `t ≤ e n` for large `n`. Suppose that for every comparison element `h` and every `n ≥ 1`
with `λₙ > 0`, `e n ≤ t + ((A h + ENNReal.ofReal (λₙ N h + c / (λₙ n))) - ⨅ A)`; when `⨅ A` is
finite, this says that `e n` exceeds `t` by at most the approximation error `A h - ⨅ A` of `h`
plus the regularization and estimation terms `λₙ N h + c / (λₙ n)`. If `λₙ → 0` and
`n λₙ → ∞`, then `e n → t`. -/
theorem tendsto_of_le_add_ofReal_tsub_iInf {T : Type*} [Nonempty T] {e : ℕ → ℝ≥0∞}
    {t : ℝ≥0∞} (A : T → ℝ≥0∞) (N : T → ℝ) (c : ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 0)) (hnlam : Tendsto (fun n : ℕ ↦ n * lam n) atTop atTop)
    (hle : ∀ᶠ n in atTop, t ≤ e n)
    (hup : ∀ h n, 0 < n → 0 < lam n →
      e n ≤ t + (A h + ENNReal.ofReal (lam n * N h + c / (lam n * n)) - ⨅ h', A h')) :
    Tendsto e atTop (𝓝 t) := by
  refine tendsto_of_eventually_le_add_tsub_iInf A
    (ρ := fun h n ↦ ENNReal.ofReal (lam n * N h + c / (lam n * n))) (fun h ↦ ?_) hle fun h ↦ ?_
  · -- For a fixed `h`, the regularization and estimation terms tend to `0`.
    have hest : Tendsto (fun n : ℕ ↦ c / (lam n * n)) atTop (𝓝 0) := by
      simpa only [mul_comm] using hnlam.const_div_atTop c
    simpa using ENNReal.tendsto_ofReal ((hlam.mul_const (N h)).add hest)
  · filter_upwards [eventually_gt_atTop 0, hnlam.eventually_gt_atTop 0] with n hn hpos
    exact hup h n hn (pos_of_mul_pos_right hpos n.cast_nonneg)

end TauCeti
