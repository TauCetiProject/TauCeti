/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Consistency from an oracle inequality

A regularized learning rule trained on `n` points with regularization parameter `λₙ > 0`
typically satisfies an *oracle inequality*: for every comparison element `h` of its hypothesis
space, its expected excess risk is at most the excess risk `A h - ⨅ A` of `h` (the approximation
error), plus a regularization term `λₙ N h` and an estimation term `c / (λₙ n)`. For instance, the
expected hinge risk of the kernel support vector machine without offset is at most
`R(h) + λ ‖h‖² + 2 r² / (λ n)` for every `h` when `K(x, x) ≤ r²` (Shalev-Shwartz and Ben-David,
Cor. 15.7).

This file proves the limit argument that turns such an inequality into consistency: if
`λₙ → 0` and `n λₙ → ∞`, the expected risk tends to the least risk. Given `ε > 0`, one fixes
`h` whose approximation error is at most `ε / 2`; then the regularization and estimation terms,
which tend to `0` for this fixed `h`, are eventually at most `ε / 2`. The risks are valued in
`ℝ≥0∞`, the codomain of expected risks written as lower Lebesgue integrals.

## Main results

* `TauCeti.tendsto_of_eventually_le_add_tsub_iInf`: if `t ≤ e i` and, for every comparison
  element `h`, `e i` exceeds `t` by at most the approximation error of `h` plus an error term
  tending to `0`, then `e i → t`.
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

/-- **Consistency from an oracle inequality**, for general error terms. Let `e i ≥ t` (eventually
along `l`). Suppose that for every comparison element `h`, eventually along `l`, the excess of
`e i` over `t` is at most the approximation error `A h - ⨅ A` of `h` plus an error term `ρ h i`
that tends to `0` along `l` for this fixed `h`. Then `e i → t`.

The least value `⨅ A` may be `∞`; then every `A h` is `∞`, the truncated difference vanishes,
and the hypothesis reads `e i ≤ t`. -/
theorem tendsto_of_eventually_le_add_tsub_iInf {ι T : Type*} [Nonempty T] {l : Filter ι}
    {e : ι → ℝ≥0∞} {t : ℝ≥0∞} (A : T → ℝ≥0∞) {ρ : T → ι → ℝ≥0∞}
    (hρ : ∀ h, Tendsto (ρ h) l (𝓝 0)) (hle : ∀ᶠ i in l, t ≤ e i)
    (hup : ∀ h, ∀ᶠ i in l, e i ≤ t + (A h + ρ h i - ⨅ h', A h')) :
    Tendsto e l (𝓝 t) := by
  rcases eq_or_ne t ∞ with rfl | ht
  · exact tendsto_const_nhds.congr' (hle.mono fun i hi ↦ (top_le_iff.1 hi).symm)
  refine (ENNReal.tendsto_nhds ht).2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- A comparison element whose approximation error is at most `ε / 2`.
  obtain ⟨h, hh⟩ : ∃ h, A h ≤ (⨅ h', A h') + ε / 2 := by
    rcases eq_or_ne (⨅ h', A h') ∞ with htop | hfin
    · exact ⟨Classical.arbitrary T, by simp [htop]⟩
    · obtain ⟨h, hh⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hfin hε2.ne')
      exact ⟨h, hh.le⟩
  filter_upwards [hle, hup h, (hρ h).eventually (gt_mem_nhds hε2)] with i hlei hupi hρi
  refine ⟨tsub_le_self.trans hlei, hupi.trans ?_⟩
  gcongr
  rw [tsub_le_iff_left]
  calc A h + ρ h i ≤ ((⨅ h', A h') + ε / 2) + ε / 2 := add_le_add hh hρi.le
    _ = (⨅ h', A h') + ε := by rw [add_assoc, ENNReal.add_halves]

/-- **Consistency of a regularized learning rule.** Let `e n` be the expected risk of a learning
rule trained on `n` points with regularization parameter `λₙ`, and let `t` be the least risk,
with `t ≤ e n` for large `n`. Suppose that for every comparison element `h` and every `n ≥ 1`
with `λₙ > 0`, the risk `e n` exceeds `t` by at most the approximation error `A h - ⨅ A` of `h`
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
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_inv_atTop_zero.comp hnlam).const_mul c
    simpa using ENNReal.tendsto_ofReal ((hlam.mul_const (N h)).add hest)
  · filter_upwards [hnlam.eventually_gt_atTop 0] with n hpos
    have hn0 : (0 : ℝ) < n := lt_of_le_of_ne n.cast_nonneg fun h0 ↦ by simp [← h0] at hpos
    exact hup h n (by exact_mod_cast hn0) (pos_of_mul_pos_right hpos hn0.le)

end TauCeti
