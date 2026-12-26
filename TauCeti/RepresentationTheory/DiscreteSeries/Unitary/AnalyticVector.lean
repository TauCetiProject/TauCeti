/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coefficient maps vanishing on a filtration of analytic vectors

Let `ρ` be a `𝔤𝔩_n`-module on a complex vector space `M` with a seminorm of the additive group, and
`c` a coefficient map for `ρ` (`TauCeti.DiscreteSeries.IsCoeffMap`) on the unitary group `U(J)`.
Let `F s` be a family of subspaces of `M` such that every `Y` of `𝔲(J)` maps `F s` to `F (s + 1)`
with `‖ρ Y v‖ ≤ C_Y (s + 1) ‖v‖`, and let `‖c g v‖ ≤ D ‖v‖` for `v` in any `F s`. The vectors of
`F s` are then analytic for `c`: if `c g` vanishes on every `F s`, then so does `c (g * expU Y)` for
every `Y`.

The proof follows `t ↦ c (g * expU (t • Y)) v`, which vanishes at `0` and has derivative
`t ↦ c (g * expU (t • Y)) (ρ Y v)`. A barrier argument, by downward induction on `s`, bounds it on
`[0, 1]` by `exp (-m δ(t)) K_s(v)` for every `m`, where `δ(t) > 0` does not depend on `m`.

## Main results

* `TauCeti.DiscreteSeries.IsCoeffMap.apply_mul_expU_eq_zero`: if `c g` vanishes on every
  `F s`, then so does `c (g * expU Y)`.
* `TauCeti.DiscreteSeries.IsCoeffMap.apply_eq_zero_of_apply_one_eq_zero`: on `U(ε)`, if
  `c 1` vanishes on every `F s`, then `c g` vanishes on every `F s` for every `g`.

## Provenance

Adapted from `New.HCParam.IsKHighest.norm_coeffMap_expU_le` and
`New.HCParam.IsKHighest.coeffMap_eq_zero` in
`src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). The source
states it for the filtration of a `K`-highest vector, with its growth bound; here the filtration and
the growth bound are hypotheses, and the coefficient map takes values in a normed space.
-/

public section

open Real Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {M X : Type*} [SeminormedAddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {c : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X}

namespace IsCoeffMap

/-- The barrier `exp (-m δ(t)) * (exp (s + 1) * (|D| ‖v‖ + 1))` for `‖c (g * expU (t • Y)) v‖`,
with `δ(t) = exp (-e (G + 1) t)`. -/
private noncomputable abbrev barrier (G D : ℝ) (m s : ℕ) (v : M) (t : ℝ) : ℝ :=
  exp (m * -exp (-exp 1 * (G + 1) * t)) * (exp (s + 1) * (|D| * ‖v‖ + 1))

/-- The barrier bound: if `c g` vanishes on every `F s`, `Y` maps each `F s` to `F (s + 1)` with
`‖ρ Y v‖ ≤ G (s + 1) ‖v‖` and `‖c h v‖ ≤ D ‖v‖` for `v` in any `F s`, then
`‖c (g * expU (t • Y)) v‖` stays below the barrier on `[0, 1]` for every `m`. The proof is by
strong induction on `m - s`. -/
private theorem norm_apply_expU_le_barrier (hc : IsCoeffMap ρ c) {F : ℕ → Submodule ℂ M}
    {Y : Matrix.unitaryLieAlgebraOf J} {G D : ℝ} (hG : 0 ≤ G)
    (h_growth : ∀ s, ∀ v ∈ F s, ρ Y v ∈ F (s + 1) ∧ ‖ρ Y v‖ ≤ G * (s + 1) * ‖v‖)
    (h_bdd : ∀ g, ∀ s, ∀ v ∈ F s, ‖c g v‖ ≤ D * ‖v‖) {g : Matrix.unitaryGroupOf J}
    (hg : ∀ s, ∀ v ∈ F s, c g v = 0) (m s : ℕ) :
    ∀ v ∈ F s, ∀ t ∈ Icc (0 : ℝ) 1, ‖c (g * expU (t • Y)) v‖ ≤ barrier G D m s v t := by
  let δ (t : ℝ) : ℝ := exp (-exp 1 * (G + 1) * t)
  replace hc := isCoeffMap_iff.1 hc
  induction hk : m - s using Nat.strong_induction_on generalizing s with | _ k ih => ?_
  intro v hv
  obtain ⟨hYv_mem, hYv_le⟩ := h_growth s v hv
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (HasDerivAt.continuousOn fun t _ ↦ hc g Y v t)
    (fun t _ ↦ (hc g Y v t).hasDerivWithinAt)
    (by simp only [zero_smul, expU_zero, mul_one, hg s v hv, norm_zero]; positivity)
    (fun _ ↦ hasDerivAt_deriv_iff.2 (by fun_prop))
    fun t ⟨ht_nonneg, ht_lt⟩ h_touch ↦ ?_
  -- where the curve touches the barrier, `‖c h v‖ ≤ D ‖v‖` forces `s + 1 < m δ(t) ≤ m`
  have h_lt : (s + 1 : ℝ) < m * δ t := by
    have h_le := h_touch.ge
    grw [h_bdd _ s v hv, le_abs_self D, lt_add_one (_ * _)] at h_le
    simpa [← exp_add, field, δ] using h_le
  have hs : s < m := by
    have hδ : δ t ≤ 1 := by
      simp only [δ, neg_mul, exp_le_one_iff, Left.neg_nonpos_iff]; positivity
    rify
    nlinarith
  -- `‖ρ Y v‖ ≤ G (s + 1) ‖v‖`, and `s + 1` is below `m δ(t)`
  have h_deriv_lt : |D| * ‖ρ Y v‖ + 1 < (G + 1) * (m * δ t) * (|D| * ‖v‖ + 1) := by
    grw [hYv_le, ← h_lt, ← sub_nonneg]
    ring_nf
    positivity
  -- as `s < m`, the induction hypothesis bounds the derivative below that of the barrier
  calc _ ≤ barrier G D m (s + 1) (ρ Y v) t :=
        ih _ (by omega) (s + 1) rfl _ hYv_mem t ⟨ht_nonneg, ht_lt.le⟩
    _ < exp (m * -δ t) * (exp ((s + 1 : ℕ) + 1) *
        ((G + 1) * (m * δ t) * (|D| * ‖v‖ + 1))) := by
        simp only [barrier]
        gcongr
    _ = deriv (barrier G D m s v) t := by
        simp (disch := fun_prop) [δ, exp_add]
        ring

/-- **Coefficient maps vanish along a filtration of analytic vectors.** Let `c` be a coefficient
map for `ρ` with `‖c h v‖ ≤ D ‖v‖` for `v` in any `F s`, and let `Y ∈ 𝔲(J)` map each `F s` to
`F (s + 1)` with `‖ρ Y v‖ ≤ C (s + 1) ‖v‖`. If `c g` vanishes on every `F s`, then so
does `c (g * expU Y)`. -/
theorem apply_mul_expU_eq_zero (hc : IsCoeffMap ρ c) {F : ℕ → Submodule ℂ M}
    {Y : Matrix.unitaryLieAlgebraOf J} {C D : ℝ}
    (h_growth : ∀ s, ∀ v ∈ F s, ρ Y v ∈ F (s + 1) ∧ ‖ρ Y v‖ ≤ C * (s + 1) * ‖v‖)
    (h_bdd : ∀ g, ∀ s, ∀ v ∈ F s, ‖c g v‖ ≤ D * ‖v‖) {g : Matrix.unitaryGroupOf J}
    (hg : ∀ s, ∀ v ∈ F s, c g v = 0) (s : ℕ) (v : M) (hv : v ∈ F s) :
    c (g * expU Y) v = 0 := by
  have h_growth' (s : ℕ) (v : M) (hv : v ∈ F s) :
      ρ Y v ∈ F (s + 1) ∧ ‖ρ Y v‖ ≤ |C| * (s + 1) * ‖v‖ :=
    ⟨(h_growth s v hv).1, (h_growth s v hv).2.trans (by gcongr; exact le_abs_self C)⟩
  have h_bound (m : ℕ) := norm_apply_expU_le_barrier hc (abs_nonneg C) h_growth' h_bdd hg m s v hv
    1 (by simp)
  -- at `t = 1` the barriers tend to `0` as `m → ∞`, so the norm that they bound is `0`
  have h_lim : Filter.Tendsto (fun m : ℕ ↦ barrier |C| D m s v 1) Filter.atTop (nhds 0) := by
    simpa [mul_comm] using (Summable.mul_right _ (summable_exp_nat_mul_iff.2
      (neg_lt_zero.2 (exp_pos _)))).tendsto_atTop_zero
  simpa using norm_le_zero_iff.1 (ge_of_tendsto' h_lim h_bound)

/-- **Coefficient maps vanishing at `1` on a filtration of analytic vectors.** Let `c` be a
coefficient map for `ρ` on `U(ε)` with `‖c h v‖ ≤ D ‖v‖` for `v` in any `F s`, and let every
`Y ∈ 𝔲(ε)` map each `F s` to `F (s + 1)` with `‖ρ Y v‖ ≤ C_Y (s + 1) ‖v‖`. If `c 1` vanishes on
every `F s`, then so does every `c g`. -/
theorem apply_eq_zero_of_apply_one_eq_zero {ε : n → ℤˣ}
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    {c : Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε) → M →ₗ[ℂ] X}
    (hc : IsCoeffMap ρ c) {F : ℕ → Submodule ℂ M}
    (h_growth : ∀ Y : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε), ∃ C : ℝ,
      ∀ s, ∀ v ∈ F s, ρ Y v ∈ F (s + 1) ∧ ‖ρ Y v‖ ≤ C * (s + 1) * ‖v‖)
    {D : ℝ} (h_bdd : ∀ g, ∀ s, ∀ v ∈ F s, ‖c g v‖ ≤ D * ‖v‖) (h_one : ∀ s, ∀ v ∈ F s, c 1 v = 0)
    (g : Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε)) (s : ℕ) (v : M) (hv : v ∈ F s) :
    c g v = 0 := by
  obtain ⟨Y₁, Y₂, rfl⟩ := exists_eq_expU_mul_expU g
  obtain ⟨C₁, h₁⟩ := h_growth Y₁
  obtain ⟨C₂, h₂⟩ := h_growth Y₂
  have h_mid := hc.apply_mul_expU_eq_zero h₁ h_bdd h_one
  simpa using hc.apply_mul_expU_eq_zero h₂ h_bdd (g := 1 * expU Y₁) h_mid s v hv

end IsCoeffMap

end TauCeti.DiscreteSeries
