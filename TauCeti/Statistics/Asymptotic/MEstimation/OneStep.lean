/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One-step estimators

Let `Ψ` be a random estimating function and `θ₀` the parameter. The one-step estimator takes one
Newton step from a preliminary estimator `θ'`: it is `θ' - V'⁻¹ Ψ(θ')`, where `V'` estimates the
derivative `V` of `Ψ` at `θ₀`. It avoids solving the equation `Ψ(θ) = 0`.

Let `r` be the rate, `√n` in the classical case. Suppose that the errors `r (θ' - θ₀)` and the
values `r Ψ(θ₀)` are bounded in probability, that `V' → V` in probability with `V` invertible, and
that `r (Ψ(θ') - Ψ(θ₀)) - V (r (θ' - θ₀)) → 0` in probability. Then the one-step estimator is
asymptotically linear:

`r (θ' - V'⁻¹ Ψ(θ') - θ₀) + V⁻¹ (r Ψ(θ₀)) → 0` in probability.

The expansion at `θ'` follows from an expansion that is uniform on the balls of radius `C / r`
around `θ₀`. If `θ'` takes its values in the grid `r⁻¹ ℤ^κ`, an expansion along every deterministic
sequence `θ₀ + r⁻¹ h` with bounded `h` suffices, because each ball contains a bounded number of grid
points.

The index set, the filter and the finite measure spaces are arbitrary, and no measurability is
assumed. The parameter space is a Banach space, except for the grid. The estimate `V'` is any
continuous linear map, with `V'⁻¹ = 0` by convention if `V'` is not invertible.

## Main results

* `TauCeti.oneStep_asymptotically_linear_of_expansion`: the case of an expansion at the preliminary
  estimator.
* `TauCeti.oneStep_asymptotically_linear`: the case of a uniform expansion on balls.
* `TauCeti.oneStep_asymptotically_linear_of_discretized`: the case of a preliminary estimator with
  values in a grid.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.7:
  Theorem 5.45, p. 72, and Theorem 5.48, p. 73.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {r : ι → ℝ}

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : ∀ i, Ω i → E → F} {θ₀ : E} {V : E ≃L[ℝ] F}
  {θtilde : ∀ i, Ω i → E} {Vhat : ∀ i, Ω i → E →L[ℝ] F}

/-- **One-step estimators.** Let `r (θ' - θ₀)` and `r Ψ(θ₀)` be bounded in probability, let `V' → V`
in probability with `V` invertible, and let `r (Ψ(θ') - Ψ(θ₀)) - V (r (θ' - θ₀)) → 0` in
probability. Then the one-step estimator `θ' - V'⁻¹ Ψ(θ')` satisfies
`r (θ' - V'⁻¹ Ψ(θ') - θ₀) + V⁻¹ (r Ψ(θ₀)) → 0` in probability. -/
theorem oneStep_asymptotically_linear_of_expansion
    (hexp : TendstoInProbability μ (fun i ω ↦
      r i • (Ψ i ω (θtilde i ω) - Ψ i ω θ₀) - V (r i • (θtilde i ω - θ₀))) l 0)
    (htight : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • (θtilde i ω - θ₀)) l)
    (hVhat : TendstoInProbability μ Vhat l (V : E →L[ℝ] F))
    (htightΨ : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • Ψ i ω θ₀) l) :
    TendstoInProbability μ (fun i ω ↦
      r i • (θtilde i ω - (Vhat i ω).inverse (Ψ i ω (θtilde i ω)) - θ₀) +
        V.symm (r i • Ψ i ω θ₀)) l 0 := by
  -- By continuity of inversion, `V'⁻¹ → V⁻¹`, hence `1 - V'⁻¹ V → 0` and `V⁻¹ - V'⁻¹ → 0`.
  have hinv : TendstoInProbability μ (fun i ω ↦ (Vhat i ω).inverse) l (V.symm : F →L[ℝ] E) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hVhat.continuousAt_comp (contDiffAt_map_inverse (n := 0) V).continuousAt
  have h₁ := hinv.continuousAt_comp (g := fun T : F →L[ℝ] E ↦ .id ℝ E - T ∘L (V : E →L[ℝ] F))
    (by fun_prop)
  have h₂ := hinv.continuousAt_comp (g := fun T : F →L[ℝ] E ↦ (V.symm : F →L[ℝ] E) - T)
    (by fun_prop)
  rw [ContinuousLinearEquiv.coe_symm_comp_coe, sub_self] at h₁
  rw [sub_self] at h₂
  have h₃ := (hinv.prodMk hexp).continuousAt_comp (g := fun p : (F →L[ℝ] E) × F ↦ -(p.1 p.2))
    (by fun_prop)
  have h := ((h₁.clm_apply_of_isBoundedInProbabilityAlong htight).add
    (h₂.clm_apply_of_isBoundedInProbabilityAlong htightΨ)).add h₃
  simp only [map_zero, neg_zero, add_zero] at h
  convert h using 3 with i ω
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, map_sub, map_smul]
  module

/-- **One-step estimators** (van der Vaart, Theorem 5.45). Let the expansion
`r (Ψ(θ) - Ψ(θ₀)) - V (r (θ - θ₀)) → 0` hold in probability, uniformly on the ball of radius `C / r`
around `θ₀` for every `C > 0`. If `r (θ' - θ₀)` and `r Ψ(θ₀)` are bounded in probability and
`V' → V` in probability with `V` invertible, then the one-step estimator `θ' - V'⁻¹ Ψ(θ')` satisfies
`r (θ' - V'⁻¹ Ψ(θ') - θ₀) + V⁻¹ (r Ψ(θ₀)) → 0` in probability. -/
theorem oneStep_asymptotically_linear (hr : ∀ᶠ i in l, 0 ≤ r i)
    (hunif : ∀ C > 0, TendstoInProbability μ (fun i ω ↦ ⨆ θ : closedBall θ₀ (C / r i),
      ‖r i • (Ψ i ω θ - Ψ i ω θ₀) - V (r i • ((θ : E) - θ₀))‖) l 0)
    (hbdd : ∀ C > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, BddAbove (range fun θ : closedBall θ₀ (C / r i) ↦
      ‖r i • (Ψ i ω θ - Ψ i ω θ₀) - V (r i • ((θ : E) - θ₀))‖))
    (htight : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • (θtilde i ω - θ₀)) l)
    (hVhat : TendstoInProbability μ Vhat l (V : E →L[ℝ] F))
    (htightΨ : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • Ψ i ω θ₀) l) :
    TendstoInProbability μ (fun i ω ↦
      r i • (θtilde i ω - (Vhat i ω).inverse (Ψ i ω (θtilde i ω)) - θ₀) +
        V.symm (r i • Ψ i ω θ₀)) l 0 := by
  refine oneStep_asymptotically_linear_of_expansion ?_ htight hVhat htightΨ
  refine htight.tendstoInProbability_of_tendsto_measure_norm_le fun ε hε C hC ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 (hunif C hC) ε hε) (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hr, hbdd C hC] with i hi hb
  refine measure_mono_ae (hb.mono fun ω hω ⟨hC', hε'⟩ ↦ ?_)
  rcases hi.eq_or_lt with hi | hi
  · simp only [← hi, zero_smul, map_zero, sub_zero, dist_self] at hε'
    exact absurd hε' hε.not_ge
  -- On the event `r ‖θ' - θ₀‖ ≤ C` the estimator `θ'` lies in the ball of radius `C / r`.
  have hmem : θtilde i ω ∈ closedBall θ₀ (C / r i) := by
    rwa [mem_closedBall_iff_norm, le_div_iff₀' hi, ← norm_smul_of_nonneg hi.le]
  rw [dist_zero_right] at hε'
  rw [mem_ofPred, dist_zero_right]
  exact (hε'.trans (le_ciSup hω ⟨_, hmem⟩)).trans (le_abs_self _)

end Banach

section Grid

variable {κ F : Type*} [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ψ : ∀ i, Ω i → EuclideanSpace ℝ κ → F} {θ₀ : EuclideanSpace ℝ κ}
  {V : EuclideanSpace ℝ κ ≃L[ℝ] F} {θtilde : ∀ i, Ω i → EuclideanSpace ℝ κ}
  {Vhat : ∀ i, Ω i → EuclideanSpace ℝ κ →L[ℝ] F}

/-- The point `m - {a}` of `ℝ^κ`, where `m` is an integer vector and `{a}` is the vector of the
fractional parts of the coordinates of `a`. -/
private noncomputable def gridPoint (a : EuclideanSpace ℝ κ) (m : κ → ℤ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ (m j : ℝ) - Int.fract (a j)

/-- For fixed `m`, the points `gridPoint a m` are bounded uniformly in `a`. -/
private theorem norm_gridPoint_le (a : EuclideanSpace ℝ κ) (m : κ → ℤ) :
    ‖gridPoint a m‖ ≤ √(∑ j, (|(m j : ℝ)| + 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  gcongr
  refine (norm_sub_le _ _).trans ?_
  gcongr
  · exact le_rfl
  · rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

/-- If the coordinates of `a + x` are integers and `‖x‖ ≤ C`, then `x = gridPoint a m` for one of
the finitely many integer vectors `m` with coordinates between `-(⌈C⌉ + 1)` and `⌈C⌉ + 1`. -/
private theorem exists_gridPoint_eq [DecidableEq κ] {a x : EuclideanSpace ℝ κ} {C : ℝ}
    (hx : ‖x‖ ≤ C) (hint : ∀ j, ∃ z : ℤ, a j + x j = z) :
    ∃ m ∈ Fintype.piFinset fun _ : κ ↦ Finset.Icc (-(⌈C⌉ + 1)) (⌈C⌉ + 1), gridPoint a m = x := by
  choose z hz using hint
  have hm (j : κ) : ((z j - ⌊a j⌋ : ℤ) : ℝ) - Int.fract (a j) = x j := by
    rw [Int.cast_sub, ← hz, Int.fract]
    ring
  refine ⟨fun j ↦ z j - ⌊a j⌋, Fintype.mem_piFinset.2 fun j ↦ ?_, PiLp.ext hm⟩
  have hxj := abs_le.1 ((PiLp.norm_apply_le x j).trans hx)
  have h0 := Int.fract_nonneg (a j)
  have h1 := Int.fract_lt_one (a j)
  have hC := Int.le_ceil C
  rw [Finset.mem_Icc]
  have hj := hm j
  push_cast at hj
  constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith

/-- **One-step estimators from a discretized preliminary estimator** (van der Vaart, Theorem 5.48).
Let `θ'` take values in the grid `r⁻¹ ℤ^κ`, and let the expansion
`r (Ψ(θ₀ + r⁻¹ h) - Ψ(θ₀)) - V h → 0` hold in probability along every deterministic bounded `h`. If
`r (θ' - θ₀)` and `r Ψ(θ₀)` are bounded in probability and `V' → V` in probability with `V`
invertible, then the one-step estimator `θ' - V'⁻¹ Ψ(θ')` satisfies
`r (θ' - V'⁻¹ Ψ(θ') - θ₀) + V⁻¹ (r Ψ(θ₀)) → 0` in probability. -/
theorem oneStep_asymptotically_linear_of_discretized
    (hdet : ∀ h : ι → EuclideanSpace ℝ κ, (∃ C, ∀ i, ‖h i‖ ≤ C) → TendstoInProbability μ
      (fun i ω ↦ r i • (Ψ i ω (θ₀ + (r i)⁻¹ • h i) - Ψ i ω θ₀) - V (h i)) l 0)
    (hgrid : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ j, ∃ z : ℤ, θtilde i ω j = z / r i)
    (htight : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • (θtilde i ω - θ₀)) l)
    (hVhat : TendstoInProbability μ Vhat l (V : EuclideanSpace ℝ κ →L[ℝ] F))
    (htightΨ : IsBoundedInProbabilityAlong μ (fun i ω ↦ r i • Ψ i ω θ₀) l) :
    TendstoInProbability μ (fun i ω ↦
      r i • (θtilde i ω - (Vhat i ω).inverse (Ψ i ω (θtilde i ω)) - θ₀) +
        V.symm (r i • Ψ i ω θ₀)) l 0 := by
  classical
  refine oneStep_asymptotically_linear_of_expansion ?_ htight hVhat htightΨ
  refine htight.tendstoInProbability_of_tendsto_measure_norm_le fun ε hε C _ ↦ ?_
  -- On the event `‖r (θ' - θ₀)‖ ≤ C`, the vector `r (θ' - θ₀)` is one of the finitely many
  -- deterministic vectors `gridPoint (r θ₀) m`, along each of which the expansion holds.
  let S := Fintype.piFinset fun _ : κ ↦ Finset.Icc (-(⌈C⌉ + 1)) (⌈C⌉ + 1)
  let A (m : κ → ℤ) (i : ι) : Set (Ω i) := {ω | ε ≤ dist (r i •
    (Ψ i ω (θ₀ + (r i)⁻¹ • gridPoint (r i • θ₀) m) - Ψ i ω θ₀) - V (gridPoint (r i • θ₀) m)) 0}
  have hA : Tendsto (fun i ↦ ∑ m ∈ S, μ i (A m i)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S fun m _ ↦
      tendstoInProbability_iff_dist.1 (hdet _ ⟨_, fun i ↦ norm_gridPoint_le _ m⟩) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hgrid] with i hg
  refine le_trans ?_ (measure_biUnion_finset_le S fun m ↦ A m i)
  refine measure_mono_ae (hg.mono fun ω hω ⟨hC, hε'⟩ ↦ ?_)
  rcases eq_or_ne (r i) 0 with hi | hi
  · simp only [hi, zero_smul, map_zero, sub_zero, dist_self] at hε'
    exact absurd hε' hε.not_ge
  obtain ⟨m, hm, hmx⟩ := exists_gridPoint_eq (a := r i • θ₀) hC fun j ↦ by
    obtain ⟨z, hz⟩ := hω j
    refine ⟨z, ?_⟩
    rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply, hz, ← smul_add, add_sub_cancel,
      smul_eq_mul, mul_div_cancel₀ _ hi]
  refine mem_iUnion₂.2 ⟨m, hm, ?_⟩
  rwa [mem_ofPred, hmx, inv_smul_smul₀ hi, add_sub_cancel]

end Grid

end TauCeti
