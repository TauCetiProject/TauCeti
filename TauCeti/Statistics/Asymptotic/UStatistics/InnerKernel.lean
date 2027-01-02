/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Asymptotic.UStatistics.Normality
import TauCeti.Data.Fin.Basic
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# U-statistics of inner-product kernels

Let `ψ : X → H` be a random vector, on a probability space `(X, P)`, with values in a real Hilbert
space, and let `m = ∫ ψ dP`. The U-statistic of order two with kernel `⟪ψ x, ψ y⟫`, for a sample of
size `n` from `P`, is the average of `⟪ψ xᵢ, ψ xⱼ⟫` over the pairs `i ≠ j`. It estimates `‖m‖ ^ 2`
without bias for `n ≥ 2`, and if `ψ` is square integrable, then `√n (Uₙ - ‖m‖ ^ 2)` tends to
`N(0, 4 Var ⟪ψ, m⟫)` in distribution. The limit is the point mass at `0` if `⟪ψ, m⟫` is almost
surely constant, in particular if `m = 0`.

## Main results

* `MeasureTheory.MemLp.tendstoInDistribution_uStatistic_inner`: the limit law.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §12.1,
  Theorem 12.3, p. 162 (the limit law for a general kernel).
-/

public section

noncomputable section

open TauCeti MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

namespace MeasureTheory

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {P : Measure X} [IsProbabilityMeasure P] {ψ : X → H}

/-- **The limit law of the U-statistic of an inner-product kernel.** Let `ψ` be square integrable
with mean `m`. The U-statistic `Uₙ` of `⟪ψ x, ψ y⟫` for a sample of size `n` satisfies
`√n (Uₙ - ‖m‖ ^ 2) → N(0, 4 Var ⟪ψ, m⟫)` in distribution. If the variance is `0`, the limit is the
point mass at `0`. -/
theorem MemLp.tendstoInDistribution_uStatistic_inner (hψ : MemLp ψ 2 P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (4 * Var[fun x ↦ ⟪ψ x, ∫ y, ψ y ∂P⟫_ℝ; P]).toNNReal) μ) :
    TendstoInDistribution (fun (n : ℕ) x ↦ √n *
        (uStatistic 2 n (fun w ↦ ⟪ψ (w 0), ψ (w 1)⟫_ℝ) x - ‖∫ y, ψ y ∂P‖ ^ 2)) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ := by
  wlog hm : StronglyMeasurable ψ generalizing ψ with ih
  · -- Replace `ψ` by a strongly measurable version.
    obtain ⟨φ, hφ, hae⟩ := hψ.aestronglyMeasurable
    have hker : (fun w : Fin 2 → X ↦ ⟪φ (w 0), φ (w 1)⟫_ℝ) =ᵐ[Measure.pi fun _ ↦ P]
        fun w ↦ ⟪ψ (w 0), ψ (w 1)⟫_ℝ := by
      have h (i : Fin 2) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ P) i).ae hae
      filter_upwards [h 0, h 1] with w h0 h1
      rw [h0, h1]
    have hvar (m : H) : Var[fun x ↦ ⟪ψ x, m⟫_ℝ; P] = Var[fun x ↦ ⟪φ x, m⟫_ℝ; P] :=
      variance_congr (hae.mono fun x hx ↦ by beta_reduce; rw [hx])
    rw [hvar, integral_congr_ae hae] at hZ
    rw [integral_congr_ae hae]
    exact (ih (hψ.ae_eq hae) hZ hφ).congr
      (fun n ↦ (uStatistic_congr_ae hker).mono fun x hx ↦ by beta_reduce; rw [hx]) .rfl
  have hint := hψ.integrable one_le_two
  have hsymm (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → X) :
      ⟪ψ ((w ∘ σ) 0), ψ ((w ∘ σ) 1)⟫_ℝ = ⟪ψ (w 0), ψ (w 1)⟫_ℝ := by
    obtain rfl | rfl := σ.eq_one_or_swap_fin_two
    · simp
    · simp [real_inner_comm]
  have hker : Measurable fun w : Fin 2 → X ↦ ⟪ψ (w 0), ψ (w 1)⟫_ℝ :=
    ((hm.comp_measurable (measurable_pi_apply 0)).inner
      (hm.comp_measurable (measurable_pi_apply 1))).measurable
  have hL2 : MemLp (fun w : Fin 2 → X ↦ ⟪ψ (w 0), ψ (w 1)⟫_ℝ) 2 (Measure.pi fun _ ↦ P) :=
    (hψ.op_fst_snd (op := fun a b ↦ ⟪a, b⟫_ℝ) (by fun_prop)
      ⟨1, fun a b ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) a b⟩ hψ).comp_measurePreserving
        (measurePreserving_finTwoArrow P)
  -- The first projection of the kernel is `⟪ψ x, m⟫`.
  have hproj (x : X) : ∫ y : Fin 1 → X, ⟪ψ x, ψ (y 0)⟫_ℝ ∂(Measure.pi fun _ ↦ P) =
      ⟪ψ x, ∫ y, ψ y ∂P⟫_ℝ := by
    rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ P) (f := fun y ↦ ⟪ψ x, ψ y⟫_ℝ)
      (hint.const_inner (ψ x)).aestronglyMeasurable, integral_inner hint (ψ x)]
  have h4 : (((1 : ℕ) : ℝ) + 1) ^ 2 = 4 := by norm_num
  have h := Measure.tendstoInDistribution_uStatistic P 1 _ hker hsymm hL2 (μ' := μ) (Z := Z)
    (by simpa only [h4, Fin.cons_zero, Fin.cons_one, hproj] using hZ)
  rwa [← integral_uStatistic P le_rfl (hL2.integrable one_le_two),
    hint.integral_uStatistic_inner le_rfl] at h

end MeasureTheory
