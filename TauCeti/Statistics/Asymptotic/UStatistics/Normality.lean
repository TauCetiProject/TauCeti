/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Statistics.Samples.UStatistic
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure
import TauCeti.Statistics.Asymptotic.UStatistics.Projection

/-!
# Asymptotic normality of nondegenerate U-statistics

For a measurable symmetric kernel `h` of order `m + 1`, square integrable under `Pᵐ⁺¹`, with
mean `θ = ∫ h d(Pᵐ⁺¹)` and first projection `g(a) = ∫ h(a, y) dPᵐ(y)`, the U-statistic `Uₙ` of a
sample of size `n` from `P` satisfies `√n (Uₙ - θ) → N(0, (m + 1)² Var g)` in distribution
(`MeasureTheory.Measure.tendstoInDistribution_uStatistic`). In the degenerate case `Var g = 0` the
limit is the point mass at `0`.

## Proof

All samples are realised on the single space `ℕ → X` with the product law
`Measure.infinitePi (fun _ ↦ P)`, whose first `n` coordinates have law `Pⁿ`. There the
central limit theorem (Mathlib's `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`)
applies to the i.i.d. variables `(m + 1) g(xₖ)`, and the difference from `√n (Uₙ - θ)` is
`√n` times the remainder of the Hájek projection, which tends to `0` in `L²`
(`MeasureTheory.Measure.tendsto_integral_sq_sqrt_mul_uStatistic_sub_sub_mul_sum_integral_finCons`),
hence in probability.
Slutsky's lemma (`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`) gives the limit
on `ℕ → X`, and the laws on the sample spaces `Fin n → X` are the same.

## Main results

* `MeasureTheory.Measure.tendstoInDistribution_uStatistic`: `√n (Uₙ - θ) → N(0, (m + 1)² Var g)`.
* `MeasureTheory.Measure.tendstoInDistribution_sum_integral_finCons_infinitePi`: the central limit
  theorem for the first projection on `ℕ → X`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §12.1,
  Theorem 12.3, p. 162.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325.

The argument is adapted from `CKSD.tendstoInDistribution_uStatistic` of B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/UStatistics/Limits.lean`.
-/

public section

noncomputable section

open TauCeti MeasureTheory ProbabilityTheory Finset Filter Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The central limit theorem for the first projection of a kernel, on the sample space
`ℕ → X` with the product law: for `g(a) = ∫ h(a, y) dPᵐ(y)` and `θ = ∫ h d(Pᵐ⁺¹)`, the
normalized sums `n^(-1/2) ∑_{i < n} (m + 1) (g(xᵢ) - θ)` tend to `N(0, (m + 1)² Var g)`. -/
theorem tendstoInDistribution_sum_integral_finCons_infinitePi
    (P : Measure X) [IsProbabilityMeasure P] (m : ℕ) (h : (Fin (m + 1) → X) → ℝ)
    (hmeas : Measurable h)
    (hL2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((m + 1) ^ 2 *
      Var[fun x ↦ ∫ y, h (Fin.cons x y) ∂(Measure.pi fun _ : Fin m ↦ P); P]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → X) ↦ (Real.sqrt n)⁻¹ *
        (∑ i ∈ range n, (m + 1 : ℕ) * ∫ y, h (Fin.cons (ω i) y) ∂(Measure.pi fun _ ↦ P) -
          n * ((m + 1 : ℕ) * ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P))))
      atTop Z (fun _ ↦ Measure.infinitePi fun _ ↦ P) μ' := by
  set g : X → ℝ := fun a ↦ ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)
  set ν := Measure.infinitePi fun _ : ℕ ↦ P
  set k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hgm : Measurable g :=
    (stronglyMeasurable_integral_finCons (fun _ ↦ P) hmeas.stronglyMeasurable).measurable
  have hg2 : MemLp g 2 P := memLp_integral_finCons (fun _ ↦ P) one_le_two hL2
  have hev (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i
  set W : ℕ → (ℕ → X) → ℝ := fun i ω ↦ k * g (ω i)
  have hWvar : Var[W 0; ν] = (m + 1) ^ 2 * Var[g; P] := by
    have hg : Var[fun ω ↦ g (ω 0); ν] = Var[g; P] := by
      rw [← (hev 0).map_eq, variance_map hgm.aemeasurable (hev 0).measurable.aemeasurable,
        Function.comp_def]
    simp [W, k, variance_const_mul, hg]
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → X ↦ ω i) (fun ω ↦ ω 0) ν ν :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(hev i).map_eq, (hev 0).map_eq]⟩
  have hgθ : ∫ a, g a ∂P = ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) :=
    integral_integral_finCons (fun _ ↦ P) (hL2.integrable one_le_two)
  have hWmean : ν[W 0] = k * ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) := by
    rw [integral_const_mul, ← hgθ, ← (hev 0).hasLaw.integral_comp hgm.aestronglyMeasurable,
      Function.comp_def]
  rw [← hWmean]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub (P := ν) (X := W) (hWvar ▸ hZ)
    ((hg2.comp_measurePreserving (hev 0)).const_mul k)
    ((Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P)).comp (fun _ a ↦ k * g a)
      fun _ ↦ hgm.const_mul k)
    fun i ↦ (hident i).comp (hgm.const_mul k)

/-- **Asymptotic normality of a U-statistic** (van der Vaart, Theorem 12.3). For a measurable
symmetric kernel `h` of order `m + 1`, square integrable under `Pᵐ⁺¹`, with mean `θ` and first
projection `g(a) = ∫ h(a, y) dPᵐ(y)`, the U-statistic of a sample of size `n` from `P` satisfies
`√n (Uₙ - θ) → N(0, (m + 1)² Var g)` in distribution. For `Var g = 0` the limit is the point mass
at `0`. -/
theorem tendstoInDistribution_uStatistic (P : Measure X)
    [IsProbabilityMeasure P] (m : ℕ) (h : (Fin (m + 1) → X) → ℝ)
    (hmeas : Measurable h)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) y, h (y ∘ σ) = h y)
    (hL2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((m + 1) ^ 2 *
      Var[fun x ↦ ∫ y, h (Fin.cons x y) ∂(Measure.pi fun _ : Fin m ↦ P); P]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) x ↦ Real.sqrt n *
        (uStatistic (m + 1) n h x - ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P))) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  set θ := ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  set g : X → ℝ := fun a ↦ ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)
  have hres (n : ℕ) : MeasurePreserving (fun (ω : ℕ → X) (i : Fin n) ↦ ω i)
      (Measure.infinitePi fun _ ↦ P) (Measure.pi fun _ ↦ P) :=
    Measure.infinitePi_eq_pi (fun _ : Fin n ↦ P) ▸
      measurePreserving_infinitePi_comp_of_injective (fun _ ↦ P) Fin.val_injective
  have hclt := tendstoInDistribution_sum_integral_finCons_infinitePi P m h hmeas hL2 hZ
  set F : (n : ℕ) → (Fin n → X) → ℝ := fun n x ↦ Real.sqrt n * (uStatistic (m + 1) n h x - θ)
  set R : (n : ℕ) → (Fin n → X) → ℝ := fun n x ↦ Real.sqrt n *
    (uStatistic (m + 1) n h x - θ - ((m + 1 : ℕ) / n : ℝ) * ∑ i, (g (x i) - θ))
  set T : ℕ → (ℕ → X) → ℝ := fun n ω ↦ (Real.sqrt n)⁻¹ *
    (∑ i ∈ range n, (m + 1 : ℕ) * g (ω i) - n * ((m + 1 : ℕ) * θ))
  set Y : ℕ → (ℕ → X) → ℝ := fun n ω ↦ F n fun i ↦ ω i
  have hdiff (n : ℕ) (ω : ℕ → X) : Y n ω - T n ω = R n fun i ↦ ω i := by
    have hsq : Real.sqrt n * ((m + 1 : ℕ) / n) = (m + 1 : ℕ) * (Real.sqrt n)⁻¹ := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, Real.sqrt_div_self', one_div]
    simp only [Y, T, F, R, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ g (ω i)) n]
    linear_combination (∑ i ∈ range n, g (ω i) - n * θ) * hsq
  have hRL2 (n : ℕ) : MemLp (R n) 2 (Measure.pi fun _ ↦ P) :=
    (memLp_uStatistic_sub_sub_mul_sum P hL2 θ
      ((memLp_integral_finCons (fun _ ↦ P) one_le_two hL2).sub (memLp_const θ)) n).const_mul _
  have hFm (n : ℕ) : Measurable (F n) := ((measurable_uStatistic hmeas).sub_const θ).const_mul _
  -- The difference tends to `0` in mean square, hence in probability.
  have hsq (n : ℕ) : (fun ω ↦ ‖(Y - T) n ω - (0 : (ℕ → X) → ℝ) ω‖ ^ 2) =
      (fun x ↦ R n x ^ 2) ∘ fun ω (i : Fin n) ↦ ω i := by
    ext ω
    simp [hdiff]
  have hYT : TendstoInMeasure _ (Y - T) atTop 0 :=
    tendstoInMeasure_of_tendsto_integral_norm_sq (.of_forall fun n ↦ by
      rw [hsq]; exact ((hRL2 n).comp_measurePreserving (hres n)).integrable_sq)
    ((tendsto_integral_sq_sqrt_mul_uStatistic_sub_sub_mul_sum_integral_finCons P h hsymm
      hL2).congr fun n ↦ by
        rw [hsq]
        exact ((hres n).hasLaw.integral_comp (f := fun x ↦ R n x ^ 2)
          ((hRL2 n).aestronglyMeasurable.pow 2)).symm)
  -- Slutsky's lemma on `ℕ → X`, and the laws on the sample spaces `Fin n → X`.
  refine (tendstoInDistribution_of_tendstoInMeasure_sub Y Z hclt hYT
    fun n ↦ ((hFm n).comp (hres n).measurable).aemeasurable).congr_map
      (fun n ↦ (hFm n).aemeasurable) hclt.aemeasurable_limit (.of_forall fun n ↦ ?_) rfl
  rw [← (hres n).map_eq, Measure.map_map (hFm n) (hres n).measurable, Function.comp_def]

end MeasureTheory.Measure
