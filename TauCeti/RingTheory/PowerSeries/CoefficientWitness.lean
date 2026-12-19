/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.CoefficientWitness
public import TauCeti.RingTheory.PowerSeries.MaxDerivNorm
public import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.MvPowerSeries.IntegralMultipliers
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.LinearPullback

/-!
# Coefficient witnesses from one-variable derivative bounds

Let `y` be a parameter and let `θ` be a series such that the product of a distinguished
unscaled copy and several integral rescalings admits an inverse given by an integral series
in `y`. Pull back `θ` along a family of linear forms and take the product of these pullbacks
with multiplicities. At every multidegree `d` there exist multipliers given by integral
series in the pulled-back parameters and multidegrees summing to `d` such that the product
of coefficient norms of the multiplied copies satisfies the lower bound obtained from a
derivative of maximal norm. This is the
unit-coefficient calculation in `New.CMLattice.leastValLE_of_unit_coefficients` of
[lsernau/grh-lean][least-valuation].

[least-valuation]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Sharpness/LeastValuation.lean
-/

public section

open scoped Nat
open MvPowerSeries

namespace PowerSeries

variable {K J σ : Type*} [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
  [Fintype J] {n : ℕ}

/-- For any integral series `g`, there exist integral multipliers in the pulled-back parameters
and multidegrees summing to `d` such that the product of coefficient norms of the multiplied
unscaled copies is at least the norm of the degree-`d` coefficient of `g(y(μ j₀))`. -/
theorem hasCoeffNormProductGE_of_integral_inverse (θ y : PowerSeries K)
    (hy : PowerSeries.HasSubst y) (u g : PowerSeries (Subring.unitClosedBall K))
    (δ : Fin n → Subring.unitClosedBall K)
    (hu : PowerSeries.substAlgHom hy u * (θ * ∏ i, θ.rescale (δ i : K)) = 1)
    (μ : J → MvPowerSeries σ K) (hμ : ∀ j, ∀ d ∈ Function.support (μ j), d.degree = 1)
    (m : J → ℕ) (j₀ : J) (d : σ →₀ ℕ) :
    (∏ j, (θ.subst (μ j)) ^ m j).HasCoeffNormProductGE
      (Set.range fun H : MvPowerSeries J (Subring.unitClosedBall K) ↦
        MvPowerSeries.subst (fun j ↦ y.subst (μ j)) H)
      (n + 1) d ‖MvPowerSeries.coeff d (g.subst (y.subst (μ j₀)))‖₊ := by
  let c : Fin (n + 1) → Subring.unitClosedBall K := Fin.cons 1 δ
  let b : Fin (n + 1) → K := fun i ↦ c i
  have hb (i : Fin (n + 1)) : ‖b i‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Subring.mem_unitClosedBall.mp (c i).property
  have hu' : PowerSeries.substAlgHom hy u * (∏ i, θ.rescale (b i)) = 1 := by
    simpa [Fin.prod_univ_succ, b, c, PowerSeries.rescale_one] using hu
  have hL (j : J) : PowerSeries.HasSubst (μ j) := .of_constantCoeff_zero
    ((μ j).constantCoeff_eq_zero_of_degree_ne_zero fun d hd ↦ by simp [hμ j d hd])
  obtain ⟨H, hH, hprod⟩ :=
    θ.exists_integral_multipliers_prod_rescale y u g hy b μ m 0 j₀ hμ hu'
  have hs := hasSubst_powerSeries_subst hy hL
  let A := MvPowerSeries.substAlgHom (R := ↥(Subring.unitClosedBall K)) hs
  let Θ := ∏ j, (θ.subst (μ j)) ^ m j
  have hprod' : (∏ i, MvPowerSeries.rescale (Function.const σ (b i)) (A (H i) * Θ)) =
      g.subst (y.subst (μ j₀)) := by
    refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) hprod
    rw [map_mul]
    congr 1
    by_cases hi : i = 0
    · subst i
      have he : Function.const σ (b 0) = 1 := by ext; simp [b, c]
      rw [he, MvPowerSeries.rescale_one, RingHom.id_apply, MvPowerSeries.substAlgHom_apply]
    · rw [hH i hi, ← MvPowerSeries.substAlgHom_apply hs, map_one, map_one]
  obtain ⟨α, hα, hl⟩ := TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_rescale
    (fun i ↦ A (H i) * Θ) Finset.univ_nonempty (fun i ↦ Function.const σ (b i))
    (fun i _ _ ↦ hb i) (ν := d)
    (le_of_eq (congrArg (fun t ↦ ‖MvPowerSeries.coeff d t‖₊) hprod'.symm))
  exact hasCoeffNormProductGE_iff.mpr
    ⟨fun i ↦ ⟨A (H i), H i, (MvPowerSeries.substAlgHom_apply hs _).symm⟩, α, hα, hl⟩

/-- The maximal derivative norm in the parameter gives a coefficient witness for the product
of pullbacks of `θ`. The linear form contributes one power of its coefficient per variable
occurrence. If every coefficient on the support of `d` has norm one, so does this factor. -/
theorem hasCoeffNormProductGE_maxDerivNorm [NormMulClass K] [Fintype σ] (θ y : PowerSeries K)
    (hy : PowerSeries.HasSubst y) (u : PowerSeries (Subring.unitClosedBall K))
    (δ : Fin n → Subring.unitClosedBall K)
    (hu : PowerSeries.substAlgHom hy u * (θ * ∏ i, θ.rescale (δ i : K)) = 1)
    (a : J → σ → K) (m : J → ℕ) (j₀ : J) (d : σ →₀ ℕ) :
    let μ := fun j ↦ ∑ x, a j x • (MvPowerSeries.X x : MvPowerSeries σ K)
    (∏ j, (θ.subst (μ j)) ^ m j).HasCoeffNormProductGE
      (Set.range fun H : MvPowerSeries J (Subring.unitClosedBall K) ↦
        MvPowerSeries.subst (fun j ↦ y.subst (μ j)) H)
      (n + 1) d (y.maxDerivNorm d.degree * ‖d.prod (fun x k ↦ a j₀ x ^ k)‖ /
        ‖d.prod fun _ k ↦ (k ! : K)‖).toNNReal := by
  intro μ
  have hL (j : J) : PowerSeries.HasSubst (μ j) := .of_constantCoeff_zero (by simp [μ])
  have hμ (j : J) (d) (hd : d ∈ Function.support (μ j)) : d.degree = 1 := by
    by_contra hn
    apply hd
    rw [← MvPowerSeries.coeff_apply (μ j) d, ← PowerSeries.subst_X (R := K) (hL j),
      coeff_subst_sum_smul_X, PowerSeries.coeff_X]
    simp [hn]
  obtain ⟨e, -, he⟩ := y.exists_maxDerivNorm_eq d.degree
  refine (θ.hasCoeffNormProductGE_of_integral_inverse y hy u (PowerSeries.X ^ e)
    δ hu μ hμ m j₀ d).mono ?_
  have hcomp : PowerSeries.HasSubst (y.subst (μ j₀)) := by
    simpa only [PowerSeries.coe_substAlgHom] using hy.comp (hL j₀)
  rw [Real.toNNReal_le_iff_le_coe, coe_nnNorm, subst_pow hcomp, subst_X hcomp,
    ← subst_pow (hL j₀), he, ← norm_mul, ← prod_factorial_mul_coeff_subst_sum_smul_X, norm_mul]
  by_cases h : ‖d.prod fun _ k ↦ (k ! : K)‖ = 0
  · simp [h]
  exact le_of_eq (mul_div_cancel_left₀ _ h)

end PowerSeries
