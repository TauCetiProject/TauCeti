/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Influence functions

The influence function of a functional `T` on measures on `ℝ` at `F` measures the effect of an
infinitesimal contamination of `F` at a point `x`: it is the right derivative at `ε = 0` of
`ε ↦ T((1 - ε) F + ε δₓ)` (`TauCeti.HasInfluenceFunction`).

A location M-functional `T` solves `∫ ψ(y - T(G)) dG(y) = 0`. If `λ(θ) = ∫ ψ(y - θ) dF(y)` has
derivative `-γ ≠ 0` at `θ₀ = T(F)` and the contaminated functional is right differentiable at
`0`, its influence function is `IF(x) = ψ(x - θ₀) / γ` (`TauCeti.hasInfluenceFunction_mFunctional`):
along the contamination `θ_ε = T((1 - ε) F + ε δₓ)` the defining equation reads
`(1 - ε) λ(θ_ε) + ε ψ(x - θ_ε) = 0`, so the difference quotient `λ(θ_ε) / ε` is
`-ψ(x - θ_ε) / (1 - ε)`, which tends to `-ψ(x - θ₀)`, while by the chain rule it tends to
`-γ IF(x)`. For `ψ(u) = u` this is the mean, with `γ = 1` and `IF(x) = x - μ`.

## Main definitions

* `TauCeti.HasInfluenceFunction T F IF`: `IF` is the influence function of `T` at `F`.

## Main results

* `TauCeti.HasInfluenceFunction.unique`: the influence function is unique.
* `TauCeti.hasInfluenceFunction_const`: a constant functional has influence function `0`.
* `TauCeti.hasInfluenceFunction_mFunctional`: the influence function of a location M-functional.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §20.1,
  pp. 291–293.
* F. R. Hampel, E. M. Ronchetti, P. J. Rousseeuw and W. A. Stahel, *Robust Statistics: The
  Approach Based on Influence Functions*, Wiley, 1986, §2.1b and §2.3a.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti

/-- The **influence function** `IF` of a functional `T` on measures on `ℝ` at `F`: for every `x`,
the map `ε ↦ T((1 - ε) F + ε δₓ)` has right derivative `IF(x)` at `0`. The mixture is formed with
`ENNReal.ofReal`, so it is a contamination of `F` for `0 ≤ ε ≤ 1`. -/
def HasInfluenceFunction (T : Measure ℝ → ℝ) (F : Measure ℝ) (IF : ℝ → ℝ) : Prop :=
  ∀ x, HasDerivWithinAt (fun ε : ℝ ↦
    T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (IF x) (Ici 0) 0

/-- The defining property of `HasInfluenceFunction`. -/
theorem hasInfluenceFunction_iff {T : Measure ℝ → ℝ} {F : Measure ℝ} {IF : ℝ → ℝ} :
    HasInfluenceFunction T F IF ↔ ∀ x, HasDerivWithinAt (fun ε : ℝ ↦
      T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (IF x) (Ici 0) 0 :=
  Iff.rfl

/-- The influence function of a functional at a measure is unique, since a right derivative is. -/
theorem HasInfluenceFunction.unique {T : Measure ℝ → ℝ} {F : Measure ℝ} {IF IF' : ℝ → ℝ}
    (h : HasInfluenceFunction T F IF) (h' : HasInfluenceFunction T F IF') : IF = IF' :=
  funext fun x ↦ (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h x) (h' x)

/-- A constant functional has influence function `0` at every measure. -/
theorem hasInfluenceFunction_const (c : ℝ) (F : Measure ℝ) :
    HasInfluenceFunction (fun _ ↦ c) F 0 :=
  fun _ ↦ hasDerivWithinAt_const _ _ c

/-- **The influence function of a location M-functional** (van der Vaart, §20.1): let `ψ` be
continuous and let `T` solve `∫ ψ(y - T(G)) dG(y) = 0` on the contaminations
`G = (1 - ε) F + ε δₓ` for all small `ε ≥ 0`. If `ψ(· - T(F))` is `F`-integrable,
`λ(θ) = ∫ ψ(y - θ) dF(y)` has derivative `-γ ≠ 0` at `θ₀ = T(F)`, and every contaminated
functional `ε ↦ T((1 - ε) F + ε δₓ)` is right differentiable at `0`, then the influence function of
`T` at `F` is `IF(x) = ψ(x - θ₀) / γ`. -/
theorem hasInfluenceFunction_mFunctional (ψ : ℝ → ℝ) (hψc : Continuous ψ)
    (T : Measure ℝ → ℝ) (F : Measure ℝ)
    (hT : ∀ x, ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∫ y, ψ (y - T (ENNReal.ofReal (1 - ε) • F +
      ENNReal.ofReal ε • Measure.dirac x)) ∂(ENNReal.ofReal (1 - ε) • F +
        ENNReal.ofReal ε • Measure.dirac x) = 0)
    (hint : Integrable (fun y ↦ ψ (y - T F)) F) (γ : ℝ) (hγ : γ ≠ 0)
    (hlam : HasDerivAt (fun θ ↦ ∫ y, ψ (y - θ) ∂F) (-γ) (T F))
    (hdiff : ∀ x, DifferentiableWithinAt ℝ (fun ε : ℝ ↦
      T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (Ici 0) 0) :
    HasInfluenceFunction T F fun x ↦ ψ (x - T F) / γ := by
  intro x
  set g : ℝ → ℝ := fun ε ↦ T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)
  set lam : ℝ → ℝ := fun θ ↦ ∫ y, ψ (y - θ) ∂F
  have hg0 : g 0 = T F := by simp [g]
  have hd : HasDerivWithinAt g (derivWithin g (Ici 0) 0) (Ici 0) 0 := (hdiff x).hasDerivWithinAt
  have hgc : Tendsto g (𝓝[≥] 0) (𝓝 (T F)) := hg0 ▸ hd.continuousWithinAt.tendsto
  have hlam' : HasDerivAt lam (-γ) (g 0) := hg0 ▸ hlam
  -- `λ(θ) ≠ λ(θ₀) = 0` near `θ₀`, so `ψ(· - θ)` is integrable there
  have hlam0 : lam (T F) = 0 := by
    simpa using (hT x).self_of_nhdsWithin (mem_Ici.2 le_rfl)
  have hint' : ∀ᶠ θ in 𝓝 (T F), Integrable (fun y ↦ ψ (y - θ)) F := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hlam.eventually_ne (c := 0) (neg_ne_zero.2 hγ))]
      with θ hθ
    by_cases h : θ = T F
    · exact h ▸ hint
    · exact Integrable.of_integral_ne_zero (hθ h)
  -- along the contamination, `(1 - ε) λ(θ_ε) + ε ψ(x - θ_ε) = 0`
  have heq : ∀ᶠ ε in 𝓝[≥] 0, (1 - ε) * lam (g ε) + ε * ψ (x - g ε) = 0 := by
    filter_upwards [hT x, hgc.eventually hint', Icc_mem_nhdsGE one_pos] with ε hε hi hε1
    rw [← hε, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.2 hε1.2), ENNReal.toReal_ofReal hε1.1, smul_eq_mul,
      smul_eq_mul]
  -- the difference quotient of `λ ∘ θ` at `0` tends both to `-γ IF(x)` and to `-ψ(x - θ₀)`
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 (hlam'.comp_hasDerivWithinAt (x := (0 : ℝ)) hd))
  have hψ : Tendsto (fun ε ↦ -ψ (x - g ε) / (1 - ε)) (𝓝[>] 0) (𝓝 (-ψ (x - T F) / (1 - 0))) :=
    ((((hψc.tendsto _).comp (tendsto_const_nhds.sub hgc)).neg).div
      (tendsto_const_nhds.sub nhdsWithin_le_nhds) (by norm_num)).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim := tendsto_nhds_unique (hslope.congr' ?_) hψ
  · rw [sub_zero, div_one] at hlim
    convert hd using 1
    rw [div_eq_iff hγ]
    linarith
  · filter_upwards [heq.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with ε hε hε0 hε1
    have h0 : ε ≠ 0 := (mem_Ioi.1 hε0).ne'
    have h1 : 1 - ε ≠ 0 := sub_ne_zero.2 hε1.2.ne'
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hg0, hlam0, sub_zero, sub_zero]
    field_simp
    linarith

end TauCeti
