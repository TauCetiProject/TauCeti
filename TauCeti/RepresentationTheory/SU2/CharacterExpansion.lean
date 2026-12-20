/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RepresentationTheory.Compact.Character.Basis
public import TauCeti.RepresentationTheory.SU2.Completeness
public import TauCeti.RepresentationTheory.SU2.UnitaryModel

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RepresentationTheory.SU2.MatrixElement.Character
import TauCeti.RepresentationTheory.SU2.Weyl.Character
import TauCeti.RepresentationTheory.SU2.Weyl.Angle

/-!
# Expansion of class functions on `SU(2)` in characters

The irreducible characters `χ_d` of `SU(2)`, those of the symmetric powers `Symᵈ(ℂ²)`, are a Hilbert
basis of the class functions in `L²(SU(2))`: this is `TauCeti.characterBasis` for the skeleton
`TauCeti.SU2.irrepModel`. This file states the resulting expansion

`f = Σ_d (∫ f conj χ_d) χ_d`

with the characters as functions on the group, first in `L²(SU(2))` and then for a square-integrable
function `f` that is invariant under conjugation almost everywhere, with the sum converging to `f`
in the mean. A continuous class function is an example. Parseval's formula is
`∫ |f|² = Σ_d |∫ f conj χ_d|²`.

In the angle `θ` of the maximal torus, where `χ_d = sin((d + 1)θ) / sin θ`, the coefficient of a
class function is a sine coefficient:
`∫ f conj χ_d = (2/π) ∫₀^π f(diag(e^{iθ}, e^{−iθ})) sin θ sin((d + 1)θ) dθ`.

## Main results

* `TauCeti.SU2.characterBasis_irrepModel_repr_apply`: the coordinates in the basis of characters are
  the integrals `∫ f conj χ_d`.
* `TauCeti.SU2.hasSum_integral_mul_conj_character_smul`: the expansion in `L²(SU(2))`.
* `TauCeti.SU2.tendsto_eLpNorm_sub_sum_character`: the expansion of a square-integrable class
  function, as convergence in the mean.
* `TauCeti.SU2.hasSum_norm_sq_integral_mul_conj_character`: Parseval's formula.
* `TauCeti.SU2.integral_mul_conj_character_eq_intervalIntegral`: the coefficient of a class
  function as a sine coefficient.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.10.2, pp. 366–367.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §8.6, p. 301.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace TauCeti

namespace SU2

/-- The character of the unitary model of spin `d / 2` is the character of `Symᵈ(ℂ²)`. -/
theorem character_unitaryModel (d : ℕ) :
    ContRepresentation.character (unitaryModel d) (continuous_unitaryModel d) =
      symPowerCharacter d := by
  ext g
  rw [symPowerCharacter_apply, ← sum_matrixElement_self, ContRepresentation.character_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ)]
  simp [matrixElement_def]

/-- The element at `d` of the basis of characters of the class functions is the class in
`L²(SU(2))` of the character of `Symᵈ(ℂ²)`. -/
theorem coe_characterFamily_irrepModel (d : ℕ) :
    (characterFamily irrepModel d : Lp ℂ 2 (haarProb SU2)) =
      ContinuousMap.toLp 2 (haarProb SU2) ℂ (symPowerCharacter d) := by
  rw [coe_characterFamily, ContRepresentation.characterLp_def, ← character_unitaryModel]
  -- `irrepModel` is exposed, and its representation is `unitaryModel d` by definition
  rfl

/-- The coordinate at `d` of a class function `f ∈ L²(SU(2))` in the basis of characters is
`∫ f conj χ_d`. -/
theorem characterBasis_irrepModel_repr_apply
    (f : classFunctionLp ℂ ℂ 2 (haarProb SU2)) (d : ℕ) :
    (characterBasis isIrrepSkeleton_irrepModel).repr f d =
      ∫ g, (f : Lp ℂ 2 (haarProb SU2)) g * conj ((symPower d).character g) ∂haarProb SU2 := by
  rw [HilbertBasis.repr_apply_apply, coe_characterBasis, Submodule.coe_inner,
    coe_characterFamily_irrepModel, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb SU2) (symPowerCharacter d)]
    with g hg
  rw [hg, symPowerCharacter_apply, RCLike.inner_apply]

/-- **The expansion of a class function in characters**, in `L²(SU(2))`:
`f = Σ_d (∫ f conj χ_d) χ_d`. -/
theorem hasSum_integral_mul_conj_character_smul {f : Lp ℂ 2 (haarProb SU2)}
    (hf : f ∈ classFunctionLp ℂ ℂ 2 (haarProb SU2)) :
    HasSum (fun d : ℕ ↦ (∫ g, f g * conj ((symPower d).character g) ∂haarProb SU2) •
      ContinuousMap.toLp 2 (haarProb SU2) ℂ (symPowerCharacter d)) f := by
  have h := ((characterBasis isIrrepSkeleton_irrepModel).hasSum_repr ⟨f, hf⟩).mapL
    (classFunctionLp ℂ ℂ 2 (haarProb SU2)).subtypeL
  simpa only [map_smul, characterBasis_irrepModel_repr_apply, coe_characterBasis,
    Submodule.subtypeL_apply, coe_characterFamily_irrepModel] using h

/-- The class in `L²(SU(2))` of a function that is invariant under each conjugation almost
everywhere is a class function. -/
private theorem toLp_mem_classFunctionLp_of_ae {f : SU2 → ℂ} (hf : MemLp f 2 (haarProb SU2))
    (hconj : ∀ u : SU2, (fun g ↦ f (u * g * u⁻¹)) =ᵐ[haarProb SU2] f) :
    hf.toLp f ∈ classFunctionLp ℂ ℂ 2 (haarProb SU2) :=
  mem_classFunctionLp_iff_ae.2 fun u ↦
    ((measurePreserving_conj (haarProb SU2) u).quasiMeasurePreserving.ae_eq_comp
      hf.coeFn_toLp).trans ((hconj u).trans hf.coeFn_toLp.symm)

/-- The coefficients of `f` and of its class in `L²(SU(2))` agree. -/
private theorem integral_toLp_mul_conj_character {f : SU2 → ℂ} (hf : MemLp f 2 (haarProb SU2))
    (d : ℕ) :
    ∫ g, hf.toLp f g * conj ((symPower d).character g) ∂haarProb SU2 =
      ∫ g, f g * conj ((symPower d).character g) ∂haarProb SU2 :=
  integral_congr_ae (hf.coeFn_toLp.mono fun g hg ↦ by simp only [hg])

/-- **The expansion of a class function in characters**, as convergence in the mean. If `f` is
square-integrable on `SU(2)` and, for each `u`, `f(u g u⁻¹) = f(g)` for almost every `g`, then the
finite sums of `Σ_d (∫ f conj χ_d) χ_d` converge to `f` in `L²`. This covers every continuous class
function. -/
theorem tendsto_eLpNorm_sub_sum_character {f : SU2 → ℂ} (hf : MemLp f 2 (haarProb SU2))
    (hconj : ∀ u : SU2, (fun g ↦ f (u * g * u⁻¹)) =ᵐ[haarProb SU2] f) :
    Tendsto (fun s : Finset ℕ ↦ eLpNorm (fun g ↦ f g - ∑ d ∈ s,
      (∫ h, f h * conj ((symPower d).character h) ∂haarProb SU2) * (symPower d).character g)
        2 (haarProb SU2)) atTop (𝓝 0) := by
  have h := hasSum_integral_mul_conj_character_smul (toLp_mem_classFunctionLp_of_ae hf hconj)
  simp only [integral_toLp_mul_conj_character, ← map_smul] at h
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1 h
  refine h'.congr fun s ↦ ?_
  rw [← map_sum, eLpNorm_sub_comm]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb SU2) (∑ d ∈ s,
    (∫ h, f h * conj ((symPower d).character h) ∂haarProb SU2) • symPowerCharacter d)] with g hg
  rw [Pi.sub_apply, hg]
  simp

/-- **Parseval's formula for class functions on `SU(2)`**: `∫ |f|² = Σ_d |∫ f conj χ_d|²` for a
square-integrable `f` that is invariant under each conjugation almost everywhere. -/
theorem hasSum_norm_sq_integral_mul_conj_character {f : SU2 → ℂ}
    (hf : MemLp f 2 (haarProb SU2))
    (hconj : ∀ u : SU2, (fun g ↦ f (u * g * u⁻¹)) =ᵐ[haarProb SU2] f) :
    HasSum (fun d : ℕ ↦ ‖∫ g, f g * conj ((symPower d).character g) ∂haarProb SU2‖ ^ 2)
      (∫ g, ‖f g‖ ^ 2 ∂haarProb SU2) := by
  have h := (characterBasis isIrrepSkeleton_irrepModel).hasSum_norm_inner_sq
    ⟨_, toLp_mem_classFunctionLp_of_ae hf hconj⟩
  simpa only [← HilbertBasis.repr_apply_apply, characterBasis_irrepModel_repr_apply,
    integral_toLp_mul_conj_character, ← Submodule.norm_coe, hf.norm_toLp_sq] using h

/-- **The coefficient of a class function at `χ_d` is a sine coefficient**:
`∫ f conj χ_d = (2/π) ∫₀^π f(diag(e^{iθ}, e^{−iθ})) sin θ sin((d + 1)θ) dθ`. If `f conj χ_d` is not
integrable, then both sides are `0` by convention. -/
theorem integral_mul_conj_character_eq_intervalIntegral {f : SU2 → ℂ}
    (hconj : ∀ u g : SU2, f (u * g * u⁻¹) = f g) (d : ℕ) :
    ∫ g, f g * conj ((symPower d).character g) ∂haarProb SU2 =
      2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
        f (torusExp θ) * (Real.sin θ * Real.sin ((d + 1) * θ)) := by
  rw [integral_eq_intervalIntegral_torusExp fun u g ↦ by rw [hconj, Representation.char_conj],
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [conj_character_symPower_torusExp, ← sin_mul_character_symPower_torusExp, Complex.real_smul]
  push_cast
  ring

end SU2

end TauCeti
