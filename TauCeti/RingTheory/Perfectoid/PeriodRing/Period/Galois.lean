/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Basic
public import TauCeti.RingTheory.Perfectoid.PeriodRing.MaximalLogarithm
public import TauCeti.RingTheory.Perfectoid.PeriodRing.RationalLogarithm
import TauCeti.RingTheory.Perfectoid.PeriodRing.Period.Line

/-!
# The Galois action on the periods of `A_max` and `B⁺_max`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, and let `σ ∈ Gal(PadicAlgCl p / K)`. The
logarithm maps the Tate module `ℤ_p(1)` of the units of `𝓞_ℂ_[p]` to `A_cris`, and `σ` multiplies
its values by `χ(σ)`, where `χ` is the `p`-adic cyclotomic character of `PadicAlgCl p`. The
comparison maps to `A_max` and `B⁺_max` are equivariant, so `σ` acts in the same way on the images
of the logarithms, and on the whole period line of `B⁺_max`. In particular `σ t = χ(σ) t` for the
period `t = log[ε]` of a compatible system `ε` of `p`-power roots of unity. If `ε` is primitive, `t`
is associated to `μ = [ε] - 1` in `A_max`. As `φ(t) = p t`, the element `x = p t` of `A_max` is a
unit multiple of `p μ` with `φ(x) = p x` and `σ x = χ(σ) x` for every `σ`.

## Main results

The names are in the namespace `TauCeti.PadicComplexInt`.

* `smul_tateLogarithm_eq_cyclotomicCharacter_smul`, `smul_eq_of_mem_bCrisPlusPeriodLine`: `σ`
  multiplies the logarithms in `A_cris` and the period line of `B⁺_cris` by `χ(σ)`.
* `smul_toAMax_tateLogarithm_eq_cyclotomicCharacter_smul`: `σ t = χ(σ) t` in `A_max`.
* `exists_aMax_period_cyclotomicCharacter`: for a primitive `ε`, a unit multiple `x` of `p μ`
  in `A_max` with `φ(x) = p x` and `σ x = χ(σ) x`.
* `smul_eq_of_mem_bMaxPlusPeriodLine`: `σ` multiplies the period line of `B⁺_max` by `χ(σ)`.

## Provenance

The statements correspond to `New.Period.smul_tPeriodAmax` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
Here they are deduced from the action on the periods of `A_cris`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.
-/

public section

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti

namespace PadicComplexInt

open Perfectoid

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- For the integers of `ℂ_p`, the Galois group acts on the values of the integral Tate logarithm by
the cyclotomic character of the algebraic closure of `ℚ_p`. -/
theorem smul_tateLogarithm_eq_cyclotomicCharacter_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    σ • ACris.tateLogarithm p 𝓞_ℂ_[p] x =
      (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val •
        ACris.tateLogarithm p 𝓞_ℂ_[p] x := by
  rw [ACris.smul_tateLogarithm_eq_cyclotomicCharacter_smul,
    PadicComplex.cyclotomicCharacter_integer]

variable {p}

/-- For the integers of `ℂ_p`, the Galois group acts on the period line of `B⁺_cris` by the
cyclotomic character of the algebraic closure of `ℚ_p`. -/
theorem smul_eq_of_mem_bCrisPlusPeriodLine (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) {x : BCrisPlus p 𝓞_ℂ_[p]}
    (hx : x ∈ BCrisPlus.periodLine p 𝓞_ℂ_[p]) :
    σ • x = (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val • x := by
  rw [BCrisPlus.smul_eq_of_mem_periodLine σ hx, PadicComplex.cyclotomicCharacter_integer]

/-- An element `σ` of `Gal(PadicAlgCl p / K)` multiplies the image in `A_max` of the logarithm of an
element of the Tate module by the cyclotomic character `χ(σ)`. -/
theorem smul_toAMax_tateLogarithm_eq_cyclotomicCharacter_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    σ • toAMax p 𝓞_ℂ_[p] (ACris.tateLogarithm p 𝓞_ℂ_[p] x) =
      (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val •
        toAMax p 𝓞_ℂ_[p] (ACris.tateLogarithm p 𝓞_ℂ_[p] x) := by
  rw [← toAMax_smul, smul_tateLogarithm_eq_cyclotomicCharacter_smul,
    ← AlgHom.coe_restrictScalars' ℤ_[p], map_smul]

/-- Let `ε` be a primitive compatible system of `p`-power roots of unity in `𝓞_ℂ_[p]` and
`μ = [ε] - 1`. There is `x ∈ A_max`, a unit multiple of `p μ`, with `φ(x) = p x` and
`σ x = χ(σ) x` for every `σ ∈ Gal(PadicAlgCl p / K)`. -/
theorem exists_aMax_period_cyclotomicCharacter {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : PreTilt.IsPrimitiveRootSystem ε) :
    ∃ x : AMax p 𝓞_ℂ_[p],
      Associated x (p * algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (AMax p 𝓞_ℂ_[p]) (mu p ε)) ∧
      AMax.frobenius p 𝓞_ℂ_[p] x = p * x ∧
      ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
        σ • x = (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val • x := by
  let t := PreTilt.tateModuleEquiv 𝓞_ℂ_[p] p hε.toTateSubgroup
  refine ⟨toAMax p 𝓞_ℂ_[p] (ACris.tateLogarithm p 𝓞_ℂ_[p] (p • t)), ?_,
    frobenius_toAMax_tateLogarithm p _,
    fun σ ↦ smul_toAMax_tateLogarithm_eq_cyclotomicCharacter_smul σ _⟩
  rw [map_nsmul, map_nsmul, nsmul_eq_mul]
  exact (associated_toAMax_tateLogarithm_mu p hε).mul_left _

/-- An element `σ` of `Gal(PadicAlgCl p / K)` acts on the period line of `B⁺_max` by multiplication
with the cyclotomic character `χ(σ)`. -/
theorem smul_eq_of_mem_bMaxPlusPeriodLine (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {y : BMaxPlus p 𝓞_ℂ_[p]} (hy : y ∈ BMaxPlus.periodLine p 𝓞_ℂ_[p]) :
    σ • y = ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val : ℚ_[p]) • y := by
  rw [BMaxPlus.smul_eq_of_mem_periodLine σ hy, PadicComplex.cyclotomicCharacter_integer,
    ← algebraMap_smul ℚ_[p], PadicInt.algebraMap_apply]

end PadicComplexInt

end TauCeti
