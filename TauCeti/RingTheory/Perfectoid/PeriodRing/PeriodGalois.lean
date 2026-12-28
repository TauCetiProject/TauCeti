/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Cyclotomic

/-!
# The Galois action on the periods of `A_max` and `B⁺_max`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, and let `σ ∈ Gal(PadicAlgCl p / K)`. The
logarithm maps the Tate module `ℤ_p(1)` of the units of `𝓞_ℂ_[p]` to `A_cris`, and `σ` multiplies
its values by `χ(σ)`, where `χ` is the `p`-adic cyclotomic character of `PadicAlgCl p`. The
comparison maps to `A_max` and `B⁺_max` are equivariant, so `σ` acts in the same way on the images
of the logarithms, and on the whole period line of `B⁺_max`. In particular `σ t = χ(σ) t` for the
period `t = log[ε]` of a compatible system `ε` of `p`-power roots of unity.

## Main results

* `smul_toAMax_tateLogarithm`: `σ t = χ(σ) t` in `A_max`.
* `BMaxPlus.smul_eq_cyclotomicCharacter_smul`: `σ` multiplies the period line of `B⁺_max` by `χ(σ)`.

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

namespace TauCeti.Perfectoid.Canonical

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- An element `σ` of `Gal(PadicAlgCl p / K)` multiplies the image in `A_max` of the logarithm of an
element of the Tate module by the cyclotomic character `χ(σ)`. -/
theorem smul_toAMax_tateLogarithm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    σ • toAMax p 𝓞_ℂ_[p] (ACris.Ideal.tateLogarithm p 𝓞_ℂ_[p] x) =
      (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val •
        toAMax p 𝓞_ℂ_[p] (ACris.Ideal.tateLogarithm p 𝓞_ℂ_[p] x) := by
  rw [← toAMax_smul, ACris.Ideal.smul_tateLogarithm_eq_cyclotomicCharacter_smul,
    ← AlgHom.coe_restrictScalars' ℤ_[p], map_smul]

/-- An element `σ` of `Gal(PadicAlgCl p / K)` acts on the period line of `B⁺_max` by multiplication
with the cyclotomic character `χ(σ)`. -/
theorem BMaxPlus.smul_eq_cyclotomicCharacter_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {y : BMaxPlus p 𝓞_ℂ_[p]} (hy : y ∈ BMaxPlus.periodLine p 𝓞_ℂ_[p]) :
    σ • y = ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val : ℚ_[p]) • y := by
  rw [BMaxPlus.periodLine_def, BCrisPlus.periodLine_def] at hy
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
  rw [AlgHom.toLinearMap_apply, ← toBMaxPlus_smul]
  suffices h : σ • rationalTateLogarithm p 𝓞_ℂ_[p] z =
      ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val : ℚ_[p]) •
        rationalTateLogarithm p 𝓞_ℂ_[p] z by
    rw [h]
    exact (toBMaxPlus p 𝓞_ℂ_[p]).toLinearMap.map_smul _ _
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [rationalTateLogarithm_tmul, smul_comm σ a, BCrisPlus.smul_algebraMap,
      ACris.Ideal.smul_tateLogarithm_eq_cyclotomicCharacter_smul, smul_comm _ a,
      ← IsScalarTower.coe_toAlgHom' ℤ_[p] (ACris p 𝓞_ℂ_[p]), map_smul]
    exact congrArg (a • ·) (algebraMap_smul ℚ_[p] _ _).symm
  | add z w hz hw => rw [map_add, smul_add, hz, hw, smul_add]

end TauCeti.Perfectoid.Canonical
