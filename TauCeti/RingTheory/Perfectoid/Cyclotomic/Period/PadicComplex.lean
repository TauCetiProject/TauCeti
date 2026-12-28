/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.NumberTheory.Padics.Complex.Tilt
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.Padic

import TauCeti.NumberTheory.Padics.Complex.Huber
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# `(𝓞_ℂ_[p], ℂ_[p])` as a period ring pair

For every prime `p`, the ring of integers `𝓞_ℂ_[p]` of `ℂ_[p]` is `p`-adically complete and
absolutely integrally closed, so its tilt `PreTilt 𝓞_ℂ_[p] p` contains a primitive root system `ε`.
With the `W(PreTilt 𝓞_ℂ_[p] p)`-algebra structure given by Fontaine's map `θ`, the pair
`(𝓞_ℂ_[p], ℂ_[p])` satisfies `TauCeti.Perfectoid.IsPeriodRingPair`. The cyclotomic period `ξ`
associated to any such system generates the kernel of `θ`.

## Main results

* `TauCeti.Perfectoid.IsPeriodRingPair.exists_padicComplex`: the concrete `(𝓞_ℂ_[p], ℂ_[p])`
  period ring pair witness for every prime `p`.
* `TauCeti.PadicComplexInt.ker_fontaineTheta_eq_span_xi`: the cyclotomic `ξ` generates the kernel
  of `θ`.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu`: for
  `μ = [ε] - 1`, the element `θ(φ⁻¹(μ))` is a unit once `p` is inverted.
* `TauCeti.PadicComplexInt.map_xi_mul_frobeniusEquiv_symm_mu_sub_mem_ker_fontaineTheta_sq`:
  `g(μ) ≡ χ(g) μ` modulo `(ker θ)²` for `μ = ξ φ⁻¹(μ)` and `g` in the Galois group, `χ` the
  cyclotomic character.
* `TauCeti.PadicComplexInt.fontaineTheta_padicIntHom_cyclotomicCharacter_mul`: `χ(g)` and `χ(g⁻¹)`
  are inverse to each other in `𝓞_ℂ_[p]`.

## Provenance

Adapted from `New.Variety.isPeriodRingPair_OC` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Perfectoid.IsPeriodRingPair

/-- The concrete `(𝓞_ℂ_[p], ℂ_[p])` period ring pair witness: for every prime `p`, when
`𝓞_ℂ_[p]` is equipped with Fontaine's map `WittVector.fontaineTheta 𝓞_ℂ_[p] p`, there exists
`ε : PreTilt 𝓞_ℂ_[p] p` such that `(𝓞_ℂ_[p], ℂ_[p])` satisfies `IsPeriodRingPair`. -/
theorem exists_padicComplex (p : ℕ) [Fact p.Prime]
    [Algebra (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p]]
    (hθ : algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p] =
      WittVector.fontaineTheta 𝓞_ℂ_[p] p) :
    ∃ ε : PreTilt 𝓞_ℂ_[p] p, IsPeriodRingPair ε 𝓞_ℂ_[p] ℂ_[p] := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[p]) (p := p)
  exact ⟨ε, of_fontaineTheta hθ ε hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    ℂ_[p] Subtype.val_injective⟩

end TauCeti.Perfectoid.IsPeriodRingPair

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- For a primitive compatible system of roots of unity in `𝓞_ℂ_[p]`, the cyclotomic
period `ξ` generates Fontaine's kernel. -/
theorem ker_fontaineTheta_eq_span_xi {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {xi p ε} := by
  -- The subring and the valuation subring have the same subtype. Use the instances
  -- registered for the valuation subring when the kernel theorem asks for subring instances.
  have : Fact ¬IsUnit (p : (𝓞_ℂ_[p]).toSubring) :=
    inferInstanceAs (Fact ¬IsUnit (p : 𝓞_ℂ_[p]))
  have : IsAdicComplete (Ideal.span {(p : (𝓞_ℂ_[p]).toSubring)}) (𝓞_ℂ_[p]).toSubring :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p])
  exact ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements isRingOfIntegralElements ε
    hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

/-- For a primitive compatible system `ε` of roots of unity in `𝓞_ℂ_[p]` and `μ = [ε] - 1`, the
element `θ(φ⁻¹(μ)) = ζ_p - 1` is a unit of `𝓞_ℂ_[p][1/p]`. -/
theorem isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    IsUnit (algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p]))
      (WittVector.fontaineTheta 𝓞_ℂ_[p] p ((WittVector.frobeniusEquiv p _).symm (mu p ε)))) := by
  let e := IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
    (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]
  refine (MulEquiv.isUnit_map e).mp ?_
  rw [AlgEquiv.commutes, isUnit_iff_ne_zero]
  exact fun h ↦ PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε
    hε.untilt_frobeniusEquiv_symm_ne_one (Subtype.val_injective h)

/-- **The Galois action on `μ = ξ·φ⁻¹(μ)` modulo `(ker θ)²`** is the multiplication by the
cyclotomic character. -/
theorem map_xi_mul_frobeniusEquiv_symm_mu_sub_mem_ker_fontaineTheta_sq {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom)
        (xi p ε * (WittVector.frobeniusEquiv p _).symm (mu p ε)) -
      TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
          (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv) *
        (xi p ε * (WittVector.frobeniusEquiv p _).symm (mu p ε)) ∈
      RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) ^ 2 := by
  have hg : WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom) (mu p ε) = g • mu p ε := by
    rw [WittVector.smul_def, ← toRingHom_eq_galoisEquiv]
    exact congrArg (WittVector.map · _) (RingHom.ext fun x ↦ (PreTilt.smul_def g x).symm)
  rw [← mu_eq_xi_mul_frobeniusEquiv_symm, hg]
  exact Ideal.mem_of_dvd _
    (PadicComplex.mu_sq_dvd_smul_mu_sub p ε hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm g)
    (Ideal.pow_mem_pow (PreTilt.fontaineTheta_mu_eq_zero ε hε.untilt_eq_one) 2)

/-- The images of `χ(g)` and `χ(g⁻¹)` in `𝓞_ℂ_[p]`, the first through `θ`, are inverse to each
other, for `χ` the cyclotomic character. -/
theorem fontaineTheta_padicIntHom_cyclotomicCharacter_mul
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittVector.fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
        (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv)) *
      PadicComplex.integralCoefficientMap p
        (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv) = 1 := by
  have h : g.toRingEquiv * (g⁻¹).toRingEquiv = 1 := RingEquiv.ext g.apply_symm_apply
  rw [_root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap, ← map_mul,
    ← Units.val_mul, ← map_mul, h, map_one, Units.val_one, map_one]

end TauCeti.PadicComplexInt
