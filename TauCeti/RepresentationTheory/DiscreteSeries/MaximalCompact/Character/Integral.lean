/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.RepresentationTheory.Compact.ConjugationMean

/-!
# Integrals against the character of a `K`-type

Let `K_ε = TauCeti.Fock.maxCompact ε` be the maximal compact subgroup of the unitary group `U(ε)`
of the signs `ε`, with its normalized Haar measure `TauCeti.haarProb`. For a weight `w`, let
`m_w = Matrix.principalMinorProd · w` be the product of principal minors of weight `w`, and
`‖m_w‖²_K = TauCeti.Fock.kTypeNormSq ε w` its squared norm in `L²(K_ε)`. The character
`χ_w = TauCeti.Fock.kTypeChar ε w` is the conjugation mean of `m_w` divided by `‖m_w‖²_K`.

This file replaces `χ_w` in integrals by the explicit polynomial `m_w`: for a continuous function
`f` on `K_ε`, the integral of `f` against `conj χ_w` is the mean over `y ∈ K_ε` of the integrals
of `k ↦ f (y k y⁻¹)` against `conj m_w`, divided by `‖m_w‖²_K`. So integrals of matrix coefficients
against a `K`-type character reduce to integrals against `m_w`.

## Main results

* `TauCeti.Fock.integral_mul_conj_kTypeChar`: the integral against `conj χ_w`.

## Provenance

Adapted from `New.Orbital.integral_mul_conj_kTypeChar` in
`src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). The source
uses a skew product; here the compact-group identity `TauCeti.integral_mul_conj_integral_conj`.
-/

public section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- **Integrals against a `K`-type character.** For continuous `f` on `K_ε`,
`∫_K f(k) conj χ_w(k) dk = ∫_K (∫_K conj m_w(k) f(y k y⁻¹) dk) / ‖m_w‖²_K dy`. -/
theorem integral_mul_conj_kTypeChar {f : maxCompact ε → ℂ} (hf : Continuous f) (w : ι → ℤ) :
    ∫ k, f k * conj (kTypeChar ε w k) ∂haarProb (maxCompact ε) =
      ∫ y, (∫ k, conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) * f (y * k * y⁻¹)
        ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ) ∂haarProb (maxCompact ε) := by
  simp_rw [kTypeChar_apply, map_div₀, Complex.conj_ofReal, mul_div_assoc', integral_div]
  rw [integral_mul_conj_integral_conj hf (continuous_principalMinorProd_maxCompact ε w)]

end TauCeti.Fock
