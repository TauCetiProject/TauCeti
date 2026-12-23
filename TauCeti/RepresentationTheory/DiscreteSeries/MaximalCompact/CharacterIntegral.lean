/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Integrals against the character of a `K`-type

For a continuous function `f` on `K_ε`, the integral of `f` against the conjugate of the character
`χ_w = TauCeti.Fock.kTypeChar ε w` is the mean over `y ∈ K_ε` of the integrals of
`k ↦ f (y k y⁻¹)` against the conjugate of the product of principal minors `m_w`, divided by
`‖m_w‖²_K`.

## Provenance

Adapted from `New.Orbital.integral_mul_conj_kTypeChar` in
`src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). The source
uses a skew product; here Fubini and the conjugation invariance of the Haar measure.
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
  let m (k : maxCompact ε) : ℂ := ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
  have hm : Continuous m := continuous_principalMinorProd_maxCompact ε w
  -- `G y k = conj m_w(k) f(y k y⁻¹)`, continuous on the compact group `K × K`
  let G (y k : maxCompact ε) : ℂ := conj (m k) * f (y * k * y⁻¹)
  have hG : Continuous (Function.uncurry G) :=
    (continuous_star.comp (hm.comp continuous_snd)).mul
      (hf.comp ((continuous_fst.mul continuous_snd).mul continuous_fst.inv))
  -- the character unfolds to a conjugation mean
  have h_integrand (k : maxCompact ε) : f k * conj (kTypeChar ε w k) =
      (∫ y, G y (y⁻¹ * k * y) ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ) := by
    rw [kTypeChar_apply, map_div₀, Complex.conj_ofReal, ← integral_conj, mul_div_assoc',
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [G, m, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc y, mul_inv_cancel, one_mul]
    ring
  -- conjugation by `y` preserves the Haar measure
  have h_conj (y : maxCompact ε) :
      ∫ k, G y (y⁻¹ * k * y) ∂haarProb (maxCompact ε) = ∫ k, G y k ∂haarProb (maxCompact ε) := by
    have h := integral_mul_right_eq_self (μ := haarProb (maxCompact ε)) (fun k ↦ G y (y⁻¹ * k)) y
    simp only [← mul_assoc] at h
    rw [h, integral_mul_left_eq_self (G y) y⁻¹]
  have : SecondCountableTopology (maxCompact ε) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  simp_rw [h_integrand, integral_div]
  have hG' : Continuous (Function.uncurry fun k y : maxCompact ε ↦ G y (y⁻¹ * k * y)) :=
    hG.comp (continuous_snd.prodMk ((continuous_snd.inv.mul continuous_fst).mul continuous_snd))
  rw [integral_integral_swap hG'.integrable_of_compactSpace]
  congr 1
  exact integral_congr_ae (.of_forall h_conj)

end TauCeti.Fock
