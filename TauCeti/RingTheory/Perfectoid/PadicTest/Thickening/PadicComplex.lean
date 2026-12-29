/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Twist

/-!
# The inclusion `ι : T → B_S` under Galois twists

Let `ε` be a compatible system of primitive `p`-power roots of unity in `O_C = 𝓞_ℂ_[p]`, let
`μ = [ε] - 1 = ξ·φ⁻¹(μ)`, and let `S` be a `p`-adic test over `O_C`, with `T = S[1/p]` and the
inclusion `ι_S : T → B_S` that multiplies by the image of `μ`. The Galois group of `ℚ_p` acts on
`O_C`, so every `g` in it gives a twist `gS`, and `ι_S(t) = ι_{gS}(χ(g⁻¹)·t)` for the cyclotomic
character `χ`.

## Main result

* `TauCeti.PadicTest.thickeningι_eq_thickeningι_twist_galoisEquiv`: this formula.

## Provenance

Adapted from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.thickeningOver.mulMu_twist`).
-/

public section

noncomputable section

open Ideal WittVector TauCeti.Perfectoid TauCeti.PadicComplexInt

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime]

/-- **`ι` under Galois twists**: `ι_S(t) = ι_{gS}(χ(g⁻¹)·t)`, where `χ` is the cyclotomic character
and `χ(g⁻¹)` acts through the structure map `O_C[1/p] → T`. -/
theorem thickeningι_eq_thickeningι_twist_galoisEquiv (c : PadicTest p 𝓞_ℂ_[p])
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : c.GenericRing) :
    c.thickeningι (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε) t =
      (c.twist (galoisEquiv g).toRingHom).thickeningι (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε)
        (c.genericStructureMap (algebraMap 𝓞_ℂ_[p] _ (PadicComplex.integralCoefficientMap p
          (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv))) * t) := by
  rw [thickeningι_twist c _ _ _ _
      (map_xi_mul_frobeniusEquiv_symm_mu_sub_mem_ker_fontaineTheta_sq hε g), ← mul_assoc,
    ← map_mul, ← map_mul,
    fontaineTheta_cyclotomicCharacter_mul_integralCoefficientMap_cyclotomicCharacter_inv_eq_one,
    map_one, map_one, one_mul]

end TauCeti.PadicTest
