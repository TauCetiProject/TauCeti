/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Twist

/-!
# The inclusion `ι : T → B_S` under twists of `p`-adic tests

Let `R` be integral perfectoid, `ξ` a generator of `ker θ_R` and `τ` with `θ_R(τ)` a unit of
`R[1/p]`, and let `g : R →+* R`. The twist `gS` of a `p`-adic test `S` has the same ring, hence the
same thickening `B_S`, but its inclusion `ι_{gS} : T → B_S` is multiplication by the image of
`g(ξτ)` instead of `ξτ`. If `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`, then
`ι_{gS}(t) = ι_S(θ_R(a)·t)` (`TauCeti.PadicTest.thickeningι_twist`). For `R = O_C`, `ξτ = μ`,
`g` in the Galois group and `a = ([ε]^{χ(g)} − 1)/μ`, this is the formula
`ι_{gS}(t) = ι_S(χ(g)·t)`.

## Main results

* `TauCeti.PadicTest.thickeningι_twist`: the change of `ι` under a twist.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.thickeningOver.mulMu_twist`). There the base is `O_C`, the twist is by an element of
the Galois group and the factor is the cyclotomic character; here the base is any integral
perfectoid ring and the factor is any `θ_R(a)` with `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`.
-/

public section

noncomputable section

universe u

open Ideal WittVector

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  (c : PadicTest p R)

variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}

/-- **`ι` under twists.** If `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`, the inclusion of the twisted
test is `ι_{gS}(t) = ι_S(θ_R(a)·t)`. -/
theorem thickeningι_twist (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (g : R →+* R) (a : WittVector p (PreTilt R p))
    (hg : WittVector.map (PreTilt.map p g) (ξ * τ) - a * (ξ * τ) ∈
      RingHom.ker (fontaineTheta R p) ^ 2)
    (t : c.GenericRing) :
    (c.twist g).thickeningι hker hτ t =
      c.thickeningι hker hτ
        (c.genericStructureMap (algebraMap R _ (fontaineTheta R p a)) * t) := by
  obtain ⟨x, rfl⟩ := surjective_fontaineThetaInvertP c.ProdRing p
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta t
  have hθ : c.genericStructureMap (algebraMap R _ (fontaineTheta R p a)) *
      fontaineThetaInvertP c.ProdRing p x =
      fontaineThetaInvertP c.ProdRing p (algebraMap _ _
        (WittVector.map (PreTilt.map p c.structureMap) a) * x) := by
    rw [map_mul, fontaineThetaInvertP_algebraMap, theta_natural,
      genericStructureMap_eq_awayNatCastMap, Localization.awayNatCastMap_algebraMap]
  have hw (w : WittVector p (PreTilt R p)) :
      WittVector.map (PreTilt.map p (c.twist g).structureMap) w =
        WittVector.map (PreTilt.map p c.structureMap) (WittVector.map (PreTilt.map p g) w) := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, ← PreTilt.map_comp]
    exact congrArg (fun φ ↦ WittVector.map (PreTilt.map p φ) w) (twist_structureMap g c)
  have hl : (c.twist g).thickeningι hker hτ (fontaineThetaInvertP c.ProdRing p x) =
      Ideal.Quotient.mk (RingHom.ker (fontaineThetaInvertP c.ProdRing p) ^ 2)
        (algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p c.structureMap) (WittVector.map (PreTilt.map p g) ξ) *
            WittVector.map (PreTilt.map p c.structureMap) (WittVector.map (PreTilt.map p g) τ)) *
          x) := by
    rw [← hw ξ, ← hw τ]
    exact (c.twist g).thickeningι_fontaineThetaInvertP hker hτ x
  rw [hθ, thickeningι_fontaineThetaInvertP]
  refine hl.trans (Ideal.Quotient.eq.mpr ?_)
  -- The difference of the two representatives is the image of `(g(ξτ) - a·ξτ)·x`, which lies in
  -- `(ker θ)²` because `g(ξτ) - a·ξτ` lies in `(ker θ_R)²`.
  have heq : algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
        (WittVector.map (PreTilt.map p c.structureMap) (WittVector.map (PreTilt.map p g) ξ) *
          WittVector.map (PreTilt.map p c.structureMap) (WittVector.map (PreTilt.map p g) τ)) * x -
      algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
        (WittVector.map (PreTilt.map p c.structureMap) ξ *
          WittVector.map (PreTilt.map p c.structureMap) τ) *
        (algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p c.structureMap) a) * x) =
      algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
        (WittVector.map (PreTilt.map p c.structureMap)
          (WittVector.map (PreTilt.map p g) (ξ * τ) - a * (ξ * τ))) * x := by
    simp only [map_sub, map_mul]
    ring
  exact (congrArg (· ∈ RingHom.ker (fontaineThetaInvertP c.ProdRing p) ^ 2) heq).mpr
    (Ideal.mul_mem_right x _
      (algebraMap_map_mem_ker_fontaineThetaInvertP_pow p c.structureMap 2 hg))

end TauCeti.PadicTest
