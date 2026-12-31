/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Twist
public import TauCeti.RingTheory.Perfectoid.BDeRham.Twist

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

* `TauCeti.PadicTest.thickeningProj_twist`, `TauCeti.PadicTest.thickeningMap_twistHom`: the
  projection `B_S → T` and the maps of thickenings do not change under twisting.
* `TauCeti.PadicTest.thickeningStructureMap_twist`: the structure map `B_R → B_{gS}`.
* `TauCeti.PadicTest.thickeningι_twist`: the change of `ι` under a twist, from the twist formula
  `TauCeti.algebraMap_fontaineThickening_comp_eq_mul` for `fontaineThickening`.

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

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

/-- The projection `B_S → T` does not change under twisting. -/
@[simp]
theorem thickeningProj_twist (g : R →+* R) : (c.twist g).thickeningProj = c.thickeningProj :=
  (c.twist g).thickeningProj_def.trans c.thickeningProj_def.symm

variable {c} in
/-- Twisting a map of tests does not change the map of thickenings. -/
@[simp]
theorem thickeningMap_twistHom {d : PadicTest p R} (g : R →+* R) (f : c ⟶ d) :
    thickeningMap (c := c.twist g) (d := d.twist g) (twistHom g f) = thickeningMap f :=
  (thickeningMap_def (c := c.twist g) (d := d.twist g) (twistHom g f)).trans <|
    (congrArg (fontaineThickeningMap p 2) (RingHom.ext (twistHom_apply g f))).trans
      (thickeningMap_def f).symm

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The structure map `B_R → B_{gS}` of the twist is that of `S` precomposed with the map of `B_R`
induced by `g`. -/
@[simp]
theorem thickeningStructureMap_twist (g : R →+* R) :
    (c.twist g).thickeningStructureMap =
      c.thickeningStructureMap.comp (fontaineThickeningMap p 2 g) := by
  rw [thickeningStructureMap_def, thickeningStructureMap_def, ← fontaineThickeningMap_comp]
  -- the structure map of `c.twist g` is `c.structureMap.comp g` by definition
  exact congrArg (fontaineThickeningMap p 2) (c.twist_structureMap g)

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
  -- `ι_{gS}(θ(x))` is the class of `g(ξτ)·x`: `thickeningι_fontaineThetaInvertP` for the twist
  -- states it with the structure map of `c.twist g`, which is `c.structureMap.comp g`.
  have hl : (c.twist g).thickeningι hker hτ (fontaineThetaInvertP c.ProdRing p x) =
      Ideal.Quotient.mk (RingHom.ker (fontaineThetaInvertP c.ProdRing p) ^ 2)
        (algebraMap (WittVector p c.TiltRing) (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p (c.structureMap.comp g)) ξ *
            WittVector.map (PreTilt.map p (c.structureMap.comp g)) τ) * x) :=
    (c.twist g).thickeningι_fontaineThetaInvertP hker hτ x
  have hproj : c.genericStructureMap (algebraMap R _ (fontaineTheta R p a)) =
      c.thickeningProj (algebraMap _ _ (WittVector.map (PreTilt.map p c.structureMap) a)) := by
    rw [thickeningProj_algebraMap, theta_natural, genericStructureMap_eq_awayNatCastMap,
      Localization.awayNatCastMap_algebraMap]
  rw [hproj, ← mul_thickeningι, thickeningι_fontaineThetaInvertP]
  refine hl.trans ?_
  rw [map_mul (Ideal.Quotient.mk _), map_mul (Ideal.Quotient.mk _), Ideal.Quotient.mk_algebraMap,
    Ideal.Quotient.mk_algebraMap, ← map_mul (WittVector.map _), ← map_mul (WittVector.map _)]
  exact (congrArg (· * Ideal.Quotient.mk _ x)
    (algebraMap_fontaineThickening_comp_eq_mul p g c.structureMap (ξ * τ) a hg)).trans
      (mul_assoc _ _ _)

end TauCeti.PadicTest
