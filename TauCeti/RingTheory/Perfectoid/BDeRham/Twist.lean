/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening
public import TauCeti.RingTheory.RingHom.SquareZero

/-!
# Twisting multiplication by `μ` on the second Fontaine thickening

For a `p`-adically complete commutative ring `S` in which `p` is not a unit, the projection
`fontaineThickeningProj S p 2 two_ne_zero : fontaineThickening S p 2 →+* S[1/p]` has square-zero
kernel (making `fontaineThickening S p 2` a square-zero thickening of `S[1/p]` whenever `θ_S[1/p]`
is surjective). Given `f : R →+* S`, a ring automorphism `g : R ≃+* R`, and `μ, χ : W(R♭)` with
`θ_R(μ) = 0` and `g⁻¹(μ) - χ * μ ∈ (μ²)` (as holds for `μ = [ε] - 1` and the cyclotomic character
`χ(g⁻¹)` in `A_inf`), the relation `μ² = 0` in `fontaineThickening S p 2` implies that the image
of `μ` along `f` equals the image of `χ` times the image of `μ` along `f.comp g`, and hence that
`RingHom.squareZeroMul` for `μ` along `f` equals `RingHom.squareZeroMul` for `μ` along `f.comp g`
scaled by the image `algebraMap S _ (f (g (fontaineTheta R p χ)))` of `χ` along `f.comp g` in
`S[1/p]`.

## Main results

* `TauCeti.algebraMap_fontaineThickening_comp_eq_mul`: if `g(μ) - a * μ ∈ (ker θ_R)²` in `W(R♭)`
  for a ring map `g : R →+* R`, then the image of `μ` in `fontaineThickening S p 2` along the
  twisted map `f.comp g` is the image of `a` times the image of `μ` along `f : R →+* S`.
* `TauCeti.algebraMap_fontaineThickening_eq_mul_twist`: if `g⁻¹(μ) - χ * μ ∈ (μ²)` in `W(R♭)`
  with `θ_R(μ) = 0`, then the image of `μ` in `fontaineThickening S p 2` along `f : R →+* S` equals
  the image of `χ` times the image of `μ` along the twisted map `f.comp g`.
* `TauCeti.squareZeroMul_fontaineThickeningProj_twist`: `RingHom.squareZeroMul` on
  `fontaineThickeningProj S p 2` for the image of `μ` along `f` at `t` equals
  `RingHom.squareZeroMul` for the image of `μ` along `f.comp g` at `c_χ * t`, where
  `c_χ = algebraMap S _ (f (g (fontaineTheta R p χ)))` is the image of `χ` along `f.comp g` in
  `S[1/p]`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean` (`New.Variety.thickeningOver.mulMu_twist`).
-/

public section

open Ideal WittVector

namespace TauCeti

section Twist

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- If `g(μ) - a * μ ∈ (ker θ_R) ^ 2` in `W(R♭)` for a ring map `g : R →+* R`, then in
`fontaineThickening S p 2` the image of `μ` along the twisted map `f.comp g` is the image of `a`
times the image of `μ` along `f : R →+* S`. -/
theorem algebraMap_fontaineThickening_comp_eq_mul (g : R →+* R) (f : R →+* S)
    (μ a : WittVector p (PreTilt R p))
    (h : WittVector.map (PreTilt.map p g) μ - a * μ ∈ RingHom.ker (fontaineTheta R p) ^ 2) :
    algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p (f.comp g)) μ) =
      algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p f) a) *
        algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p f) μ) := by
  have hmem := algebraMap_map_mem_ker_fontaineThetaInvertP_pow p f 2 h
  rw [map_sub, map_mul, ← RingHom.comp_apply (WittVector.map (PreTilt.map p f)),
    ← WittVector.map_comp, ← PreTilt.map_comp] at hmem
  rw [← map_mul, ← sub_eq_zero, ← map_sub, ← Ideal.Quotient.mk_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

/-- If `g⁻¹(μ) - χ * μ ∈ (μ²)` in `W(R♭)` with `θ_R(μ) = 0`, then in `fontaineThickening S p 2` the
image of `μ` along `f : R →+* S` equals the image of `χ` times the image of `μ` along the twisted
homomorphism `f.comp g`. -/
theorem algebraMap_fontaineThickening_eq_mul_twist (g : R ≃+* R) (f : R →+* S)
    (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a) :
    algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p f) μ) =
      algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) χ) *
        algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ) := by
  obtain ⟨a, ha⟩ := h_twist
  have h : WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ ∈
      RingHom.ker (fontaineTheta R p) ^ 2 := by
    rw [ha, pow_two μ, pow_two]
    exact Ideal.mul_mem_right a _ (Ideal.mul_mem_mul (RingHom.mem_ker.mpr hμ)
      (RingHom.mem_ker.mpr hμ))
  rw [← algebraMap_fontaineThickening_comp_eq_mul p (g.symm : R →+* R) (f.comp (g : R →+* R)) μ χ h,
    RingHom.comp_assoc, RingEquiv.comp_symm, RingHom.comp_id]

/-- **Twist formula for multiplication by `μ` on the second Fontaine thickening.**
If `g : R ≃+* R` and `μ, χ : W(R♭)` satisfy `θ_R(μ) = 0` and `g⁻¹(μ) - χ * μ ∈ (μ²)`, then for any
`f : R →+* S` with surjective `θ_S[1/p]`, `RingHom.squareZeroMul` for the image of `μ` along `f`
equals `RingHom.squareZeroMul` for the image of `μ` along `f.comp g` precomposed with
multiplication by the image `algebraMap S _ (f (g (fontaineTheta R p χ)))` of `χ` along `f.comp g`
in `S[1/p]`. -/
theorem squareZeroMul_fontaineThickeningProj_twist
    (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (g : R ≃+* R) (f : R →+* S) (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a)
    (t : Localization.Away (p : S)) :
    (fontaineThickeningProj S p 2 two_ne_zero).squareZeroMul
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj)
        (ker_fontaineThickeningProj_pow_eq_bot S p 2 two_ne_zero)
        (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p f) μ))
        (by simp [WittVector.theta_natural, hμ]) t =
      (fontaineThickeningProj S p 2 two_ne_zero).squareZeroMul
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj)
        (ker_fontaineThickeningProj_pow_eq_bot S p 2 two_ne_zero)
        (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ))
        (by simp [WittVector.theta_natural, hμ])
        (algebraMap S (Localization.Away (p : S)) (f (g (fontaineTheta R p χ))) * t) := by
  have hproj : fontaineThickeningProj S p 2 two_ne_zero
      (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) χ)) =
      algebraMap S (Localization.Away (p : S)) (f (g (fontaineTheta R p χ))) := by
    simp [WittVector.theta_natural]
  rw [← hproj]
  exact RingHom.squareZeroMul_eq_of_eq_mul _ _ _ _ _
    (algebraMap_fontaineThickening_eq_mul_twist p g f μ χ hμ h_twist) t

end Twist

end TauCeti
