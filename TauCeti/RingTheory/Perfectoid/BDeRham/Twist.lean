/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening

import TauCeti.RingTheory.Etale.Lifting

/-!
# Twisting the second Fontaine thickening and multiplication by `μ`

For a `p`-adically complete commutative ring `S` in which `p` is not a unit, the second
infinitesimal Fontaine thickening `B_S = fontaineThickening S p 2` is a square-zero thickening of
`T = S[1/p]`. Given an element `μ ∈ ker (fontaineThickeningProj S p 2 two_ne_zero)` and surjective
`θ[1/p] : W(S♭)[1/p] →+* S[1/p]`, multiplication by `μ` descends along
`fontaineThickeningProj S p 2 two_ne_zero` to a well-defined additive map
`TauCeti.fontaineThickeningMul : S[1/p] →+ B_S`.

When `f : R →+* S` is twisted by a ring automorphism `g : R ≃+* R` (replacing `f` by `f.comp g`),
and `μ ∈ ker θ_R` satisfies a congruence `g⁻¹(μ) - χ * μ ∈ (μ²)` in `W(R♭)` (as holds for
`μ = [ε] - 1` and the cyclotomic character `χ(g⁻¹)` in `A_inf`), the relation `μ² = 0` in `B_S`
implies that multiplication by `μ` along `f` agrees with multiplication by `μ` along `f.comp g`
scaled by the image of `χ` in `S[1/p]`. We also record the compatibility of unique lifts from a
formally unramified algebra along `fontaineThickeningProj` with twisting by an endomorphism.

## Main definitions and results

* `TauCeti.lift_fontaineThickening_comp_eq`: over a formally unramified `A`-algebra `K`,
  precomposing a lift `ρ : K →ₐ[A] fontaineThickening S p n` with an endomorphism
  `gK : K →ₐ[A] K` agrees with any lift `ρ'` of the twisted projection.
* `TauCeti.fontaineThickeningMul`: the additive map `S[1/p] →+ fontaineThickening S p 2` given by
  multiplying any lift of `t ∈ S[1/p]` by `μ ∈ ker (fontaineThickeningProj S p 2 two_ne_zero)`,
  with `@[simp]` lemmas `fontaineThickeningMul_proj`, `fontaineThickeningMul_proj_mul`,
  `fontaineThickeningProj_fontaineThickeningMul`, and `fontaineThickeningMul_eq_of_eq_mul`.
* `TauCeti.fontaineThickeningProj_fontaineThickeningMap_mk_eq_zero`,
  `TauCeti.fontaineThickeningMap_mk_eq_mul_twist`: if `g⁻¹(μ) - χ * μ ∈ (μ²)` in `W(R♭)` with
  `θ_R(μ) = 0`, then the image of `μ` in `fontaineThickening S p 2` along `f : R →+* S` equals the
  image of `χ` times the image of `μ` along the twisted map `f.comp g`.
* `TauCeti.fontaineThickeningMul_twist`: for any `t : S[1/p]`,
  `fontaineThickeningMul` for the image of `μ` along `f` at `t` equals `fontaineThickeningMul` for
  the image of `μ` along `f.comp g` at `c_χ * t`, where `c_χ` is the image of `χ` in `S[1/p]`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.PadicTest.uniqueLift_comp_eq_uniqueLift_twist`,
`New.Variety.thickeningOver.mulMu_twist`).
-/

public section

open Ideal WittVector

namespace TauCeti

section LiftTwist

variable {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- Over a formally unramified `A`-algebra `K`, precomposing a lift
`ρ : K →ₐ[A] fontaineThickening S p n` with an endomorphism `gK : K →ₐ[A] K` equals any lift
`ρ'` whose projection to `S[1/p]` agrees with `ρ ∘ gK`. -/
theorem lift_fontaineThickening_comp_eq (n : ℕ) (hn : n ≠ 0)
    {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra.FormallyUnramified A K]
    [Algebra A (fontaineThickening S p n)]
    (ρ ρ' : K →ₐ[A] fontaineThickening S p n) (gK : K →ₐ[A] K)
    (hρ : ∀ z : K, fontaineThickeningProj S p n hn (ρ' z) =
      fontaineThickeningProj S p n hn (ρ (gK z))) :
    ρ.comp gK = ρ' :=
  Algebra.FormallyUnramified.ext' (fontaineThickeningProj S p n hn)
    ⟨n, ker_fontaineThickeningProj_pow_eq_bot S p n hn⟩ (ρ.comp gK) ρ' fun z ↦ (hρ z).symm

end LiftTwist

section Mul

variable (S : Type*) [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- For `μ ∈ ker (fontaineThickeningProj S p 2 two_ne_zero)` and surjective `θ[1/p]`, the additive
map `S[1/p] →+ fontaineThickening S p 2` sending `t` to `μ * x` for any lift `x` of `t`. -/
noncomputable def fontaineThickeningMul (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (μ : fontaineThickening S p 2) (hμ : fontaineThickeningProj S p 2 two_ne_zero μ = 0) :
    Localization.Away (p : S) →+ fontaineThickening S p 2 where
  toFun t := μ * (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t).choose
  map_zero' := by
    have h0 : fontaineThickeningProj S p 2 two_ne_zero
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj 0).choose = 0 :=
      (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj 0).choose_spec
    exact mul_eq_zero_of_mem_ker_fontaineThickeningProj S p hμ h0
  map_add' t₁ t₂ := by
    let x₁ := (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t₁).choose
    let x₂ := (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t₂).choose
    let x₁₂ := (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj (t₁ + t₂)).choose
    have hdiff : fontaineThickeningProj S p 2 two_ne_zero (x₁₂ - (x₁ + x₂)) = 0 := by
      simp [x₁, x₂, x₁₂,
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj _).choose_spec]
    have hmul := mul_eq_zero_of_mem_ker_fontaineThickeningProj S p hμ hdiff
    rw [mul_sub, sub_eq_zero, mul_add] at hmul
    exact hmul

@[simp]
theorem fontaineThickeningMul_proj (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (μ : fontaineThickening S p 2) (hμ : fontaineThickeningProj S p 2 two_ne_zero μ = 0)
    (x : fontaineThickening S p 2) :
    fontaineThickeningMul S p hsurj μ hμ (fontaineThickeningProj S p 2 two_ne_zero x) = μ * x := by
  let y := (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj
    (fontaineThickeningProj S p 2 two_ne_zero x)).choose
  have hdiff : fontaineThickeningProj S p 2 two_ne_zero (y - x) = 0 := by
    simp [y, (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj _).choose_spec]
  have hmul := mul_eq_zero_of_mem_ker_fontaineThickeningProj S p hμ hdiff
  rw [mul_sub, sub_eq_zero] at hmul
  exact hmul

@[simp]
theorem fontaineThickeningMul_proj_mul (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (μ : fontaineThickening S p 2) (hμ : fontaineThickeningProj S p 2 two_ne_zero μ = 0)
    (x : fontaineThickening S p 2) (t : Localization.Away (p : S)) :
    fontaineThickeningMul S p hsurj μ hμ (fontaineThickeningProj S p 2 two_ne_zero x * t) =
      x * fontaineThickeningMul S p hsurj μ hμ t := by
  obtain ⟨y, rfl⟩ := fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t
  rw [← map_mul, fontaineThickeningMul_proj, fontaineThickeningMul_proj]
  ring

@[simp]
theorem fontaineThickeningProj_fontaineThickeningMul
    (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (μ : fontaineThickening S p 2) (hμ : fontaineThickeningProj S p 2 two_ne_zero μ = 0)
    (t : Localization.Away (p : S)) :
    fontaineThickeningProj S p 2 two_ne_zero (fontaineThickeningMul S p hsurj μ hμ t) = 0 := by
  obtain ⟨y, rfl⟩ := fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t
  simp [hμ]

/-- If `μ₁ = c * μ₂` in `fontaineThickening S p 2`, then multiplying by `μ₁` at `t` equals
multiplying by `μ₂` at `fontaineThickeningProj c * t`. -/
theorem fontaineThickeningMul_eq_of_eq_mul (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    {μ₁ μ₂ c : fontaineThickening S p 2}
    (hμ₁ : fontaineThickeningProj S p 2 two_ne_zero μ₁ = 0)
    (hμ₂ : fontaineThickeningProj S p 2 two_ne_zero μ₂ = 0)
    (h : μ₁ = c * μ₂) (t : Localization.Away (p : S)) :
    fontaineThickeningMul S p hsurj μ₁ hμ₁ t =
      fontaineThickeningMul S p hsurj μ₂ hμ₂
        (fontaineThickeningProj S p 2 two_ne_zero c * t) := by
  obtain ⟨y, rfl⟩ := fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj t
  rw [fontaineThickeningMul_proj, fontaineThickeningMul_proj_mul, fontaineThickeningMul_proj, h]
  ring

end Mul

section Twist

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- Pushing an element `μ ∈ ker θ_R` into `fontaineThickening S p n` along `f : R →+* S` lands
in the kernel of `fontaineThickeningProj S p n hn`. -/
theorem fontaineThickeningProj_fontaineThickeningMap_mk_eq_zero (n : ℕ) (hn : n ≠ 0)
    (f : R →+* S) {μ : WittVector p (PreTilt R p)} (hμ : fontaineTheta R p μ = 0) :
    fontaineThickeningProj S p n hn
        (fontaineThickeningMap p n f (Ideal.Quotient.mk _ (algebraMap _ _ μ))) = 0 := by
  rw [← RingHom.comp_apply, fontaineThickeningProj_comp_fontaineThickeningMap,
    RingHom.comp_apply, fontaineThickeningProj_mk, fontaineThetaInvertP_algebraMap, hμ,
    map_zero, map_zero]

/-- If `g⁻¹(μ) - χ * μ ∈ (μ²)` in `W(R♭)` with `θ_R(μ) = 0`, then in `fontaineThickening S p 2` the
image of `μ` along `f : R →+* S` equals the image of `χ` times the image of `μ` along the twisted
homomorphism `f.comp g`. -/
theorem fontaineThickeningMap_mk_eq_mul_twist (g : R ≃+* R) (f : R →+* S)
    (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a) :
    fontaineThickeningMap p 2 f (Ideal.Quotient.mk _ (algebraMap _ _ μ)) =
      fontaineThickeningMap p 2 (f.comp g.toRingHom) (Ideal.Quotient.mk _ (algebraMap _ _ χ)) *
        fontaineThickeningMap p 2 (f.comp g.toRingHom)
          (Ideal.Quotient.mk _ (algebraMap _ _ μ)) := by
  obtain ⟨a, ha⟩ := h_twist
  have hmap_id : (WittVector.map (PreTilt.map p g.toRingHom)).comp
      (WittVector.map (PreTilt.map p (g.symm : R →+* R))) =
      RingHom.id (WittVector p (PreTilt R p)) := by
    rw [← WittVector.map_comp, ← PreTilt.map_comp, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, PreTilt.map_id, WittVector.map_id]
  have hμ_eq : μ = WittVector.map (PreTilt.map p g.toRingHom) (χ * μ + μ ^ 2 * a) := by
    have h1 := congrArg (WittVector.map (PreTilt.map p g.toRingHom)) (eq_add_of_sub_eq' ha)
    simpa only [← RingHom.comp_apply, hmap_id, RingHom.id_apply] using h1
  have hker := fontaineThickeningProj_fontaineThickeningMap_mk_eq_zero p 2 two_ne_zero
    (f.comp g.toRingHom) hμ
  have hsq : fontaineThickeningMap p 2 (f.comp g.toRingHom)
      (Ideal.Quotient.mk _ (algebraMap _ _ μ)) ^ 2 = 0 := by
    rw [pow_two]
    exact mul_eq_zero_of_mem_ker_fontaineThickeningProj S p hker hker
  conv_lhs => rw [hμ_eq]
  rw [← Localization.awayNatCastMap_algebraMap, ← fontaineThickeningMap_mk p 2 g.toRingHom,
    ← RingHom.comp_apply, ← fontaineThickeningMap_comp]
  simp only [map_add, map_mul, map_pow, hsq, zero_mul, add_zero]

/-- **Twist formula for multiplication by `μ` on the second Fontaine thickening.**
If `g : R ≃+* R` and `μ, χ : W(R♭)` satisfy `θ_R(μ) = 0` and `g⁻¹(μ) - χ * μ ∈ (μ²)`, then for any
`f : R →+* S` with surjective `θ_S[1/p]`, the map `fontaineThickeningMul` for the image of `μ` along
`f` equals `fontaineThickeningMul` for the image of `μ` along `f.comp g` precomposed with
multiplication by the image of `χ` in `S[1/p]`. -/
theorem fontaineThickeningMul_twist (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (g : R ≃+* R) (f : R →+* S) (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a)
    (t : Localization.Away (p : S)) :
    fontaineThickeningMul S p hsurj
        (fontaineThickeningMap p 2 f (Ideal.Quotient.mk _ (algebraMap _ _ μ)))
        (fontaineThickeningProj_fontaineThickeningMap_mk_eq_zero p 2 two_ne_zero f hμ) t =
      fontaineThickeningMul S p hsurj
        (fontaineThickeningMap p 2 (f.comp g.toRingHom) (Ideal.Quotient.mk _ (algebraMap _ _ μ)))
        (fontaineThickeningProj_fontaineThickeningMap_mk_eq_zero p 2 two_ne_zero
          (f.comp g.toRingHom) hμ)
        (Localization.awayNatCastMap p (f.comp g.toRingHom)
          (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p χ)) * t) := by
  have hproj : fontaineThickeningProj S p 2 two_ne_zero
      (fontaineThickeningMap p 2 (f.comp g.toRingHom)
        (Ideal.Quotient.mk _ (algebraMap _ _ χ))) =
      Localization.awayNatCastMap p (f.comp g.toRingHom)
        (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p χ)) := by
    rw [← RingHom.comp_apply, fontaineThickeningProj_comp_fontaineThickeningMap,
      RingHom.comp_apply, fontaineThickeningProj_mk, fontaineThetaInvertP_algebraMap]
  rw [← hproj]
  exact fontaineThickeningMul_eq_of_eq_mul S p hsurj _ _
    (fontaineThickeningMap_mk_eq_mul_twist p g f μ χ hμ h_twist) t

end Twist

end TauCeti
