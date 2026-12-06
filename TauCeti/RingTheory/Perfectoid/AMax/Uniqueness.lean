/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax

/-!
# Uniqueness and compatibility of maps out of `A_max` and `B⁺_max`

Let `S` be a perfect ring of characteristic `p` and `ε : S`. By `AMax.ringHom_ext`, a ring
homomorphism out of `AMax p ε` into a `p`-adically separated target `R` is determined by its
values on `W(S)` and on `ξ / p`. When `R` is also `p`-torsion-free (`IsSMulRegular R (p : R)`),
the relation `p * (ξ / p) = ξ` forces the value on `ξ / p` to be uniquely determined by the
restriction to `W(S)` (`AMax.ringHom_ext_of_isSMulRegular`).

This yields immediate uniqueness and compatibility criteria for presentation maps out of
`AMax p ε` and its rationalization `BMaxPlus p ε = (AMax p ε)[1/p]`:
* Any endomorphism of `AMax p ε` agreeing with `WittVector.frobeniusEquiv p S` on `W(S)` equals
  `AMax.frobenius p ε` (`AMax.eq_frobenius`).
* Any ring homomorphism `f : AMax p ε →+* R` into a `p`-adically separated, `p`-torsion-free ring
  automatically intertwines `AMax.frobenius p ε` with any endomorphism `ψ : R →+* R` agreeing with
  `WittVector.frobeniusEquiv p S` on `W(S)` (`AMax.comp_frobenius_eq`), and the localized map
  `BMaxPlus p ε →+* R[1/p]` intertwines `BMaxPlus.frobenius p ε` with `ψ[1/p]`
  (`BMaxPlus.comp_frobenius_eq`).
* Compatibility with Fontaine's map `θ` on `AMax p ε` and `BMaxPlus p ε` reduces to checking
  agreement with `WittVector.fontaineTheta` on `W(A♭)` and vanishing on `ξ / p`
  (`AMax.comp_theta_eq`, `BMaxPlus.comp_theta_eq`).

## Main results

* `TauCeti.Perfectoid.AMax.ringHom_ext_of_isSMulRegular`: two ring homomorphisms out of `A_max`
  into a `p`-adically separated, `p`-torsion-free target agreeing on `W(S)` are equal.
* `TauCeti.Perfectoid.AMax.eq_frobenius`: uniqueness of `AMax.frobenius` from its action on `W(S)`.
* `TauCeti.Perfectoid.AMax.comp_frobenius_eq`, `TauCeti.Perfectoid.BMaxPlus.comp_frobenius_eq`:
  compatibility of presentation maps out of `A_max` and `B⁺_max` with Frobenius.
* `TauCeti.Perfectoid.AMax.comp_theta_eq`, `TauCeti.Perfectoid.BMaxPlus.comp_theta_eq`:
  compatibility of presentation maps out of `A_max` and `B⁺_max` with Fontaine's map `θ`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

namespace AMax

/-- Two ring homomorphisms out of `AMax p ε` into a `p`-adically separated, `p`-torsion-free target
that agree on `W(S)` are equal: `p * (ξ / p) = ξ` determines the image of `ξ / p`. -/
theorem ringHom_ext_of_isSMulRegular (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    {g₁ g₂ : AMax p ε →+* R}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a)) : g₁ = g₂ := by
  refine ringHom_ext p ε hW (hp ?_)
  simpa only [smul_eq_mul, ← natCast_mul_xiDivP, map_mul, map_natCast] using hW (xi p ε)

/-- `AMax.frobenius p ε` is the unique ring endomorphism of `AMax p ε` extending
`WittVector.frobeniusEquiv p S` on `W(S)`. -/
theorem eq_frobenius (ε : S) {ψ : AMax p ε →+* AMax p ε}
    (hW : ∀ a, ψ (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a)) :
    ψ = frobenius p ε :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by
    rw [hW, frobenius_algebraMap]

/-- Any ring homomorphism `f : AMax p ε →+* R` into a `p`-adically separated, `p`-torsion-free
ring intertwines `AMax.frobenius p ε` with any endomorphism `ψ : R →+* R` that agrees with
`WittVector.frobeniusEquiv p S` on `W(S)`. -/
theorem comp_frobenius_eq (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    ψ.comp f = f.comp (frobenius p ε) :=
  ringHom_ext_of_isSMulRegular p ε hp fun a ↦ by
    simp only [RingHom.comp_apply, frobenius_algebraMap, hW]

/-- Compatibility of a ring homomorphism `f : AMax p ε →+* R` with Fontaine's map `θ`: any
`θR : R →+* A` whose composition with `f` agrees with `WittVector.fontaineTheta A p` on `W(A♭)`
and kills `ξ / p` satisfies `θR.comp f = AMax.theta p ε hξ hθ`. -/
theorem comp_theta_eq {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {R : Type*} [CommRing R] (f : AMax p ε →+* R) (θR : R →+* A)
    (hW : ∀ a, θR (f (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a)) =
      WittVector.fontaineTheta A p a)
    (hX : θR (f (xiDivP p ε)) = 0) :
    θR.comp f = theta p ε hξ hθ :=
  ringHom_ext p ε (fun a ↦ by simp [hW]) (by simp [hX])

end AMax

namespace BMaxPlus

/-- Compatibility of localized presentation maps out of `B⁺_max` with Frobenius: if
`f : AMax p ε →+* R` and `ψ : R →+* R` intertwine `WittVector.frobeniusEquiv p S` on `W(S)` into a
`p`-adically separated, `p`-torsion-free target `R`, then `f[1/p]` intertwines `BMaxPlus.frobenius`
with `ψ[1/p]`. -/
theorem comp_frobenius_eq (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    (Localization.awayNatCastMap p ψ).comp (Localization.awayNatCastMap p f) =
      (Localization.awayNatCastMap p f).comp (frobenius p ε) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) ?_
  ext x
  have h := RingHom.congr_fun (AMax.comp_frobenius_eq p ε hp f ψ hW) x
  simpa only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap,
    frobenius_algebraMap] using congrArg (algebraMap R (Localization.Away (p : R))) h

/-- Compatibility of localized presentation maps out of `B⁺_max` with Fontaine's map `θ`. -/
theorem comp_theta_eq {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {R : Type*} [CommRing R] (f : AMax p ε →+* R) (θR : R →+* A)
    (hW : ∀ a, θR (f (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a)) =
      WittVector.fontaineTheta A p a)
    (hX : θR (f (AMax.xiDivP p ε)) = 0) :
    (Localization.awayNatCastMap p θR).comp (Localization.awayNatCastMap p f) =
      theta p ε hξ hθ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) ?_
  ext x
  have h := RingHom.congr_fun (AMax.comp_theta_eq p ε hξ hθ f θR hW hX) x
  simpa only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap,
    theta_algebraMap] using congrArg (algebraMap A (Localization.Away (p : A))) h

end BMaxPlus

end TauCeti.Perfectoid
