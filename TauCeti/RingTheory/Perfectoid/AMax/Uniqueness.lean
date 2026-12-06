/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Uniqueness and compatibility of maps out of `A_max` and `B⁺_max`

Let `S` be a perfect ring of characteristic `p` and `ε : S`. By `AMax.ringHom_ext`, a ring
homomorphism out of `AMax p ε` into a `p`-adically separated target `R` is determined by its
values on `W(S)` and on `ξ / p`. In particular, `AMax.lift` is the unique ring homomorphism into
a `p`-adically complete ring with prescribed values on `W(S)` and `ξ / p` (`AMax.eq_lift`).

Moreover, for any `p`-adically separated target `T`, two ring homomorphisms
`g₁, g₂ : AMax p ε →+* T` agreeing on `W(S)` satisfy `(p : T) * g₁ x = (p : T) * g₂ x` for every
`x : AMax p ε` (`AMax.natCast_mul_eq_of_eq_on_wittVector`): the subalgebra of
`AMaxPre p ε = W(S)[ξ/p]` on which `p * g₁ = p * g₂` contains `W(S)` and `ξ / p`, hence equals `⊤`,
and `p`-adic separatedness passes this identity to the completion `AMax p ε`. Consequently:
* When `T` is `p`-torsion-free (`IsSMulRegular T (p : T)`), `g₁ = g₂`
  (`AMax.ringHom_ext_of_isSMulRegular`), yielding uniqueness of `AMax.frobenius`
  (`AMax.eq_frobenius`) and Frobenius compatibility for presentation maps out of `AMax p ε`
  (`AMax.comp_eq_comp_frobenius`).
* After inverting `p`, `Localization.awayNatCastMap p g₁ = Localization.awayNatCastMap p g₂` with
  no `p`-torsion-freeness hypothesis on `T` (`BMaxPlus.awayNatCastMap_eq_of_eq_on_wittVector`).
  Hence presentation maps out of `BMaxPlus p ε` automatically intertwine Frobenius
  (`BMaxPlus.comp_eq_comp_frobenius`) and Fontaine's map `θ` (`BMaxPlus.comp_eq_theta`) from
  agreement on `W(S)` alone.

## Main results

* `TauCeti.Perfectoid.AMax.eq_lift`: uniqueness of `AMax.lift` from its values on `W(S)` and
  `ξ / p`.
* `TauCeti.Perfectoid.AMax.natCast_mul_eq_of_eq_on_wittVector`: two ring homomorphisms out of
  `A_max` into a `p`-adically separated target agreeing on `W(S)` satisfy `p * g₁ x = p * g₂ x`.
* `TauCeti.Perfectoid.AMax.ringHom_ext_of_isSMulRegular`: two ring homomorphisms out of `A_max`
  into a `p`-adically separated, `p`-torsion-free target agreeing on `W(S)` are equal.
* `TauCeti.Perfectoid.AMax.eq_frobenius`, `TauCeti.Perfectoid.AMax.eq_theta`: uniqueness of
  `AMax.frobenius` and `AMax.theta`.
* `TauCeti.Perfectoid.AMax.comp_eq_comp_frobenius`: compatibility of presentation maps out of
  `A_max` with Frobenius.
* `TauCeti.Perfectoid.BMaxPlus.awayNatCastMap_eq_of_eq_on_wittVector`: two ring homomorphisms out
  of `A_max` into a `p`-adically separated target agreeing on `W(S)` induce equal maps after
  inverting `p`.
* `TauCeti.Perfectoid.BMaxPlus.comp_eq_comp_frobenius`,
  `TauCeti.Perfectoid.BMaxPlus.comp_eq_theta`: compatibility of localized presentation maps out of
  `B⁺_max` with Frobenius and Fontaine's map `θ` from agreement on `W(S)` alone.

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

/-- Uniqueness of `AMax.lift`: any ring homomorphism `g : AMax p ε →+* R` into a `p`-adically
complete ring agreeing with `f` on `W(S)` and sending `ξ / p` to `x` equals
`AMax.lift p ε hξ f x hx`. -/
theorem eq_lift (ε : S)
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))
    {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (f : WittVector p S →+* R) (x : R) (hx : f (xi p ε) = (p : R) * x)
    {g : AMax p ε →+* R}
    (hW : ∀ a, g (algebraMap (WittVector p S) (AMax p ε) a) = f a)
    (hX : g (xiDivP p ε) = x) :
    g = lift p ε hξ f x hx :=
  ringHom_ext p ε (fun a ↦ by simp [hW]) (by simp [hX])

/-- If two ring homomorphisms `g₁, g₂ : AMax p ε →+* T` into a `p`-adically separated ring agree on
`W(S)`, then `(p : T) * g₁ x = (p : T) * g₂ x` for every `x : AMax p ε`. -/
theorem natCast_mul_eq_of_eq_on_wittVector (ε : S) {T : Type*} [CommRing T]
    [IsHausdorff (Ideal.span {(p : T)}) T] {g₁ g₂ : AMax p ε →+* T}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a))
    (x : AMax p ε) : (p : T) * g₁ x = (p : T) * g₂ x := by
  have hpre (y : AMaxPre p ε) :
      (p : T) * g₁ (algebraMap (AMaxPre p ε) (AMax p ε) y) =
        (p : T) * g₂ (algebraMap (AMaxPre p ε) (AMax p ε) y) := by
    refine Algebra.adjoin_induction
      (p := fun z _ ↦ (p : T) * g₁ (algebraMap (AMaxPre p ε) (AMax p ε) z) =
        (p : T) * g₂ (algebraMap (AMaxPre p ε) (AMax p ε) z))
      ?_ ?_ ?_ ?_ (AMaxPre.adjoin_xiDivP_eq_top p ε ▸ Algebra.mem_top : y ∈ _)
    · rintro _ rfl
      simpa only [algebraMap_xiDivP, ← natCast_mul_xiDivP, map_mul, map_natCast] using hW (xi p ε)
    · intro a
      rw [← IsScalarTower.algebraMap_apply, hW]
    · intro a b _ _ ha hb
      simp only [map_add, mul_add, ha, hb]
    · intro a b _ _ ha hb
      simp only [map_mul]
      linear_combination g₁ (algebraMap (AMaxPre p ε) (AMax p ε) b) * ha +
        g₂ (algebraMap (AMaxPre p ε) (AMax p ε) a) * hb
  refine congrFun (IsHausdorff.funext' (f := fun z ↦ (p : T) * g₁ z) (g := fun z ↦ (p : T) * g₂ z)
    (Ideal.span {(p : T)}) fun n z ↦ ?_) x
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : AMaxPre p ε)) n z
  rw [Ideal.map_pow] at hy
  have hdiff : (p : T) * g₁ z - (p : T) * g₂ z =
      (p : T) * (g₁ (z - algebraMap (AMaxPre p ε) (AMax p ε) y) -
        g₂ (z - algebraMap (AMaxPre p ε) (AMax p ε) y)) := by
    rw [map_sub, map_sub]
    linear_combination hpre y
  rw [Ideal.Quotient.eq, hdiff]
  exact Ideal.mul_mem_left _ _ <|
    sub_mem (Ideal.map_mem_pow_of_le_comap g₁ (map_span_natCast_le_comap p ε g₁) hy)
      (Ideal.map_mem_pow_of_le_comap g₂ (map_span_natCast_le_comap p ε g₂) hy)

/-- Two ring homomorphisms out of `AMax p ε` into a `p`-adically separated, `p`-torsion-free target
that agree on `W(S)` are equal: `p * (ξ / p) = ξ` determines the image of `ξ / p`. -/
theorem ringHom_ext_of_isSMulRegular (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    {g₁ g₂ : AMax p ε →+* R}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a)) : g₁ = g₂ :=
  RingHom.ext fun x ↦ hp (by simpa only [smul_eq_mul] using
    natCast_mul_eq_of_eq_on_wittVector p ε hW x)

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
theorem comp_eq_comp_frobenius (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    ψ.comp f = f.comp (frobenius p ε) :=
  ringHom_ext_of_isSMulRegular p ε hp fun a ↦ by
    simp only [RingHom.comp_apply, frobenius_algebraMap, hW]

/-- Uniqueness of `AMax.theta`: any ring homomorphism `g : AMax p ε →+* A` agreeing with
`WittVector.fontaineTheta A p` on `W(A♭)` and killing `ξ / p` equals `AMax.theta p ε hξ hθ`. -/
theorem eq_theta {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {g : AMax p ε →+* A}
    (hW : ∀ a, g (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a) =
      WittVector.fontaineTheta A p a)
    (hX : g (xiDivP p ε) = 0) :
    g = theta p ε hξ hθ := by
  rw [theta_def]
  exact eq_lift p ε hξ (WittVector.fontaineTheta A p) 0 (by simp [hθ]) hW hX

end AMax

namespace BMaxPlus

/-- Two ring homomorphisms `g₁, g₂ : AMax p ε →+* T` into a `p`-adically separated target `T`
agreeing on `W(S)` induce the same homomorphism after inverting `p` (with no `p`-torsion-freeness
hypothesis on `T`). -/
theorem awayNatCastMap_eq_of_eq_on_wittVector (ε : S) {T : Type*} [CommRing T]
    [IsHausdorff (Ideal.span {(p : T)}) T] {g₁ g₂ : AMax p ε →+* T}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a)) :
    Localization.awayNatCastMap p g₁ = Localization.awayNatCastMap p g₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap]
  refine (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : T))
    (p : T)).mul_left_cancel ?_
  rw [← map_mul, ← map_mul, AMax.natCast_mul_eq_of_eq_on_wittVector p ε hW x]

/-- Compatibility of localized presentation maps out of `B⁺_max` with Frobenius: if
`f : AMax p ε →+* R` and `ψ : R →+* R` intertwine `WittVector.frobeniusEquiv p S` on `W(S)` into a
`p`-adically separated target `R`, then `f[1/p]` intertwines `BMaxPlus.frobenius` with `ψ[1/p]`. -/
theorem comp_eq_comp_frobenius (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    (Localization.awayNatCastMap p ψ).comp (Localization.awayNatCastMap p f) =
      (Localization.awayNatCastMap p f).comp (frobenius p ε) := by
  rw [frobenius_def, ← Localization.awayNatCastMap_comp, ← Localization.awayNatCastMap_comp]
  exact awayNatCastMap_eq_of_eq_on_wittVector p ε fun a ↦ by
    simp only [RingHom.comp_apply, AMax.frobenius_algebraMap, hW]

/-- Compatibility of localized presentation maps out of `B⁺_max` with Fontaine's map `θ`: agreement
with `WittVector.fontaineTheta A p` on `W(A♭)` suffices after inverting `p`. -/
theorem comp_eq_theta {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {R : Type*} [CommRing R] (f : AMax p ε →+* R) (θR : R →+* A)
    (hW : ∀ a, θR (f (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a)) =
      WittVector.fontaineTheta A p a) :
    (Localization.awayNatCastMap p θR).comp (Localization.awayNatCastMap p f) =
      theta p ε hξ hθ := by
  rw [theta_def, ← Localization.awayNatCastMap_comp]
  exact awayNatCastMap_eq_of_eq_on_wittVector p ε fun a ↦ by
    simp only [RingHom.comp_apply, AMax.theta_algebraMap, hW]

end BMaxPlus

end TauCeti.Perfectoid
