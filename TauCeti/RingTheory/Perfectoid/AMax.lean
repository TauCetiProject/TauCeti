/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period
import Mathlib.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Colmez's period rings `A_max`, `B⁺_max`, and `B_max`

For a perfect ring `S` of characteristic `p` and an element `ε : S`, Colmez's integral period ring
`A_max` (`TauCeti.Perfectoid.AMax p ε`) is the `p`-adic completion of
`W(S)[X] ⧸ (p X - ξ)` where `ξ = TauCeti.Perfectoid.xi p ε`. Inverting `p` produces
`B⁺_max` (`TauCeti.Perfectoid.BMaxPlus p ε`), and further inverting `μ = [ε] - 1` produces
`B_max` (`TauCeti.Perfectoid.BMax p ε`).

## Main definitions and results

* `TauCeti.Perfectoid.AMaxPre`, `TauCeti.Perfectoid.AMax`, `TauCeti.Perfectoid.AMax.ofWitt`,
  `TauCeti.Perfectoid.AMax.xiDivP`, `TauCeti.Perfectoid.AMax.natCast_mul_xiDivP`: the uncompleted
  blowup `W(S)[X] ⧸ (p X - ξ)`, its `p`-adic completion `A_max`, the canonical map from `W(S)`,
  and the element `ξ / p` satisfying `p * (ξ / p) = ξ`.
* `TauCeti.Perfectoid.AMax.instIsAdicComplete`: `A_max` is `p`-adically complete.
* `TauCeti.Perfectoid.AMax.lift`, `TauCeti.Perfectoid.AMax.lift_ofWitt`,
  `TauCeti.Perfectoid.AMax.lift_xiDivP`, `TauCeti.Perfectoid.AMax.ringHom_ext`: universal property
  of `A_max` for `p`-adically complete (resp. separated) target rings.
* `TauCeti.Perfectoid.AMax.map`, `TauCeti.Perfectoid.AMax.map_ofWitt`,
  `TauCeti.Perfectoid.AMax.map_xiDivP`: functoriality of `A_max` for ring homomorphisms sending `ξ`
  into `p * A_max'`.
* `TauCeti.Perfectoid.xiTilde_mem_span_natCast_xi`, `TauCeti.Perfectoid.AMax.frobenius`,
  `TauCeti.Perfectoid.AMax.frobenius_ofWitt`: Frobenius endomorphism on `A_max`.
* `TauCeti.Perfectoid.AMax.theta`, `TauCeti.Perfectoid.AMax.theta_ofWitt`,
  `TauCeti.Perfectoid.AMax.theta_xiDivP`: Fontaine's homomorphism `θ : A_max → A` for a `p`-adically
  complete ring `A` with `θ(ξ) = 0`, sending `ξ / p ↦ 0`.
* `TauCeti.Perfectoid.BMaxPlus`, `TauCeti.Perfectoid.BMaxPlus.map`,
  `TauCeti.Perfectoid.BMaxPlus.map_algebraMap`, `TauCeti.Perfectoid.BMaxPlus.frobenius`,
  `TauCeti.Perfectoid.BMaxPlus.frobenius_algebraMap`, `TauCeti.Perfectoid.BMax`: the localizations
  `B⁺_max = A_max[1/p]` (with functoriality and Frobenius, requiring no `p`-regularity hypothesis)
  and `B_max = B⁺_max[1/μ]`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.Amax`, `New.Period.Amax.xiDivP`,
`New.Period.BPlus`, `New.Period.Bmax`, `New.Period.Amax.exists_lift`, `New.Period.thetaAmax`),
generalized from `O_C♭` to an arbitrary perfect ring `S` of characteristic `p`.
-/

public section

open _root_.WittVector Polynomial

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- The uncompleted affine blowup `W(S)[X] ⧸ (p X - ξ)` used to construct `A_max`. -/
abbrev AMaxPre (ε : S) :=
  AdjoinRoot (C (p : WittVector p S) * X - C (xi p ε))

/-- Colmez's integral period ring `A_max`, defined as the `p`-adic completion of
`W(S)[X] ⧸ (p X - ξ)`. -/
abbrev AMax (ε : S) :=
  AdicCompletion (Ideal.span {(p : AMaxPre p ε)}) (AMaxPre p ε)

namespace AMax

/-- The canonical ring homomorphism `W(S) →+* A_max`. -/
noncomputable def ofWitt (ε : S) : WittVector p S →+* AMax p ε :=
  (algebraMap (AMaxPre p ε) (AMax p ε)).comp (AdjoinRoot.of _)

/-- The distinguished element `ξ / p` in `A_max`, defined as the image of `X`. -/
noncomputable def xiDivP (ε : S) : AMax p ε :=
  algebraMap (AMaxPre p ε) (AMax p ε) (AdjoinRoot.root _)

/-- The defining relation `p * (ξ / p) = ξ` in `A_max`. -/
@[simp]
theorem natCast_mul_xiDivP (ε : S) :
    (p : AMax p ε) * xiDivP p ε = ofWitt p ε (xi p ε) := by
  have h : (p : AMaxPre p ε) * AdjoinRoot.root _ = AdjoinRoot.of _ (xi p ε) := by
    have hroot := AdjoinRoot.eval₂_root (C (p : WittVector p S) * X - C (xi p ε))
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_natCast, sub_eq_zero] at hroot
    exact hroot
  simpa [ofWitt, xiDivP] using congrArg (algebraMap (AMaxPre p ε) (AMax p ε)) h

/-- `A_max` is `p`-adically complete. -/
instance instIsAdicComplete (ε : S) : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) := by
  have hmap : Ideal.map (algebraMap (AMaxPre p ε) (AMax p ε)) (Ideal.span {(p : AMaxPre p ε)}) =
      Ideal.span {(p : AMax p ε)} := by
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : AMaxPre p ε)}) (AMax p ε)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))

/-- Universal property of `A_max`: any ring homomorphism `f : W(S) →+* R` into a `p`-adically
complete ring `R` together with `x : R` satisfying `f (ξ) = p * x` extends to `A_max →+* R`
sending `ξ / p` to `x`. -/
noncomputable def lift (ε : S) {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (f : WittVector p S →+* R) (x : R)
    (hx : f (xi p ε) = (p : R) * x) : AMax p ε →+* R :=
  IsAdicComplete.liftRingHom (Ideal.span {(p : R)})
    (fun n ↦
      (Ideal.Quotient.lift ((Ideal.span {(p : AMaxPre p ε)}) ^ n)
        ((Ideal.Quotient.mk ((Ideal.span {(p : R)}) ^ n)).comp (AdjoinRoot.lift f x (by simp [hx])))
        (fun a ha ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
          rcases ha with ⟨b, rfl⟩
          exact ⟨AdjoinRoot.lift f x (by simp [hx]) b, by simp⟩)).comp
        (AdicCompletion.evalₐ (Ideal.span {(p : AMaxPre p ε)}) n))
    (fun {m n} hle ↦ by
      ext z
      obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {(p : AMaxPre p ε)}) _ z
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk,
        Ideal.Quotient.lift_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq]
      have hcm := c.property hle
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at hcm
      rcases hcm with ⟨b, _, hb⟩
      rw [← map_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨-(AdjoinRoot.lift f x (by simp [hx]) b), by
        rw [smul_eq_mul] at hb
        have hsub : c.val n - c.val m = -((p : AMaxPre p ε) ^ m * b) := by linear_combination hb
        simp only [hsub, map_neg, map_mul, map_pow, map_natCast, mul_neg]⟩)

/-- `AMax.lift` restricts to `f` on `W(S)`. -/
@[simp]
theorem lift_ofWitt (ε : S) {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (f : WittVector p S →+* R) (x : R)
    (hx : f (xi p ε) = (p : R) * x) (a : WittVector p S) :
    lift p ε f x hx (ofWitt p ε a) = f a := by
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : R)}) _ fun n ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    sub_eq_zero, lift, IsAdicComplete.liftRingHom, RingHom.comp_apply, RingHom.coe_coe,
    ← AdicCompletion.evalₐ_of]
  simp [ofWitt]

/-- `AMax.lift` sends `ξ / p` to `x`. -/
@[simp]
theorem lift_xiDivP (ε : S) {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (f : WittVector p S →+* R) (x : R)
    (hx : f (xi p ε) = (p : R) * x) :
    lift p ε f x hx (xiDivP p ε) = x := by
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : R)}) _ fun n ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    sub_eq_zero, lift, IsAdicComplete.liftRingHom, RingHom.comp_apply, RingHom.coe_coe,
    ← AdicCompletion.evalₐ_of]
  simp [xiDivP]

/-- Uniqueness of ring homomorphisms out of `A_max` into a `p`-adically separated target:
two homomorphisms agreeing on `W(S)` and on `ξ / p` are equal. -/
theorem ringHom_ext (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] {g₁ g₂ : AMax p ε →+* R}
    (hW : ∀ a, g₁ (ofWitt p ε a) = g₂ (ofWitt p ε a))
    (hX : g₁ (xiDivP p ε) = g₂ (xiDivP p ε)) : g₁ = g₂ := by
  ext z
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : R)}) _ fun n ↦ ?_)
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {(p : AMaxPre p ε)}) _ z
  set a := c.val n
  have hpre : g₁ (algebraMap (AMaxPre p ε) (AMax p ε) a) =
      g₂ (algebraMap (AMaxPre p ε) (AMax p ε) a) := by
    induction a using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial k r =>
        simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        congr 1
        · exact hW r
        · exact congrArg (· ^ k) hX
  have hker : AdicCompletion.mk (Ideal.span {(p : AMaxPre p ε)}) (AMaxPre p ε) c -
      algebraMap (AMaxPre p ε) (AMax p ε) a ∈
      (Ideal.span {(p : AMaxPre p ε)}) ^ n • (⊤ : Submodule (AMaxPre p ε) (AMax p ε)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hker
  rcases hker with ⟨b, _, hb⟩
  have hsub : g₁ (AdicCompletion.mk _ _ c) - g₂ (AdicCompletion.mk _ _ c) =
      (p : R) ^ n * (g₁ b - g₂ b) := by
    have h1 : g₁ (AdicCompletion.mk _ _ c) - g₁ (algebraMap _ _ a) = (p : R) ^ n * g₁ b := by
      simp only [← map_sub, ← hb, Algebra.smul_def, map_mul, map_pow, map_natCast]
    have h2 : g₂ (AdicCompletion.mk _ _ c) - g₂ (algebraMap _ _ a) = (p : R) ^ n * g₂ b := by
      simp only [← map_sub, ← hb, Algebra.smul_def, map_mul, map_pow, map_natCast]
    linear_combination h1 - h2 + hpre
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hsub, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact ⟨g₁ b - g₂ b, rfl⟩

/-- Functoriality of `A_max`: any ring homomorphism `σ : W(S) →+* W(S')` together with an element
`y : AMax p ε'` satisfying `ofWitt (σ ξ) = p * y` induces a ring homomorphism
`AMax p ε →+* AMax p ε'`. -/
noncomputable def map {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {ε : S} {ε' : S'} (σ : WittVector p S →+* WittVector p S') (y : AMax p ε')
    (hy : ofWitt p ε' (σ (xi p ε)) = (p : AMax p ε') * y) : AMax p ε →+* AMax p ε' :=
  lift p ε ((ofWitt p ε').comp σ) y hy

@[simp]
theorem map_ofWitt {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {ε : S} {ε' : S'} (σ : WittVector p S →+* WittVector p S') (y : AMax p ε')
    (hy : ofWitt p ε' (σ (xi p ε)) = (p : AMax p ε') * y) (a : WittVector p S) :
    map p σ y hy (ofWitt p ε a) = ofWitt p ε' (σ a) :=
  lift_ofWitt p ε _ y hy a

@[simp]
theorem map_xiDivP {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {ε : S} {ε' : S'} (σ : WittVector p S →+* WittVector p S') (y : AMax p ε')
    (hy : ofWitt p ε' (σ (xi p ε)) = (p : AMax p ε') * y) :
    map p σ y hy (xiDivP p ε) = y :=
  lift_xiDivP p ε _ y hy

end AMax

/-- The Frobenius translate `xiTilde = φ(ξ)` lies in `(p, ξ)` in `W(S)`. -/
theorem xiTilde_mem_span_natCast_xi (ε : S) :
    xiTilde p ε ∈ Ideal.span {(p : WittVector p S), xi p ε} := by
  have hcoeff : (xiTilde p ε - (xi p ε) ^ p).coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, xiTilde_eq, WittVector.frobeniusEquiv_apply,
      WittVector.constantCoeff_apply, coeff_frobenius_charP, map_pow,
      WittVector.constantCoeff_apply, sub_self]
  obtain ⟨c, hc⟩ := (coeff_zero_eq_zero_iff_p_dvd p (_root_.frobeniusEquiv S p).surjective _).mp
    hcoeff
  have heq : xiTilde p ε = (p : WittVector p S) * c + (xi p ε) ^ (p - 1) * xi p ε := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    exact eq_add_of_sub_eq hc
  rw [heq]
  exact Ideal.add_mem _
    (Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

namespace AMax

/-- The Frobenius endomorphism on `A_max`, lifting `WittVector.frobeniusEquiv p S`. -/
noncomputable def frobenius (ε : S) : AMax p ε →+* AMax p ε :=
  have hmem := xiTilde_mem_span_natCast_xi p ε
  have hdiv : ∃ y : AMax p ε, ofWitt p ε (frobeniusEquiv p S (xi p ε)) = (p : AMax p ε) * y := by
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨a, b, hab⟩
    refine ⟨ofWitt p ε a + ofWitt p ε b * xiDivP p ε, ?_⟩
    calc ofWitt p ε (frobeniusEquiv p S (xi p ε))
        = ofWitt p ε (a * (p : WittVector p S) + b * xi p ε) := by rw [← xiTilde_eq, ← hab]
      _ = ofWitt p ε a * (p : AMax p ε) + ofWitt p ε b * ((p : AMax p ε) * xiDivP p ε) := by
          simp only [map_add, map_mul, map_natCast, natCast_mul_xiDivP]
      _ = (p : AMax p ε) * (ofWitt p ε a + ofWitt p ε b * xiDivP p ε) := by ring
  map p (frobeniusEquiv p S).toRingHom hdiv.choose hdiv.choose_spec

@[simp]
theorem frobenius_ofWitt (ε : S) (a : WittVector p S) :
    frobenius p ε (ofWitt p ε a) = ofWitt p ε (frobeniusEquiv p S a) :=
  map_ofWitt p _ _ _ a

/-- Fontaine's homomorphism `θ : A_max → A` for a `p`-adically complete ring `A` with `θ(ξ) = 0`,
extending `WittVector.fontaineTheta A p` with `ξ / p ↦ 0`. -/
noncomputable def theta {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : WittVector.fontaineTheta A p (xi p ε) = 0) : AMax p ε →+* A :=
  lift p ε (WittVector.fontaineTheta A p) 0 (by simp [hξ])

@[simp]
theorem theta_ofWitt {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : WittVector.fontaineTheta A p (xi p ε) = 0) (a : WittVector p (PreTilt A p)) :
    theta p ε hξ (ofWitt p ε a) = WittVector.fontaineTheta A p a :=
  lift_ofWitt p ε _ 0 _ a

@[simp]
theorem theta_xiDivP {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : WittVector.fontaineTheta A p (xi p ε) = 0) :
    theta p ε hξ (xiDivP p ε) = 0 :=
  lift_xiDivP p ε _ 0 _

end AMax

/-- Colmez's period ring `B⁺_max = A_max[1/p]`. -/
abbrev BMaxPlus (ε : S) :=
  Localization.Away (p : AMax p ε)

namespace BMaxPlus

/-- Functoriality of `B⁺_max`: any ring homomorphism `g : A_max →+* A_max'` induces a ring
homomorphism `B⁺_max →+* B⁺_max'`, without any `p`-regularity hypothesis. -/
noncomputable def map {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {ε : S} {ε' : S'} (g : AMax p ε →+* AMax p ε') : BMaxPlus p ε →+* BMaxPlus p ε' :=
  IsLocalization.map (BMaxPlus p ε') g (M := Submonoid.powers (p : AMax p ε))
    (T := Submonoid.powers (p : AMax p ε'))
    (Submonoid.powers_le.mpr (by
      simp only [Submonoid.mem_comap, map_natCast]
      exact Submonoid.mem_powers _))

@[simp]
theorem map_algebraMap {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {ε : S} {ε' : S'} (g : AMax p ε →+* AMax p ε') (x : AMax p ε) :
    map p g (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap (AMax p ε') (BMaxPlus p ε') (g x) := by
  simp [map]

/-- The Frobenius endomorphism on `B⁺_max`, induced by `AMax.frobenius`. -/
noncomputable def frobenius (ε : S) : BMaxPlus p ε →+* BMaxPlus p ε :=
  map p (AMax.frobenius p ε)

@[simp]
theorem frobenius_algebraMap (ε : S) (x : AMax p ε) :
    frobenius p ε (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap (AMax p ε) (BMaxPlus p ε) (AMax.frobenius p ε x) :=
  map_algebraMap p (AMax.frobenius p ε) x

end BMaxPlus

/-- Colmez's period ring `B_max = B⁺_max[1/μ]`. -/
abbrev BMax (ε : S) :=
  Localization.Away (algebraMap (AMax p ε) (BMaxPlus p ε) (AMax.ofWitt p ε (mu p ε)))

end TauCeti.Perfectoid
