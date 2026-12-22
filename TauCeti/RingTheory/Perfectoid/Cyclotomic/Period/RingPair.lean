/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic

/-!
# Period ring pairs

For a perfect ring `B` of characteristic `p` with a cyclotomic element `ε : B` and Witt ring
`A_inf = WittVector p B`, a *period ring pair* `(Λ, K)` consists of:

* an `A_inf`-algebra `Λ` that is `p`-torsion-free (`IsRegular (p : Λ)`) and `p`-adically complete
  (`IsAdicComplete (Ideal.span {(p : Λ)}) Λ`), with `p` dividing the image of `ξ = xi p ε` in `Λ`;
* a `Λ`-algebra `K` in which the image of `φ⁻¹(μ)` is a unit.

The motivating example is `(O_C, ℂ_p)` with `A_inf = W(O_C♭) → O_C` given by Fontaine's map `θ`
(`TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`, instantiated for `(𝓞_ℂ_[p], ℂ_[p])` in
`TauCeti/RingTheory/Perfectoid/Cyclotomic/Period/PadicComplex.lean`), where `θ(ξ) = 0` and
`θ(φ⁻¹(μ)) = ζ - 1 ≠ 0` is a unit of `ℂ_p`. On the mod-`p` reduction `B ⊗_{A_inf} Λ`, whenever `p`
divides the image of `ξ` in `Λ`, the class `constantCoeff (xi p ε)` (corresponding to `p♭`) acts as
zero (`TauCeti.Perfectoid.constantCoeff_xi_smul_eq_zero_of_dvd`).

## Main definitions and results

* `TauCeti.Perfectoid.IsPeriodRingPair`: the period ring pair predicate on `(Λ, K)` over
  `WittVector p B` relative to `ε : B`.
* `TauCeti.Perfectoid.map_algebraMap_xi_eq_zero_of_dvd`: if `p` divides the image of `ξ` in `Λ`,
  then any ring homomorphism `f : Λ →+* M` into a ring `M` with `(p : M) = 0` sends `ξ` to `0`.
* `TauCeti.Perfectoid.constantCoeff_xi_smul_eq_zero_of_dvd`: if `p` divides the image of `ξ` in
  `Λ`, then on `B ⊗[WittVector p B] Λ` (with `WittVector p B → B` given by
  `WittVector.constantCoeff`), `WittVector.constantCoeff (xi p ε)` annihilates every element.
* `TauCeti.Perfectoid.IsPeriodRingPair.of_isScalarTower`: pushing `IsPeriodRingPair` forward along
  a `K`-algebra `K'` in a scalar tower `Λ → K → K'`.
* `TauCeti.Perfectoid.IsPeriodRingPair.map_algebraMap_xi_eq_zero`,
  `TauCeti.Perfectoid.IsPeriodRingPair.constantCoeff_xi_smul_eq_zero`: dot-notation corollaries
  for period ring pairs.
* `TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`: any `p`-adically complete domain `A`
  with `¬IsUnit (p : A)`, Fontaine's map `θ : W(A♭) → A`, and a field `K` receiving an injective
  map from `A` forms a period ring pair when `(ε^(1/p))♯` is a primitive `p`-th root of unity.

## Provenance

Adapted and generalized from `New.Variety.IsPeriodRingPair`, `New.Variety.isPeriodRingPair_OC`,
and `New.Variety.IsPeriodRingPair.pFlat_smul_eq_zero` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TensorProduct

namespace TauCeti.Perfectoid

/-- A *period ring pair* `(Λ, K)` over `WittVector p B` (relative to `ε : B`): `Λ` is a
`p`-torsion-free, `p`-adically complete `WittVector p B`-algebra in which `p` divides the image of
`ξ = xi p ε`, and `K` is a `Λ`-algebra in which the image of `φ⁻¹(μ)` is a unit. -/
structure IsPeriodRingPair {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p]
    [PerfectRing B p] (ε : B) (Λ : Type*) [CommRing Λ] [Algebra (WittVector p B) Λ]
    (K : Type*) [CommRing K] [Algebra Λ K] : Prop where
  /-- `p` is regular (a non-zero-divisor) in `Λ`. -/
  isRegular_natCast : IsRegular (p : Λ)
  /-- `Λ` is `p`-adically complete and separated. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : Λ)}) Λ
  /-- `p` divides the image of `ξ = xi p ε` in `Λ`. -/
  dvd_xi : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)
  /-- The image of `φ⁻¹(μ)` in `K` is a unit. -/
  isUnit_frobeniusEquiv_symm_mu : IsUnit (algebraMap Λ K
    (algebraMap (WittVector p B) Λ ((WittVector.frobeniusEquiv p B).symm (mu p ε))))

section Divisibility

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  {ε : B} {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ]

/-- If `p` divides the image of `ξ = xi p ε` in `Λ`, then for any ring homomorphism `f : Λ →+* M`
into a ring `M` in which `p = 0`, the image of `ξ` vanishes. -/
theorem map_algebraMap_xi_eq_zero_of_dvd
    (hdvd : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)) {M : Type*} [CommRing M]
    (f : Λ →+* M) (hpM : (p : M) = 0) :
    f (algebraMap (WittVector p B) Λ (xi p ε)) = 0 := by
  have h : (p : M) ∣ f (algebraMap (WittVector p B) Λ (xi p ε)) := by
    simpa only [map_natCast] using map_dvd f hdvd
  rwa [hpM, zero_dvd_iff] at h

/-- If `p` divides the image of `ξ = xi p ε` in `Λ`, then on the base change `B ⊗[WittVector p B] Λ`
(where `WittVector p B → B` is `WittVector.constantCoeff`), the constant coefficient of `ξ`
annihilates every element. -/
theorem constantCoeff_xi_smul_eq_zero_of_dvd
    (hdvd : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)) [Algebra (WittVector p B) B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (x : B ⊗[WittVector p B] Λ) :
    WittVector.constantCoeff (xi p ε) • x = 0 := by
  have hpT : (p : B ⊗[WittVector p B] Λ) = 0 := by
    have hpB : (p : B) = 0 := CharP.cast_eq_zero B p
    simpa only [map_natCast, map_zero] using
      congrArg (Algebra.TensorProduct.includeLeftRingHom
        (R := WittVector p B) (A := B) (B := Λ)) hpB
  have hzero : algebraMap (WittVector p B) (B ⊗[WittVector p B] Λ) (xi p ε) = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply']
    exact map_algebraMap_xi_eq_zero_of_dvd hdvd
      (Algebra.TensorProduct.includeRight (R := WittVector p B) (A := B) (B := Λ)).toRingHom hpT
  rw [← hcc, algebraMap_smul B, Algebra.smul_def, hzero, zero_mul]

end Divisibility

namespace IsPeriodRingPair

section General

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  {ε : B} {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ]
  {K : Type*} [CommRing K] [Algebra Λ K]

/-- Pushing the unit condition forward along a `K`-algebra `K'` in a scalar tower `Λ → K → K'`
preserves the period ring pair property. -/
theorem of_isScalarTower (h : IsPeriodRingPair ε Λ K) (K' : Type*) [CommRing K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] :
    IsPeriodRingPair ε Λ K' where
  isRegular_natCast := h.isRegular_natCast
  isAdicComplete := h.isAdicComplete
  dvd_xi := h.dvd_xi
  isUnit_frobeniusEquiv_symm_mu := by
    rw [IsScalarTower.algebraMap_apply Λ K K']
    exact h.isUnit_frobeniusEquiv_symm_mu.map (algebraMap K K')

/-- For any ring homomorphism `f : Λ →+* M` into a ring `M` in which `p = 0`, the image of
`ξ = xi p ε` vanishes. -/
theorem map_algebraMap_xi_eq_zero (h : IsPeriodRingPair ε Λ K) {M : Type*} [CommRing M]
    (f : Λ →+* M) (hpM : (p : M) = 0) :
    f (algebraMap (WittVector p B) Λ (xi p ε)) = 0 :=
  map_algebraMap_xi_eq_zero_of_dvd h.dvd_xi f hpM

/-- On the base change `B ⊗[WittVector p B] Λ` (where `WittVector p B → B` is
`WittVector.constantCoeff`), the constant coefficient of `ξ` annihilates every element. -/
theorem constantCoeff_xi_smul_eq_zero (h : IsPeriodRingPair ε Λ K) [Algebra (WittVector p B) B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (x : B ⊗[WittVector p B] Λ) :
    WittVector.constantCoeff (xi p ε) • x = 0 :=
  constantCoeff_xi_smul_eq_zero_of_dvd h.dvd_xi hcc x

end General

/-- Any `p`-adically complete domain `A` with `¬IsUnit (p : A)`, `W(A♭)`-algebra structure given by
Fontaine's map `WittVector.fontaineTheta A p`, and a field `K` receiving an injective ring
homomorphism from `A` (for example `(O_C, ℂ_p)`) forms a period ring pair whenever the sharp
of `ε^(1/p)` is a primitive `p`-th root of unity. -/
theorem of_fontaineTheta {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [Algebra (WittVector p (PreTilt A p)) A]
    (hθ : algebraMap (WittVector p (PreTilt A p)) A = WittVector.fontaineTheta A p)
    (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p)
    (K : Type*) [Field K] [Algebra A K] (hinj : Function.Injective (algebraMap A K)) :
    IsPeriodRingPair ε A K where
  isRegular_natCast := IsRegular.of_ne_zero (have : NeZero p := ⟨hp.out.ne_zero⟩; hε.neZero').out
  isAdicComplete := inferInstance
  dvd_xi := by
    rw [hθ, PreTilt.fontaineTheta_xi_eq_zero ε hε]
    exact dvd_zero _
  isUnit_frobeniusEquiv_symm_mu := by
    rw [hθ, isUnit_iff_ne_zero]
    intro h0
    have hne : WittVector.fontaineTheta A p
        ((WittVector.frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) ≠ 0 :=
      PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε (hε.ne_one hp.out.one_lt)
    exact hne (hinj (h0.trans (map_zero _).symm))

end IsPeriodRingPair

end TauCeti.Perfectoid
