/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period

/-!
# Period ring pairs

For a perfect ring `B` of characteristic `p` with a cyclotomic element `ε : B` and Witt ring
`A_inf = WittVector p B`, a *period ring pair* `(Λ, K)` consists of:

* an `A_inf`-algebra `Λ` that is `p`-torsion-free (`IsRegular (p : Λ)`) and `p`-adically complete
  (`IsAdicComplete (Ideal.span {(p : Λ)}) Λ`), with `p` dividing the image of `ξ = xi p ε` in `Λ`;
* a `Λ`-algebra `K` in which the image of `τ = φ⁻¹(μ)` is a unit.

The motivating example is `(O_C, ℂ_p)` with `A_inf = W(O_C♭) → O_C` given by Fontaine's map `θ`
(`TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`), where `θ(ξ) = 0` and `θ(τ) = ζ - 1 ≠ 0`
is a unit of `ℂ_p`. On the mod-`p` reduction `B ⊗_{A_inf} Λ`, the class `constantCoeff (xi p ε)`
(corresponding to `p♭`) acts as zero
(`TauCeti.Perfectoid.IsPeriodRingPair.constantCoeff_xi_smul_eq_zero`).

## Main definitions and results

* `TauCeti.Perfectoid.IsPeriodRingPair`: the period ring pair predicate on `(Λ, K)` over
  `WittVector p B` relative to `ε : B`.
* `TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`: any `p`-adically complete domain `A`
  with `p ≠ 0`, `¬IsUnit (p : A)`, Fontaine's map `θ : W(A♭) → A`, and a field `K` receiving an
  injective map from `A` forms a period ring pair when `(ε^(1/p))♯` is a primitive `p`-th root of
  unity.
* `TauCeti.Perfectoid.IsPeriodRingPair.baseChange`: extending scalars from `K` to a `K`-algebra
  `K'` preserves the period ring pair property.
* `TauCeti.Perfectoid.IsPeriodRingPair.map_xi_eq_zero`: in any `Λ`-algebra `M` with `(p : M) = 0`,
  the image of `ξ` vanishes.
* `TauCeti.Perfectoid.IsPeriodRingPair.constantCoeff_xi_smul_eq_zero`: on `B ⊗[WittVector p B] Λ`
  (with `WittVector p B → B` given by `WittVector.constantCoeff`),
  `WittVector.constantCoeff (xi p ε)` annihilates every element.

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
`ξ = xi p ε`, and `K` is a `Λ`-algebra in which the image of `τ = φ⁻¹(μ)` is a unit. -/
structure IsPeriodRingPair {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p]
    [PerfectRing B p] (ε : B) (Λ : Type*) [CommRing Λ] [Algebra (WittVector p B) Λ]
    (K : Type*) [CommRing K] [Algebra Λ K] : Prop where
  /-- `p` is regular (a non-zero-divisor) in `Λ`. -/
  isRegular_natCast : IsRegular (p : Λ)
  /-- `Λ` is `p`-adically complete and separated. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : Λ)}) Λ
  /-- `p` divides the image of `ξ = xi p ε` in `Λ`. -/
  dvd_xi : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)
  /-- The image of `τ = φ⁻¹(μ)` in `K` is a unit. -/
  isUnit_tau : IsUnit (algebraMap Λ K
    (algebraMap (WittVector p B) Λ ((WittVector.frobeniusEquiv p B).symm (mu p ε))))

namespace IsPeriodRingPair

section General

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  {ε : B} {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ]
  {K : Type*} [CommRing K] [Algebra Λ K]

/-- Extending scalars from `K` to any `K`-algebra `K'` preserves the period ring pair property. -/
theorem baseChange (h : IsPeriodRingPair ε Λ K) (K' : Type*) [CommRing K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] :
    IsPeriodRingPair ε Λ K' where
  isRegular_natCast := h.isRegular_natCast
  isAdicComplete := h.isAdicComplete
  dvd_xi := h.dvd_xi
  isUnit_tau := by
    rw [IsScalarTower.algebraMap_apply Λ K K']
    exact h.isUnit_tau.map (algebraMap K K')

/-- In any `Λ`-algebra `M` in which `p = 0`, the image of `ξ = xi p ε` vanishes. -/
theorem map_xi_eq_zero (h : IsPeriodRingPair ε Λ K) {M : Type*} [CommRing M] [Algebra Λ M]
    (hpM : (p : M) = 0) :
    algebraMap Λ M (algebraMap (WittVector p B) Λ (xi p ε)) = 0 := by
  have hdvd : (p : M) ∣ algebraMap Λ M (algebraMap (WittVector p B) Λ (xi p ε)) := by
    simpa only [map_natCast] using map_dvd (algebraMap Λ M) h.dvd_xi
  rwa [hpM, zero_dvd_iff] at hdvd

/-- On the base change `B ⊗[WittVector p B] Λ` (where `WittVector p B → B` is
`WittVector.constantCoeff`), the constant coefficient of `ξ` annihilates every element. -/
theorem constantCoeff_xi_smul_eq_zero (h : IsPeriodRingPair ε Λ K) [Algebra (WittVector p B) B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (x : B ⊗[WittVector p B] Λ) :
    WittVector.constantCoeff (xi p ε) • x = 0 := by
  have hzero : algebraMap (WittVector p B) (B ⊗[WittVector p B] Λ) (xi p ε) = 0 := by
    have hpT : (p : B ⊗[WittVector p B] Λ) = 0 := by
      have hpB : (p : B) = 0 := CharP.cast_eq_zero B p
      simpa only [map_natCast, map_zero] using
        congrArg (Algebra.TensorProduct.includeLeftRingHom
          (R := WittVector p B) (A := B) (B := Λ)) hpB
    have hcomp : algebraMap (WittVector p B) (B ⊗[WittVector p B] Λ) =
        (Algebra.TensorProduct.includeRight (R := WittVector p B) (A := B) (B := Λ)).toRingHom.comp
          (algebraMap (WittVector p B) Λ) :=
      (Algebra.TensorProduct.includeRight
        (R := WittVector p B) (A := B) (B := Λ)).comp_algebraMap.symm
    have hdvd : (p : B ⊗[WittVector p B] Λ) ∣
        algebraMap (WittVector p B) (B ⊗[WittVector p B] Λ) (xi p ε) := by
      rw [hcomp, RingHom.comp_apply]
      simpa only [map_natCast] using map_dvd
        (Algebra.TensorProduct.includeRight (R := WittVector p B) (A := B) (B := Λ)).toRingHom
        h.dvd_xi
    rwa [hpT, zero_dvd_iff] at hdvd
  rw [← hcc, algebraMap_smul B, Algebra.smul_def, hzero, zero_mul]

end General

/-- Any `p`-adically complete domain `A` with `p ≠ 0`, `¬IsUnit (p : A)`, `W(A♭)`-algebra structure
given by Fontaine's map `WittVector.fontaineTheta A p`, and a field `K` receiving an injective ring
homomorphism from `A` (for example `(O_C, ℂ_p)`) forms a period ring pair whenever the sharp of
`ε^(1/p)` is a primitive `p`-th root of unity. -/
theorem of_fontaineTheta {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [Algebra (WittVector p (PreTilt A p)) A]
    (hθ : algebraMap (WittVector p (PreTilt A p)) A = WittVector.fontaineTheta A p)
    (hpA : (p : A) ≠ 0) (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p)
    (K : Type*) [Field K] [Algebra A K] (hinj : Function.Injective (algebraMap A K)) :
    IsPeriodRingPair ε A K where
  isRegular_natCast := IsRegular.of_ne_zero hpA
  isAdicComplete := inferInstance
  dvd_xi := by
    rw [hθ, PreTilt.fontaineTheta_xi_eq_zero ε hε]
    exact dvd_zero _
  isUnit_tau := by
    rw [hθ, isUnit_iff_ne_zero]
    intro h0
    have hne : WittVector.fontaineTheta A p
        ((WittVector.frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) ≠ 0 :=
      PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε (hε.ne_one hp.out.one_lt)
    exact hne (hinj (h0.trans (map_zero _).symm))

end IsPeriodRingPair

end TauCeti.Perfectoid
