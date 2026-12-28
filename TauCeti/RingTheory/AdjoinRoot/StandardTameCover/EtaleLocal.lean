/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Abhyankar
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.StrictHenselization
import TauCeti.RingTheory.Etale.IndEtale.IntegralClosure
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Henselian.Strict
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.RamificationInertia.IndEtale
import TauCeti.RingTheory.RegularLocalRing.IndEtale
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.StrictHenselization.AffineResidueField
import TauCeti.RingTheory.StrictHenselization.Noetherian

/-!
# Abhyankar's lemma for a regular divisor on an affine base

Let `R` be a Noetherian ring and `a ∈ R` a nonzerodivisor with `R ⧸ (a)` regular, so that `V(a)` is
a regular divisor on `Spec R`. Let `S` be a finite `R`-algebra which is étale over `R` away from
`a` and is the integral closure of `R` in `S_a`; that is, `Spec S` is the normalization of `Spec R`
in a finite étale cover of the complement of `V(a)`. If `S` is tamely ramified along `a`, then étale
locally at every point of `V(a)` it is obtained by extracting roots of `a`: every prime of `R`
containing `a` has an étale neighbourhood `R'` for which `R' ⊗[R] S` is a finite product of standard
tamely ramified covers `R'[x]/(x^e − a)`, with exponents `e ≥ 1` invertible in `R'`. Moreover `a` is
again a nonzerodivisor in `R'`, with `R' ⧸ (a)` regular.

This is the affine form of Abhyankar's lemma for a regular divisor. The local ring at the point need
not be strictly henselian, unlike in
`TauCeti.isFiniteProductOfStandardTameCovers_of_isTamelyRamifiedAlong`, on which the proof rests.
Tameness cannot be dropped: over `𝔽_p[t]` the Artin–Schreier cover `y^p − y = 1/t` of the complement
of `t = 0` is not tamely ramified along `t`.

## Mathematical overview

Let `p` be a prime containing `a`, let `Ω` be a separable closure of `κ(p)`, and let `H` be the
strict henselization of `R` at `p`, the colimit of the étale neighbourhoods of `R → Ω`.

1. The ring `H` is Noetherian, `a` is a nonzerodivisor in its maximal ideal, and `H ⧸ (a)` is
   regular, being ind-étale over `R ⧸ (a)`.
2. The hypotheses on `S` pass to `H ⊗[R] S`: it is the integral closure of `H` in the finite étale
   `H_a`-algebra `H ⊗[R] S_a`, because ind-étale base change commutes with integral closure, and it
   is tamely ramified along `a`, because ind-étale algebras do not change ramification.
3. By the lemma over a strictly henselian base, `H ⊗[R] S` is a finite product of standard tame
   covers. Such a decomposition already exists over an étale neighbourhood of `p`.

## Main results

* `TauCeti.Algebra.IsTamelyRamifiedAlong.exists_etale_isFiniteProductOfStandardTameCovers`:
  **Abhyankar's lemma** for a regular divisor on an affine base.

## References

* [Stacks Project, Lemma 58.31.5](https://stacks.math.columbia.edu/tag/0EYG).
* [Stacks Project, Lemma 58.31.6](https://stacks.math.columbia.edu/tag/0EYH), for the structure of
  the normalization.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XIII, §5.
-/

public section

open IsLocalRing
open scoped TensorProduct

universe u

namespace TauCeti.Algebra

variable {R S : Type u} [CommRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] {a : R} [IsRegularRing (R ⧸ Ideal.span {a})]

/-- Abhyankar's lemma over the strict henselization `algebra R Ω` of `R` at a prime `p` containing
`a`, for `Ω` a separably closed separable extension of `κ(p)`: there, the base change of a cover
which is tamely ramified along the regular divisor `a` is a finite product of standard tame
covers. -/
private theorem isFiniteProductOfStandardTameCovers_strictHenselization
    (ha : a ∈ nonZeroDivisors R) (Ra Sa : Type u) [CommRing Ra] [Algebra R Ra]
    [IsLocalization.Away a Ra] [CommRing Sa] [Algebra S Sa]
    [IsLocalization.Away (algebraMap R S a) Sa] [Algebra R Sa] [IsScalarTower R S Sa]
    [Algebra Ra Sa] [IsScalarTower R Ra Sa] [Algebra.Etale Ra Sa] [IsIntegralClosure S R Sa]
    (h : IsTamelyRamifiedAlong R S a) (p : Ideal R) [p.IsPrime] (hap : a ∈ p)
    (Ω : Type u) [Field Ω] [Algebra R Ω] [Algebra p.ResidueField Ω]
    [IsScalarTower R p.ResidueField Ω] [Algebra.IsSeparable p.ResidueField Ω] [IsSepClosed Ω] :
    IsFiniteProductOfStandardTameCovers (StrictHenselization.algebra R Ω)
      (StrictHenselization.algebra R Ω ⊗[R] S)
      (algebraMap R (StrictHenselization.algebra R Ω) a) := by
  let H : Type u := StrictHenselization.algebra R Ω
  let f : H := algebraMap R H a
  have : IsStrictlyHenselianLocalRing H :=
    StrictHenselization.isStrictlyHenselianLocalRing_algebra_of_residueField R Ω p
  have : IsSepClosed (ResidueField H) := IsStrictlyHenselianLocalRing.isSepClosed_residueField
  have : IsNoetherianRing H := StrictHenselization.isNoetherianRing_of_residueField R Ω p
  have hf : f ∈ maximalIdeal H := by
    rw [← StrictHenselization.ker_toTarget_eq_maximalIdeal, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      IsScalarTower.algebraMap_apply R p.ResidueField Ω,
      Ideal.algebraMap_residueField_eq_zero.mpr hap, map_zero]
  have hf₀ : f ∈ nonZeroDivisors H := Module.Flat.algebraMap_mem_nonZeroDivisors ha
  have : IsRegularRing (H ⧸ Ideal.span {f}) := by
    have := isRegularRing_quotient_map_of_indEtale H (Ideal.span {a})
    rwa [Ideal.map_span, Set.image_singleton] at this
  -- The cover over `H_f`, written as the base change of `Sa` along `Ra → H_f`.
  let Hf := Localization.Away f
  have hu : IsUnit (algebraMap R Hf a) := by
    rw [IsScalarTower.algebraMap_apply R H Hf]
    exact IsLocalization.Away.algebraMap_isUnit f
  let : Algebra Ra Hf := (IsLocalization.Away.lift a hu).toAlgebra
  have : IsScalarTower R Ra Hf :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq a hu r).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid H (.powers a)) Hf := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have : IsLocalization (Algebra.algebraMapSubmonoid S (.powers a)) Sa := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  have : Module.Finite Ra Sa := .of_isLocalization R S (.powers a)
  have : Algebra.IsPushout R H Ra Hf := Algebra.isPushout_of_isLocalization (.powers a) Ra H Hf
  let e : Hf ⊗[Ra] Sa ≃ₐ[H] H ⊗[R] Sa := Algebra.IsPushout.cancelBaseChangeAlg R H Ra Hf Sa
  -- By ind-étale base change, `H ⊗[R] S` is the integral closure of `H` in it.
  let : Algebra (H ⊗[R] S) (H ⊗[R] Sa) :=
    (Algebra.TensorProduct.map (.id H H) (IsScalarTower.toAlgHom R S Sa)).toAlgebra
  have : IsScalarTower H (H ⊗[R] S) (H ⊗[R] Sa) := .of_algebraMap_eq' <| by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  have hcl : IsIntegralClosure (H ⊗[R] S) H (H ⊗[R] Sa) :=
    IsIntegralClosure.tensorProduct_of_indEtale S
  let : Algebra (H ⊗[R] S) (Hf ⊗[Ra] Sa) :=
    ((e.symm : H ⊗[R] Sa →+* Hf ⊗[Ra] Sa).comp (algebraMap _ _)).toAlgebra
  have halg (x : H ⊗[R] S) : algebraMap (H ⊗[R] S) (Hf ⊗[Ra] Sa) x =
      e.symm (algebraMap (H ⊗[R] S) (H ⊗[R] Sa) x) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.coe_coe]
  have : IsScalarTower H (H ⊗[R] S) (Hf ⊗[Ra] Sa) := .of_algebraMap_eq fun x ↦ by
    rw [halg, ← IsScalarTower.algebraMap_apply, e.symm.commutes]
  have : IsIntegralClosure (H ⊗[R] S) H (Hf ⊗[Ra] Sa) :=
    IsIntegralClosure.of_ringEquiv hcl (.refl _) (.refl _) e.symm.toRingEquiv
      (fun r ↦ e.symm.commutes r) fun x ↦ (halg x).symm
  exact isFiniteProductOfStandardTameCovers_of_isTamelyRamifiedAlong hf hf₀ Hf (Hf ⊗[Ra] Sa)
    (h.tensorProduct_of_indEtale H)

/-- **Abhyankar's lemma for a regular divisor**, affine form. Let `R` be a Noetherian ring and `a` a
nonzerodivisor with `R ⧸ (a)` regular. Let `S` be a finite `R`-algebra such that `S_a` is étale over
`R_a` and `S` is the integral closure of `R` in `S_a`; here `Ra` and `Sa` are any models of the
localizations. If `S` is tamely ramified along `a`, then every prime `p` of `R` containing `a` has
an étale neighbourhood `R'`, with a prime `q` over `p`, such that `a` is a nonzerodivisor in `R'`
with `R' ⧸ (a)` regular and `R' ⊗[R] S` is a finite product of standard tamely ramified covers
`R'[x]/(x^e − a)`, with exponents `e ≥ 1` invertible in `R'`. -/
@[stacks 0EYG "affine form"]
theorem IsTamelyRamifiedAlong.exists_etale_isFiniteProductOfStandardTameCovers
    (ha : a ∈ nonZeroDivisors R) (Ra Sa : Type u) [CommRing Ra] [Algebra R Ra]
    [IsLocalization.Away a Ra] [CommRing Sa] [Algebra S Sa]
    [IsLocalization.Away (algebraMap R S a) Sa] [Algebra R Sa] [IsScalarTower R S Sa]
    [Algebra Ra Sa] [IsScalarTower R Ra Sa] [Algebra.Etale Ra Sa] [IsIntegralClosure S R Sa]
    (h : IsTamelyRamifiedAlong R S a) (p : Ideal R) [p.IsPrime] (hap : a ∈ p) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'), Algebra.Etale R R' ∧
      (∃ q : Ideal R', q.IsPrime ∧ q.LiesOver p) ∧
      algebraMap R R' a ∈ nonZeroDivisors R' ∧
      IsRegularRing (R' ⧸ Ideal.span {algebraMap R R' a}) ∧
      IsFiniteProductOfStandardTameCovers R' (R' ⊗[R] S) (algebraMap R R' a) := by
  let Ω := SeparableClosure p.ResidueField
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨B, hB⟩ := StrictHenselization.exists_neighbourhood_isFiniteProductOfStandardTameCovers
    (isFiniteProductOfStandardTameCovers_strictHenselization ha Ra Sa h p hap Ω)
  have hreg := isRegularRing_quotient_map_of_smooth (S := B.obj.left) (Ideal.span {a})
  rw [Ideal.map_span, Set.image_singleton] at hreg
  exact ⟨B.obj.left, inferInstance, inferInstance, inferInstance,
    ⟨RingHom.ker (B.point : B.obj.left →+* Ω), RingHom.ker_isPrime _,
      ⟨B.point.comap_ker_eq_of_residueField.symm⟩⟩,
    Module.Flat.algebraMap_mem_nonZeroDivisors ha, hreg, hB⟩

end TauCeti.Algebra
