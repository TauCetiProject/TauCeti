/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.AdicCompletion.Twist
public import TauCeti.RingTheory.Etale.FrobeniusLift.Basic

import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.RingTheory.Etale.Twist
import TauCeti.RingTheory.Etale.Weakly.Frobenius
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.RingHom.Etale
import TauCeti.RingTheory.RingHom.Quotient

/-!
# The linearization of the completed étale Frobenius

Let `p` be a prime, `A` a ring with a Frobenius lift `ψ`, and `R` an étale `A`-algebra with `p`-adic
completion `R̂`. The completed étale Frobenius `φ` of `R̂`
(`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`) is `ψ`-semilinear, so it induces an
`A`-algebra homomorphism, its *linearization*,

`(A ⊗_{A,ψ} R̂)^_p → R̂`, `a ⊗ x ↦ a * φ x`,

from the completed twist of `R̂` along `ψ`. This file proves that the linearization is an
isomorphism (`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusLinearization`), although `φ`
itself need be neither injective nor surjective. More generally, let `θ` be any ring endomorphism of
`A`, for instance a power of `ψ` or another Adams operation. For every `n`, the `n`-th iterate of
`φ` induces an isomorphism

`(A ⊗_{A,θψⁿ} R̂)^_p ≃ (A ⊗_{A,θ} R̂)^_p`, `a ⊗ x ↦ a ⊗ φⁿ x`

(`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwistEquiv`). Both are natural in the
pair `(A, R)`, and adding exponents composes them.

By `TauCeti.AlgebraTwist.completionEquiv`, the completed twist of `R̂` is also that of `R`.

## The proof

Modulo `p` the map for `n = 1` is a relative Frobenius, `a ⊗ x ↦ a ⊗ x ^ p`. Both sides are étale
over `A ⧸ p`, and the Frobenius of either side factors through this map, by means of
`a ⊗ x ↦ a ^ p ⊗ x`. Hence it is étale and `p`-radical, so it is an isomorphism
(`Algebra.WeaklyEtale.bijective_algebraMap_of_isPRadical`). Its inverse lifts to the completions
since `R` is formally smooth over `A`, and the lift is an inverse since `R` is formally unramified.
Neither flatness of `ψ` nor torsion-freeness of `A` is needed.

Étaleness cannot be weakened to smoothness: over `ℤ` with `ψ = id`, the Frobenius lift `t ↦ t ^ p`
of the completion of `ℤ[t]` is its own linearization, and `t` is not in its image.

## Main definitions

* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwist`: the homomorphism of completed
  twists of `R̂` induced by an iterate of the completed étale Frobenius.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwistEquiv`: the same as an isomorphism,
  for étale `R`.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusLinearization`: the linearization of an
  iterate of the completed étale Frobenius, as an isomorphism.

## Main results

* `IsFrobeniusLift.quotientMap_mapSemilinear_completedEtaleFrobenius_bijective`: the relative
  Frobenius `a ⊗ x ↦ a ⊗ x ^ p` of `R̂` modulo `p` is bijective for étale `R`.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwist_bijective`: the homomorphism of
  completed twists is bijective for étale `R`.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwist_zero`,
  `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobeniusTwist_comp`,
  `IsFrobeniusLift.completedEtaleFrobeniusLinearization_completedEtaleFrobeniusTwist`:
  exponent zero gives the identity, and adding exponents composes the maps.
* `TauCeti.DeltaRing.IsFrobeniusLift.completionMapRingHom_completedEtaleFrobeniusTwist`,
  `TauCeti.DeltaRing.IsFrobeniusLift.map_completedEtaleFrobeniusLinearization`: naturality for maps
  of pairs `(A, R) → (A', R')`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, §2.7.
* [Stacks Project, Tag 0EBS](https://stacks.math.columbia.edu/tag/0EBS), for the relative Frobenius
  of an étale morphism.
-/

public section

open Function Ideal

namespace TauCeti.DeltaRing.IsFrobeniusLift

variable {p : ℕ} {A R S : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
  {ψ θ τ : A →+* A}

open AlgebraTwist

section Reduction

variable (p) in
/-- Reduction modulo `p`. -/
private abbrev red (T : Type*) [CommRing T] : T →+* T ⧸ span {(p : T)} :=
  Ideal.Quotient.mk _

variable (p θ S) in
/-- The structure map `A ⧸ p → S^(θ) ⧸ p` of the reduction of a twist. -/
private noncomputable abbrev twistStr :
    A ⧸ span {(p : A)} →+* AlgebraTwist θ S ⧸ span {(p : AlgebraTwist θ S)} :=
  quotientMap _ (algebraMap A _) span_natCast_le_comap

/-- The reduction modulo `p` of the twist of an étale algebra is étale over `A ⧸ p`. -/
private theorem etale_twistStr [Algebra.Etale A S] : (twistStr p S θ).Etale :=
  RingHom.Etale.quotientMap (RingHom.etale_algebraMap.mpr inferInstance) (map_span_natCast _ p).symm

/-- The reduction modulo `p` of the twist of the `p`-adic completion of an étale algebra is étale
over `A ⧸ p`: it is the reduction of the twist of the algebra itself. -/
private theorem etale_twistStr_adicCompletion [Algebra.Etale A R] :
    (twistStr p (AdicCompletion (span {(p : R)}) R) θ).Etale := by
  have hb := fun H ↦ quotientMap_map_toAlgHom_adicCompletion_bijective (S := R) θ p 1 (H := H)
  rw [pow_one, pow_one] at hb
  convert (RingHom.Etale.of_bijective (hb span_natCast_le_comap)).comp
    (etale_twistStr (p := p) (S := R) (θ := θ)) using 1
  exact Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ by simp [twistStr])

/-- For a Frobenius lift `ψ` of `A`, the map `a ⊗ x ↦ a ^ p ⊗ x` from the twist along `θ` to that
along `θ ∘ ψ` is a well-defined ring homomorphism modulo `p`. -/
private theorem exists_twist_pow (hψ : IsFrobeniusLift p ψ) (hτ : τ = θ.comp ψ) :
    ∃ v : AlgebraTwist θ S ⧸ span {(p : AlgebraTwist θ S)} →+*
        AlgebraTwist τ S ⧸ span {(p : AlgebraTwist τ S)},
      (∀ a, v (red p _ (algebraMap A _ a)) = red p _ (algebraMap A _ a) ^ p) ∧
      ∀ x, v (red p _ (AlgebraTwist.mk θ S x)) = red p _ (AlgebraTwist.mk τ S x) := by
  subst hτ
  let i := (red p _).comp (algebraMap A (AlgebraTwist (θ.comp ψ) S))
  have hi (f : A →+* A) (a : A) : i (f (ψ a)) = i (f a) ^ p :=
    hψ.map_apply_eq_pow (Ideal.Quotient.natCast_singleton_self p) (i.comp f) a
  let v₀ := liftRingHom θ S (i.comp ψ) ((red p _).comp (AlgebraTwist.mk _ S)) (fun _ _ ↦ .all _ _)
    fun a ↦ by
      rw [RingHom.comp_apply, mk_algebraMap]
      exact (hi θ a).trans (hi (RingHom.id A) (θ a)).symm
  have hv₀ : ∀ x ∈ span {(p : AlgebraTwist θ S)}, v₀ x = 0 := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp hx
    rw [map_mul, map_natCast, Ideal.Quotient.natCast_singleton_self, zero_mul]
  exact ⟨Ideal.Quotient.lift _ v₀ hv₀,
    fun a ↦ (Ideal.Quotient.lift_mk _ _ _).trans
      ((liftRingHom_algebraMap ..).trans (hi (RingHom.id A) a)),
    fun x ↦ (Ideal.Quotient.lift_mk _ _ _).trans (liftRingHom_mk ..)⟩

variable [Fact p.Prime]

/-- An endomorphism of the reduction modulo `p` of a twist is the Frobenius if it is the `p`-th
power map on the scalars and on the elements `1 ⊗ x`. -/
private theorem eq_powRingHom
    {g : AlgebraTwist θ S ⧸ span {(p : AlgebraTwist θ S)} →+*
      AlgebraTwist θ S ⧸ span {(p : AlgebraTwist θ S)}}
    (hA : ∀ a, g (red p _ (algebraMap A _ a)) = red p _ (algebraMap A _ a) ^ p)
    (hS : ∀ x, g (red p _ (AlgebraTwist.mk θ S x)) = red p _ (AlgebraTwist.mk θ S x) ^ p) :
    g = powRingHom _ p (Ideal.Quotient.natCast_singleton_self p) :=
  Ideal.Quotient.ringHom_ext <| AlgebraTwist.ringHom_ext _ _
    (fun a ↦ by simpa only [RingHom.comp_apply, powRingHom_apply] using hA a)
    fun x ↦ by simpa only [RingHom.comp_apply, powRingHom_apply] using hS x

end Reduction

variable [Fact p.Prime] [Algebra.FormallyEtale A R] (hψ : IsFrobeniusLift p ψ)

/-- For the completed étale Frobenius `φ` of `R̂`, the homomorphism of twists of `R̂` given by
`a ⊗ x ↦ a ⊗ φ x` is `p`-radical modulo `p`. -/
private theorem isPRadical_quotientMap_mapSemilinear (hτ : τ = θ.comp ψ) :
    IsPRadical (quotientMap (span {(p : AlgebraTwist θ (AdicCompletion (span {(p : R)}) R))})
      (mapSemilinear hτ (hψ.completedEtaleFrobenius R)
        hψ.completedEtaleFrobenius_algebraMap).toRingHom span_natCast_le_comap) p := by
  set S := AdicCompletion (span {(p : R)}) R
  let L := quotientMap (span {(p : AlgebraTwist θ S)}) (mapSemilinear hτ
    (hψ.completedEtaleFrobenius R) hψ.completedEtaleFrobenius_algebraMap).toRingHom
    (span_natCast_le_comap (n := p))
  have hLA (a : A) : L (red p _ (algebraMap A _ a)) = red p _ (algebraMap A _ a) :=
    quotientMap_mk.trans (congrArg _ (AlgHom.commutes _ a))
  have hLS (x : S) : L (red p _ (AlgebraTwist.mk τ S x)) =
      red p _ (AlgebraTwist.mk θ S (hψ.completedEtaleFrobenius R x)) :=
    quotientMap_mk.trans (congrArg _ (mapSemilinear_mk hτ _ _ x))
  have hφ (σ : A →+* A) (x : S) : red p _ (AlgebraTwist.mk σ S (hψ.completedEtaleFrobenius R x)) =
      red p _ (AlgebraTwist.mk σ S x) ^ p :=
    (hψ.isFrobeniusLift_completedEtaleFrobenius R).map_apply_eq_pow
      (Ideal.Quotient.natCast_singleton_self p) ((red p _).comp (AlgebraTwist.mk σ S)) x
  -- The Frobenius of either side factors through `L`, by means of `a ⊗ x ↦ a ^ p ⊗ x`.
  obtain ⟨v, hvA, hvS⟩ := exists_twist_pow (S := S) hψ hτ
  have hLv : L.comp v = powRingHom _ p (Ideal.Quotient.natCast_singleton_self p) :=
    eq_powRingHom (fun a ↦ by rw [RingHom.comp_apply, hvA, map_pow, hLA])
      fun x ↦ by rw [RingHom.comp_apply, hvS, hLS, hφ]
  have hvL : v.comp L = powRingHom _ p (Ideal.Quotient.natCast_singleton_self p) :=
    eq_powRingHom (fun a ↦ by rw [RingHom.comp_apply, hLA, hvA])
      fun x ↦ by rw [RingHom.comp_apply, hLS, hvS, hφ]
  suffices IsPRadical L p from this
  refine ⟨fun x ↦ ⟨1, v x, ?_⟩, fun x hx ↦ mem_pNilradical.mpr ⟨1, ?_⟩⟩
  · simpa using congr($hLv x)
  · simpa [RingHom.mem_ker.mp hx] using congr($hvL x).symm

variable (R) in
/-- For the completed étale Frobenius `φ` of the `p`-adic completion `R̂` of `R` and an endomorphism
`θ` of `A`, the `A`-algebra homomorphism `(A ⊗_{A,θψⁿ} R̂)^_p → (A ⊗_{A,θ} R̂)^_p` of completed
twists which sends `a ⊗ x` to `a ⊗ φⁿ x`. The index `τ = θ ∘ ψⁿ` of the source is a separate
variable, so that composites and reindexings need no casts. -/
noncomputable def completedEtaleFrobeniusTwist (n : ℕ) (hτ : τ = θ.comp (ψ ^ n)) :
    Completion (AdicCompletion (span {(p : R)}) R) τ p →ₐ[A]
      Completion (AdicCompletion (span {(p : R)}) R) θ p :=
  AdicCompletion.mapₐ (mapSemilinear hτ (hψ.completedEtaleFrobenius R ^ n) fun a ↦ by simp)
    span_natCast_le_comap

/-- On the uncompleted twist, the homomorphism of completed twists is
`TauCeti.AlgebraTwist.mapSemilinear` for `φⁿ`. -/
@[simp]
theorem completedEtaleFrobeniusTwist_algebraMap_algebraTwist (n : ℕ) (hτ : τ = θ.comp (ψ ^ n))
    (y : AlgebraTwist τ (AdicCompletion (span {(p : R)}) R)) :
    hψ.completedEtaleFrobeniusTwist R n hτ (algebraMap _ (Completion _ τ p) y) =
      algebraMap _ (Completion _ θ p)
        (mapSemilinear hτ (hψ.completedEtaleFrobenius R ^ n) (fun a ↦ by simp) y) := by
  simp only [completedEtaleFrobeniusTwist, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self_apply, AdicCompletion.mapₐ_of]

/-- The homomorphism of completed twists sends `1 ⊗ x` to `1 ⊗ φⁿ x`. -/
@[simp]
theorem completedEtaleFrobeniusTwist_completionMk (n : ℕ) (hτ : τ = θ.comp (ψ ^ n))
    (x : AdicCompletion (span {(p : R)}) R) :
    hψ.completedEtaleFrobeniusTwist R n hτ (completionMk _ τ p x) =
      completionMk _ θ p ((hψ.completedEtaleFrobenius R)^[n] x) := by
  rw [← algebraMap_mk_eq_completionMk, completedEtaleFrobeniusTwist_algebraMap_algebraTwist,
    mapSemilinear_mk, algebraMap_mk_eq_completionMk, RingHom.coe_pow]

/-- With exponent zero, the map of completed twists is the identity. -/
@[simp]
theorem completedEtaleFrobeniusTwist_zero (hθ : θ = θ.comp (ψ ^ 0)) :
    hψ.completedEtaleFrobeniusTwist R 0 hθ = AlgHom.id A _ :=
  completion_algHom_ext fun x ↦ by simp

/-- Adding exponents composes the maps of completed twists. -/
theorem completedEtaleFrobeniusTwist_comp {χ : A →+* A} (m n : ℕ) (hθ : θ = χ.comp (ψ ^ m))
    (hτ : τ = θ.comp (ψ ^ n)) :
    (hψ.completedEtaleFrobeniusTwist R m hθ).comp (hψ.completedEtaleFrobeniusTwist R n hτ) =
      hψ.completedEtaleFrobeniusTwist R (m + n)
        (by rw [hτ, hθ, RingHom.comp_assoc, pow_add, RingHom.mul_def]) :=
  completion_algHom_ext fun x ↦ by simp [iterate_add_apply]

/-- **Naturality of the maps of completed twists.** Let `f : A →+* A'` intertwine `ψ` with `ψ'` and
`θ` with `θ'`, and let `g : R̂ →+* R̂'` be a ring homomorphism over `f`. The maps of completed
twists commute with those induced by `f` and `g`. -/
theorem completionMapRingHom_completedEtaleFrobeniusTwist {A' R' : Type*} [CommRing A']
    [CommRing R'] [Algebra A' R'] [Algebra.FormallyEtale A' R'] {ψ' θ' τ' : A' →+* A'}
    (hψ' : IsFrobeniusLift p ψ') {f : A →+* A'} (hf : Semiconj f ψ ψ')
    (hfθ : ∀ a, f (θ a) = θ' (f a))
    {g : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R')}) R'}
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap A' _ (f a)) (n : ℕ) (hτ : τ = θ.comp (ψ ^ n))
    (hτ' : τ' = θ'.comp (ψ' ^ n))
    (x : Completion (AdicCompletion (span {(p : R)}) R) τ p) :
    completionMapRingHom p f hfθ g hg (hψ.completedEtaleFrobeniusTwist R n hτ x) =
      hψ'.completedEtaleFrobeniusTwist R' n hτ'
        (completionMapRingHom p f (fun a ↦ by simp [hτ, hτ', hfθ, (hf.iterate_right n).eq a])
          g hg x) := by
  have hfτ (a : A) : f (τ a) = τ' (f a) := by
    simp [hτ, hτ', hfθ, (hf.iterate_right n).eq a]
  have hgφ :=
    (hψ.semiconj_completedEtaleFrobenius_of_semiconj hψ' hf (RingHom.ext hg)).iterate_right n
  have key : (completionMapRingHom p f hfθ g hg).comp
        (hψ.completedEtaleFrobeniusTwist R n hτ).toRingHom =
      (hψ'.completedEtaleFrobeniusTwist R' n hτ').toRingHom.comp
        (completionMapRingHom p f hfτ g hg) :=
    completion_ringHom_ext (fun a ↦ by simp) fun x ↦ by simp [hgφ.eq x]
  exact congr($key x)

section Etale

variable {R : Type*} [CommRing R] [Algebra A R] [Algebra.Etale A R]

/-- **The relative Frobenius of an étale algebra is an isomorphism.** For étale `R`, the
homomorphism of twists of `R̂` given by `a ⊗ x ↦ a ⊗ φ x`, which modulo `p` is `a ⊗ x ↦ a ⊗ x ^ p`,
is bijective modulo `p`. Indeed it is `p`-radical, and étale because both sides are étale over
`A ⧸ p`. -/
theorem quotientMap_mapSemilinear_completedEtaleFrobenius_bijective (hτ : τ = θ.comp ψ)
    {H : span {(p : AlgebraTwist τ (AdicCompletion (span {(p : R)}) R))} ≤
      (span {(p : AlgebraTwist θ (AdicCompletion (span {(p : R)}) R))}).comap
        (mapSemilinear hτ (hψ.completedEtaleFrobenius R)
          hψ.completedEtaleFrobenius_algebraMap).toRingHom} :
    Bijective (quotientMap _ (mapSemilinear hτ (hψ.completedEtaleFrobenius R)
      hψ.completedEtaleFrobenius_algebraMap).toRingHom H) := by
  have h := etale_twistStr_adicCompletion (p := p) (R := R) (θ := τ)
  have hL := hψ.isPRadical_quotientMap_mapSemilinear (R := R) hτ
  set L := quotientMap _ (mapSemilinear hτ (hψ.completedEtaleFrobenius R)
    hψ.completedEtaleFrobenius_algebraMap).toRingHom H
  have hL' : L.Etale := by
    refine .of_comp h.formallyUnramified
      (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2) ?_
    convert etale_twistStr_adicCompletion (p := p) (R := R) (θ := θ) using 1
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ by simp [L, twistStr])
  algebraize [L]
  exact Algebra.WeaklyEtale.bijective_algebraMap_of_isPRadical p
    (Ideal.Quotient.natCast_singleton_self p)

/-- The inverse of the homomorphism of twists `a ⊗ x ↦ a ⊗ φ x` modulo `p`, as a homomorphism `g` to
the reduction of the completed twist: it is the identity on scalars, sends `1 ⊗ φ x` to `1 ⊗ x`, and
is a right inverse modulo `p` of the homomorphism of completed twists. -/
private theorem exists_inverse_mod (hτ : τ = θ.comp (ψ ^ 1)) :
    ∃ g : AlgebraTwist θ (AdicCompletion (span {(p : R)}) R) →+*
        Completion (AdicCompletion (span {(p : R)}) R) τ p ⧸
          span {(p : Completion (AdicCompletion (span {(p : R)}) R) τ p)},
      (∀ a, g (algebraMap A _ a) = algebraMap A _ a) ∧
      (∀ x, g (AlgebraTwist.mk θ _ (hψ.completedEtaleFrobenius R x)) =
        red p _ (completionMk _ τ p x)) ∧
      ∀ y z, red p _ z = g y →
        red p _ (hψ.completedEtaleFrobeniusTwist R 1 hτ z) = red p _ (algebraMap _ _ y) := by
  have hτ' : τ = θ.comp ψ := by rwa [pow_one] at hτ
  let L := mapSemilinear hτ' (hψ.completedEtaleFrobenius R) hψ.completedEtaleFrobenius_algebraMap
  let e := RingEquiv.ofBijective _
    (hψ.quotientMap_mapSemilinear_completedEtaleFrobenius_bijective (R := R) hτ'
      (H := span_natCast_le_comap))
  have he (y : AlgebraTwist τ (AdicCompletion (span {(p : R)}) R)) :
      e (red p _ y) = red p _ (L y) := by simp [e, L]
  let ρ := quotientMap (span {(p : Completion (AdicCompletion (span {(p : R)}) R) τ p)})
    (algebraMap (AlgebraTwist τ (AdicCompletion (span {(p : R)}) R)) _)
    (span_natCast_le_comap (n := p))
  have hρ (y : AlgebraTwist τ (AdicCompletion (span {(p : R)}) R)) :
      ρ (e.symm (red p _ (L y))) = red p _ (algebraMap _ _ y) := by
    rw [← he, e.symm_apply_apply, quotientMap_mk]
  refine ⟨(ρ.comp e.symm.toRingHom).comp (red p _), fun a ↦ ?_, fun x ↦ ?_, fun y z h ↦ ?_⟩
  · have := hρ (algebraMap A _ a)
    rwa [L.commutes, ← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap] at this
  · have := hρ (AlgebraTwist.mk τ _ x)
    rwa [mapSemilinear_mk, algebraMap_mk_eq_completionMk] at this
  · obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e.symm (red p _ y))
    have hw' : red p _ (L w) = red p _ y := by rw [← he, hw, e.apply_symm_apply]
    have h : red p _ z = red p _ (algebraMap _ _ w) := by
      rw [← hρ, hw']
      simpa using h
    -- The homomorphisms of completed twists and to the completion preserve congruences modulo `p`.
    let q := span {(p : Completion (AdicCompletion (span {(p : R)}) R) θ p)}
    have h₁ := congr(quotientMap q (hψ.completedEtaleFrobeniusTwist R 1 hτ).toRingHom
      span_natCast_le_comap $h)
    have h₂ := congr(quotientMap q (algebraMap _ _) span_natCast_le_comap $hw')
    simp only [quotientMap_mk] at h₁ h₂
    refine h₁.trans (Eq.trans ?_ h₂)
    simp [L]

/-- The case of exponent one of `completedEtaleFrobeniusTwist_bijective`. -/
private theorem completedEtaleFrobeniusTwist_one_bijective (hτ : τ = θ.comp (ψ ^ 1)) :
    Bijective (hψ.completedEtaleFrobeniusTwist R 1 hτ) := by
  let G := hψ.completedEtaleFrobeniusTwist R 1 hτ
  obtain ⟨g, hgA, hgφ, hgG⟩ := hψ.exists_inverse_mod (R := R) hτ
  -- Lift `g` to a homomorphism `H` in the other direction.
  obtain ⟨H, hH⟩ := exists_completion_algHom (S := R) (θ := θ) (n := p)
    (g.comp ((AlgebraTwist.mk θ _).comp (algebraMap R _))) fun a ↦ by
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A R, mk_algebraMap, hgA]
  have hGH : G.toRingHom.comp H.toRingHom = RingHom.id _ :=
    completion_ringHom_ext_of_formallyUnramified (A := A) (g := G.toRingHom.comp H.toRingHom)
      (RingHom.ext fun a ↦ by simp) fun r ↦ by
        refine (hgG _ _ (hH r)).trans ?_
        rw [RingHom.comp_apply, algebraMap_mk_eq_completionMk, RingHom.id_apply]
  have hHG : H.toRingHom.comp G.toRingHom = RingHom.id _ := by
    refine completion_ringHom_ext_of_formallyUnramified (A := A) (g := H.toRingHom.comp G.toRingHom)
      (RingHom.ext fun a ↦ by simp) fun r ↦ ?_
    have hφ := (hψ.isFrobeniusLift_completedEtaleFrobenius R).map_apply_eq_pow
      (Ideal.Quotient.natCast_singleton_self
        (R := Completion (AdicCompletion (span {(p : R)}) R) τ p) p)
    have h₁ := hφ ((red p _).comp (H.toRingHom.comp (completionMk _ θ p))) (algebraMap R _ r)
    have h₂ := hφ (g.comp (AlgebraTwist.mk θ _)) (algebraMap R _ r)
    have h₃ := hH r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h₁ h₂ h₃ ⊢
    rw [completedEtaleFrobeniusTwist_completionMk, iterate_one, h₁, h₃, ← h₂, hgφ, RingHom.id_apply]
  exact bijective_iff_has_inverse.mpr ⟨H, fun x ↦ congr($hHG x), fun x ↦ congr($hGH x)⟩

/-- **The iterates of the completed étale Frobenius induce isomorphisms of completed twists.** For
an étale `A`-algebra `R`, the homomorphism `a ⊗ x ↦ a ⊗ φⁿ x` from the completed twist of `R̂` along
`θ ∘ ψⁿ` to that along `θ` is bijective. -/
theorem completedEtaleFrobeniusTwist_bijective (n : ℕ) (hτ : τ = θ.comp (ψ ^ n)) :
    Bijective (hψ.completedEtaleFrobeniusTwist R n hτ) := by
  induction n generalizing τ with
  | zero =>
    obtain rfl : τ = θ := by simpa [RingHom.one_def] using hτ
    simpa using bijective_id
  | succ n ih =>
    have h := hψ.completedEtaleFrobeniusTwist_comp (R := R) n 1 rfl
      (hτ.trans (by rw [RingHom.comp_assoc, pow_succ, pow_one, RingHom.mul_def]))
    rw [← h, AlgHom.coe_comp]
    exact (ih rfl).comp (hψ.completedEtaleFrobeniusTwist_one_bijective _)

variable (R) in
/-- The isomorphism `(A ⊗_{A,θψⁿ} R̂)^_p ≃ (A ⊗_{A,θ} R̂)^_p` sending `a ⊗ x` to `a ⊗ φⁿ x`, for an
étale `A`-algebra `R` with `p`-adic completion `R̂` and completed étale Frobenius `φ`. -/
noncomputable def completedEtaleFrobeniusTwistEquiv (n : ℕ) (hτ : τ = θ.comp (ψ ^ n)) :
    Completion (AdicCompletion (span {(p : R)}) R) τ p ≃ₐ[A]
      Completion (AdicCompletion (span {(p : R)}) R) θ p :=
  .ofBijective _ (hψ.completedEtaleFrobeniusTwist_bijective n hτ)

/-- The isomorphism of completed twists is `completedEtaleFrobeniusTwist`. -/
@[simp]
theorem completedEtaleFrobeniusTwistEquiv_apply (n : ℕ) (hτ : τ = θ.comp (ψ ^ n))
    (x : Completion (AdicCompletion (span {(p : R)}) R) τ p) :
    hψ.completedEtaleFrobeniusTwistEquiv R n hτ x = hψ.completedEtaleFrobeniusTwist R n hτ x :=
  (rfl)

/-- The inverse of the isomorphism of completed twists cancels `completedEtaleFrobeniusTwist` on the
left. This is `AlgEquiv.symm_apply_apply` in the simp normal form of
`completedEtaleFrobeniusTwistEquiv_apply`. -/
@[simp]
theorem completedEtaleFrobeniusTwistEquiv_symm_completedEtaleFrobeniusTwist (n : ℕ)
    (hτ : τ = θ.comp (ψ ^ n)) (x : Completion (AdicCompletion (span {(p : R)}) R) τ p) :
    (hψ.completedEtaleFrobeniusTwistEquiv R n hτ).symm
        (hψ.completedEtaleFrobeniusTwist R n hτ x) = x :=
  (AlgEquiv.symm_apply_eq _).mpr (completedEtaleFrobeniusTwistEquiv_apply ..).symm

/-- The inverse of the isomorphism of completed twists cancels `completedEtaleFrobeniusTwist` on the
right. This is `AlgEquiv.apply_symm_apply` in the simp normal form of
`completedEtaleFrobeniusTwistEquiv_apply`. -/
@[simp]
theorem completedEtaleFrobeniusTwist_completedEtaleFrobeniusTwistEquiv_symm (n : ℕ)
    (hτ : τ = θ.comp (ψ ^ n)) (y : Completion (AdicCompletion (span {(p : R)}) R) θ p) :
    hψ.completedEtaleFrobeniusTwist R n hτ
        ((hψ.completedEtaleFrobeniusTwistEquiv R n hτ).symm y) = y := by
  rw [← completedEtaleFrobeniusTwistEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The inverse of the isomorphism of completed twists sends `1 ⊗ φⁿ x` to `1 ⊗ x`. -/
@[simp]
theorem completedEtaleFrobeniusTwistEquiv_symm_completionMk_iterate (n : ℕ)
    (hτ : τ = θ.comp (ψ ^ n)) (x : AdicCompletion (span {(p : R)}) R) :
    (hψ.completedEtaleFrobeniusTwistEquiv R n hτ).symm
        (completionMk _ θ p ((hψ.completedEtaleFrobenius R)^[n] x)) = completionMk _ τ p x :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- The case of exponent one: the inverse sends `1 ⊗ φ x` to `1 ⊗ x`. -/
@[simp]
theorem completedEtaleFrobeniusTwistEquiv_one_symm_completionMk_completedEtaleFrobenius
    (hτ : τ = θ.comp (ψ ^ 1)) (x : AdicCompletion (span {(p : R)}) R) :
    (hψ.completedEtaleFrobeniusTwistEquiv R 1 hτ).symm
        (completionMk _ θ p (hψ.completedEtaleFrobenius R x)) = completionMk _ τ p x :=
  hψ.completedEtaleFrobeniusTwistEquiv_symm_completionMk_iterate 1 hτ x

/-- With exponent zero, the isomorphism of completed twists is the identity. -/
@[simp]
theorem completedEtaleFrobeniusTwistEquiv_zero (hθ : θ = θ.comp (ψ ^ 0)) :
    hψ.completedEtaleFrobeniusTwistEquiv R 0 hθ = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by simp

variable (R) in
/-- **The linearization of the completed étale Frobenius is an isomorphism.** For an étale
`A`-algebra `R` with `p`-adic completion `R̂` and completed étale Frobenius `φ`, the `A`-algebra
isomorphism `(A ⊗_{A,ψⁿ} R̂)^_p ≃ R̂` sending `a ⊗ x` to `a * φⁿ x`. The linearization of `φ` itself
is the case `n = 1`, with `τ = ψ`. -/
noncomputable def completedEtaleFrobeniusLinearization (n : ℕ) (hτ : τ = ψ ^ n) :
    Completion (AdicCompletion (span {(p : R)}) R) τ p ≃ₐ[A] AdicCompletion (span {(p : R)}) R :=
  (hψ.completedEtaleFrobeniusTwistEquiv R (θ := RingHom.id A) n (by rw [hτ, RingHom.id_comp])).trans
    (completionIdEquiv A _ p)

/-- The linearization sends `1 ⊗ x` to `φⁿ x`. -/
@[simp]
theorem completedEtaleFrobeniusLinearization_completionMk (n : ℕ) (hτ : τ = ψ ^ n)
    (x : AdicCompletion (span {(p : R)}) R) :
    hψ.completedEtaleFrobeniusLinearization R n hτ (completionMk _ τ p x) =
      (hψ.completedEtaleFrobenius R)^[n] x := by
  simp [completedEtaleFrobeniusLinearization]

/-- The inverse of the linearization sends `φⁿ x` to `1 ⊗ x`. -/
@[simp]
theorem completedEtaleFrobeniusLinearization_symm_apply_iterate (n : ℕ) (hτ : τ = ψ ^ n)
    (x : AdicCompletion (span {(p : R)}) R) :
    (hψ.completedEtaleFrobeniusLinearization R n hτ).symm
        ((hψ.completedEtaleFrobenius R)^[n] x) = completionMk _ τ p x :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- The case of exponent one: the inverse of the linearization of `φ` sends `φ x` to `1 ⊗ x`. -/
@[simp]
theorem completedEtaleFrobeniusLinearization_one_symm_completedEtaleFrobenius (hτ : τ = ψ ^ 1)
    (x : AdicCompletion (span {(p : R)}) R) :
    (hψ.completedEtaleFrobeniusLinearization R 1 hτ).symm (hψ.completedEtaleFrobenius R x) =
      completionMk _ τ p x :=
  hψ.completedEtaleFrobeniusLinearization_symm_apply_iterate 1 hτ x

/-- With exponent zero, the linearization is the isomorphism `a ⊗ x ↦ a * x` of
`TauCeti.AlgebraTwist.completionIdEquiv`. -/
@[simp]
theorem completedEtaleFrobeniusLinearization_zero (h : RingHom.id A = ψ ^ 0) :
    hψ.completedEtaleFrobeniusLinearization R 0 h = completionIdEquiv A _ p :=
  AlgEquiv.coe_toAlgHom_injective <| completion_algHom_ext fun x ↦ by simp

/-- The linearization is the only `A`-algebra homomorphism sending `1 ⊗ x` to `φⁿ x`. -/
theorem eq_completedEtaleFrobeniusLinearization (n : ℕ) (hτ : τ = ψ ^ n)
    {L : Completion (AdicCompletion (span {(p : R)}) R) τ p →ₐ[A] AdicCompletion (span {(p : R)}) R}
    (hL : ∀ x, L (completionMk _ τ p x) = (hψ.completedEtaleFrobenius R)^[n] x) :
    L = hψ.completedEtaleFrobeniusLinearization R n hτ :=
  completion_algHom_ext fun x ↦ by simp [hL]

/-- Adding exponents composes the linearizations: the linearization of `φ ^ (m + n)` is the
homomorphism of completed twists induced by `φ ^ n` followed by the linearization of `φ ^ m`. -/
theorem completedEtaleFrobeniusLinearization_completedEtaleFrobeniusTwist (m n : ℕ) (hθ : θ = ψ ^ m)
    (hτ : τ = θ.comp (ψ ^ n)) (x : Completion (AdicCompletion (span {(p : R)}) R) τ p) :
    hψ.completedEtaleFrobeniusLinearization R m hθ (hψ.completedEtaleFrobeniusTwist R n hτ x) =
      hψ.completedEtaleFrobeniusLinearization R (m + n)
        (by rw [hτ, hθ, pow_add, RingHom.mul_def]) x := by
  simp only [completedEtaleFrobeniusLinearization, AlgEquiv.trans_apply,
    completedEtaleFrobeniusTwistEquiv_apply]
  exact congr(completionIdEquiv A _ p ($(hψ.completedEtaleFrobeniusTwist_comp m n _ hτ) x))

/-- **Naturality of the linearization.** Let `f : A →+* A'` intertwine `ψ` with `ψ'`, and let
`g : R̂ →+* R̂'` be a ring homomorphism over `f`. The linearizations for `(A, R)` and `(A', R')`
commute with `g` and with the homomorphism `a ⊗ x ↦ f a ⊗ g x` of completed twists. -/
theorem map_completedEtaleFrobeniusLinearization {A' R' : Type*} [CommRing A'] [CommRing R']
    [Algebra A' R'] [Algebra.Etale A' R'] {ψ' τ' : A' →+* A'} (hψ' : IsFrobeniusLift p ψ')
    {f : A →+* A'} (hf : Semiconj f ψ ψ')
    {g : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R')}) R'}
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap A' _ (f a)) (n : ℕ) (hτ : τ = ψ ^ n)
    (hτ' : τ' = ψ' ^ n) (x : Completion (AdicCompletion (span {(p : R)}) R) τ p) :
    g (hψ.completedEtaleFrobeniusLinearization R n hτ x) =
      hψ'.completedEtaleFrobeniusLinearization R' n hτ'
        (completionMapRingHom p f (fun a ↦ by simp [hτ, hτ', (hf.iterate_right n).eq a])
          g hg x) := by
  simp only [completedEtaleFrobeniusLinearization, AlgEquiv.trans_apply,
    completedEtaleFrobeniusTwistEquiv_apply]
  rw [← completionIdEquiv_completionMapRingHom f g hg,
    hψ.completionMapRingHom_completedEtaleFrobeniusTwist hψ' hf (fun _ ↦ rfl) hg]

end Etale

end TauCeti.DeltaRing.IsFrobeniusLift
