/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Quotient maps which become bijective modulo an ideal

Let `f : R →+* S` be a ring homomorphism and `K` an ideal of `S` such that `R → S ⧸ K` is
bijective. Then for every ideal `I` of `R`, the map `R ⧸ I → S ⧸ (I S + K)` induced by `f` is
bijective (`Ideal.quotientMap_sup_bijective`): adding the equations of `I` on both sides keeps
the quotients identified.

For example, if `p` is a unit of `R`, then `R → R[t] ⧸ (tp - 1)` is bijective, so
`R ⧸ I ≅ R[t] ⧸ (I, tp - 1)`. The analytic counterpart of this example, on stalks of holomorphic
functions at a point where `p` does not vanish, identifies the stalks of the affine analytic models
of a basic open subset.

The criterion `Ideal.quotientMap_bijective_iff` expresses bijectivity of `R ⧸ I → S ⧸ J` through
elements of `S` and the contraction of `J`.

We also record `Ideal.quotientMap_pow_bijective`: for a principal ideal `I = (ξ)` of `R`, if
`f : R →+* S` is surjective modulo `f ξ` and divisibility by `ξ ^ n` descends along `f`, then
`R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective. If `f ξ` is regular, it suffices that
`R ⧸ I → S ⧸ (f ξ)` is bijective (`Ideal.quotientMap_pow_bijective_of_isRegular`). The lemma
`Ideal.quotientMap_bijective_of_eq` transports bijectivity of `Ideal.quotientMap` along an equality
of target ideals. Homomorphisms that are bijective modulo `I` compose
(`Ideal.quotientMap_comp_bijective`). Conversely, for a composite `ψ ∘ φ` that is bijective modulo
`I`, with `φ` surjective modulo `I`, both `φ` and `ψ` are bijective modulo `I`
(`Ideal.quotientMap_bijective_of_comp_of_surjective`). Bijectivity on quotients is invariant under
ring isomorphisms of the source and of the target that carry the ideals to each other
(`Ideal.quotientMap_bijective_iff_of_ringEquiv`).

Finally, `Ideal.map_comap_of_quotientMap_surjective` generalises Mathlib's
`Ideal.map_comap_of_surjective`: if `f` is surjective modulo `J S` for an ideal `J` of `R`, then
every ideal of `S` containing `J S` is extended from its contraction. In particular, a local
homomorphism of local rings `A → B` that is surjective modulo `𝔪_A B` has `𝔪_A B = 𝔪_B`
(`Ideal.map_maximalIdeal_eq_of_quotientMk_comp_surjective`). As a consequence, for an
algebra `A → B` that is surjective modulo `I B`, at a prime `Q` of `B` containing `I B`, lying over
`p`, the maximal ideal of `A_p` generates that of `B_Q`
(`Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective`), and `A_p` maps onto
`B_Q ⧸ 𝔪_p B_Q`, the residue field of `B_Q`
(`Ideal.quotientMk_map_maximalIdeal_localization_comp_surjective_of_quotientMap_surjective`). If
`f` is bijective modulo `J S`, then moreover every ideal of `R` containing `J` is contracted from
its extension (`Ideal.comap_map_of_quotientMap_bijective`).

Separately, surjectivity modulo an ideal survives base change: if `R ⧸ J → R' ⧸ J R'` is
surjective, then so is `A ⧸ J A → (A ⊗[R] R') ⧸ J (A ⊗[R] R')` for every `R`-algebra `A`
(`Ideal.quotientMap_tensorProduct_surjective`).

## Provenance

`Ideal.quotientMap_pow_bijective` is adapted and generalized from `New.Period.BdRPlus` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {K : Ideal S}

/-- Bijectivity of a map of quotients only depends on the target ideal, not on the way it is
written: this transports bijectivity along an equality of ideals, which `rw` cannot do inside the
proof argument of `Ideal.quotientMap`. -/
theorem quotientMap_bijective_of_eq {I : Ideal R} {K' : Ideal S} (e : K = K')
    {h₁ : I ≤ K.comap f} {h₂ : I ≤ K'.comap f} (h : Function.Bijective (quotientMap K f h₁)) :
    Function.Bijective (quotientMap K' f h₂) := by
  subst e
  exact h

/-- The map `R ⧸ I → S ⧸ K` induced by `f : R →+* S` is bijective if and only if every element of
`S` is congruent modulo `K` to an element of the image of `f` and `I` is the contraction of `K`. -/
theorem quotientMap_bijective_iff {I : Ideal R} {h : I ≤ K.comap f} :
    Function.Bijective (quotientMap K f h) ↔ (∀ y, ∃ x, y - f x ∈ K) ∧ K.comap f = I := by
  rw [Function.Bijective, and_comm]
  refine and_congr ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩ ?_
  · obtain ⟨x, hx⟩ := h (Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    exact ⟨x, Quotient.eq.mp (hx.symm.trans quotientMap_mk)⟩
  · obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := h y
    exact ⟨Quotient.mk _ x, (Quotient.eq.mpr hx).symm⟩
  · rw [quotientMap, injective_lift_iff, ← RingHom.comap_ker, mk_ker]

/-- Bijectivity of a ring homomorphism modulo an ideal `I` only depends on the homomorphism: this
transports it along an equality of homomorphisms, which also changes the extension of `I`. -/
theorem quotientMap_bijective_congr {φ φ' : R →+* S} (e : φ = φ') {I : Ideal R}
    (h : Function.Bijective (quotientMap (I.map φ) φ le_comap_map)) :
    Function.Bijective (quotientMap (I.map φ') φ' le_comap_map) := by
  subst e
  exact h

/-- Let `f : R →+* S` induce a bijection `R ⧸ I → S ⧸ I S`. Then every ideal `J` of `R` containing
`I` is contracted from `S`. The counterpart for the ideals of `S` is
`Ideal.map_comap_of_quotientMap_surjective`. -/
theorem comap_map_of_quotientMap_bijective {I J : Ideal R}
    (h : Function.Bijective (quotientMap (I.map f) f le_comap_map)) (hJ : I ≤ J) :
    (J.map f).comap f = J := by
  have hmap : (J.map f).map (Quotient.mk (I.map f)) =
      (J.map (Quotient.mk I)).map (quotientMap (I.map f) f le_comap_map) := by
    rw [map_map, map_map, quotientMap_comp_mk]
  have hcomap (L : Ideal (S ⧸ I.map f)) : (L.comap (Quotient.mk (I.map f))).comap f =
      (L.comap (quotientMap (I.map f) f le_comap_map)).comap (Quotient.mk I) := by
    rw [comap_comap, comap_comap, quotientMap_comp_mk]
  rw [← comap_map_mk (map_mono hJ), hcomap, hmap, comap_map_of_bijective _ h, comap_map_mk hJ]

/-- Bijectivity of a map of quotients is invariant under ring isomorphisms: if `f : A → B` and
`f' : A' → B'` correspond to each other under `eA : A ≃+* A'` and `eB : B ≃+* B'`, and these carry
the ideals `I` and `J` to `I'` and `J'`, then `A ⧸ I → B ⧸ J` is bijective if and only if
`A' ⧸ I' → B' ⧸ J'` is. -/
theorem quotientMap_bijective_iff_of_ringEquiv {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] {I : Ideal A} {J : Ideal B} {I' : Ideal A'} {J' : Ideal B'}
    {f : A →+* B} {f' : A' →+* B'} (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a, eB (f a) = f' (eA a)) (hI : I.map (eA : A →+* A') = I')
    (hJ : J.map (eB : B →+* B') = J') (H : I ≤ J.comap f) (H' : I' ≤ J'.comap f') :
    Function.Bijective (quotientMap J f H) ↔ Function.Bijective (quotientMap J' f' H') := by
  let qA := quotientEquiv I I' eA hI.symm
  let qB := quotientEquiv J J' eB hJ.symm
  have hq : qB ∘ quotientMap J f H = quotientMap J' f' H' ∘ qA := by
    funext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [qA, qB, h]
  rw [← Function.Bijective.of_comp_iff' qB.bijective, hq,
    Function.Bijective.of_comp_iff _ qA.bijective]

section Comp

variable {T : Type*} [CommRing T] {φ : R →+* S} {ψ : S →+* T} {I : Ideal R}

/-- Modulo `I`, the composite `ψ ∘ φ` is bijective exactly when the composite of the maps
`R ⧸ I → S ⧸ I S → T ⧸ I T` is. -/
theorem quotientMap_comp_bijective_iff :
    Function.Bijective (quotientMap (I.map (ψ.comp φ)) (ψ.comp φ) le_comap_map) ↔
      Function.Bijective (quotientMap ((I.map φ).map ψ) ψ le_comap_map ∘
        quotientMap (I.map φ) φ le_comap_map) := by
  have h : quotientMap ((I.map φ).map ψ) ψ le_comap_map ∘ quotientMap (I.map φ) φ le_comap_map =
      quotientMap ((I.map φ).map ψ) (ψ.comp φ)
        ((le_comap_map (f := φ)).trans (comap_mono le_comap_map)) := by
    funext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp
  rw [h]
  exact ⟨quotientMap_bijective_of_eq (map_map φ ψ).symm,
    quotientMap_bijective_of_eq (map_map φ ψ)⟩

/-- If `φ : R →+* S` induces a bijection `R ⧸ I → S ⧸ I S` and `ψ : S →+* T` induces a bijection
`S ⧸ I S → T ⧸ I T`, then `ψ ∘ φ` induces a bijection `R ⧸ I → T ⧸ I T`. -/
theorem quotientMap_comp_bijective
    (hψ : Function.Bijective (quotientMap ((I.map φ).map ψ) ψ le_comap_map))
    (hφ : Function.Bijective (quotientMap (I.map φ) φ le_comap_map)) :
    Function.Bijective (quotientMap (I.map (ψ.comp φ)) (ψ.comp φ) le_comap_map) :=
  quotientMap_comp_bijective_iff.mpr (hψ.comp hφ)

/-- If `ψ ∘ φ` induces a bijection `R ⧸ I → T ⧸ I T` and `φ : R →+* S` is surjective modulo `I S`,
then `φ` induces a bijection `R ⧸ I → S ⧸ I S` and `ψ` induces a bijection `S ⧸ I S → T ⧸ I T`. -/
theorem quotientMap_bijective_of_comp_of_surjective
    (h : Function.Bijective (quotientMap (I.map (ψ.comp φ)) (ψ.comp φ) le_comap_map))
    (hφ : Function.Surjective (quotientMap (I.map φ) φ le_comap_map)) :
    Function.Bijective (quotientMap (I.map φ) φ le_comap_map) ∧
      Function.Bijective (quotientMap ((I.map φ).map ψ) ψ le_comap_map) :=
  have hc := quotientMap_comp_bijective_iff.mp h
  (hc.2.of_comp.bijective₂_of_injective hφ hc.1).symm

end Comp

/-- If `f : R →+* S` is surjective modulo `J S` for an ideal `J` of `R`, then every ideal `K` of
`S` containing `J S` is extended from its contraction to `R`. For `J = ⊥` this is
`Ideal.map_comap_of_surjective`. -/
theorem map_comap_of_quotientMap_surjective {J : Ideal R}
    (hf : Function.Surjective (quotientMap (J.map f) f le_comap_map)) (hK : J.map f ≤ K) :
    (K.comap f).map f = K := by
  refine le_antisymm map_comap_le fun s hs ↦ ?_
  -- modulo `J S`, the element `s` is the image of some `x ∈ R`, which then lies in `K ∩ R`
  obtain ⟨y, hy⟩ := hf (Ideal.Quotient.mk _ s)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [quotientMap_mk, Ideal.Quotient.eq] at hy
  have hx : x ∈ K.comap f := by
    rw [mem_comap, ← sub_add_cancel (f x) s]
    exact add_mem (hK hy) hs
  have hJ : J.map f ≤ (K.comap f).map f := map_mono (map_le_iff_le_comap.mp hK)
  rw [← sub_sub_cancel (f x) s]
  exact sub_mem (mem_map_of_mem f hx) (hJ hy)

/-- If a local homomorphism `f : A →+* B` of local rings is surjective modulo `𝔪_A B`, then the
maximal ideal of `A` generates that of `B`: this is `Ideal.map_comap_of_quotientMap_surjective`
for `K = 𝔪_B`. -/
theorem map_maximalIdeal_eq_of_quotientMk_comp_surjective {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] {f : A →+* B} [IsLocalHom f]
    (h : Function.Surjective ((Quotient.mk ((IsLocalRing.maximalIdeal A).map f)).comp f)) :
    (IsLocalRing.maximalIdeal A).map f = IsLocalRing.maximalIdeal B := by
  have := map_comap_of_quotientMap_surjective (K := IsLocalRing.maximalIdeal B)
    (Function.Surjective.of_comp (g := Quotient.mk _) (by rwa [← RingHom.coe_comp,
      quotientMap_comp_mk]))
    (map_le_iff_le_comap.mpr (IsLocalRing.maximalIdeal_comap f).ge)
  rwa [IsLocalRing.maximalIdeal_comap] at this

/-- **Adding equations to a presentation.** If `R → S ⧸ K` is bijective, then so is the map
`R ⧸ I → S ⧸ (I S + K)` induced by `f`, for every ideal `I` of `R`. -/
theorem quotientMap_sup_bijective (hf : Function.Bijective ((Ideal.Quotient.mk K).comp f))
    (I : Ideal R) :
    Function.Bijective (Ideal.quotientMap (I.map f ⊔ K) f (le_comap_of_map_le le_sup_left)) := by
  refine ⟨quotientMap_injective' fun a ha ↦ ?_, fun b ↦ ?_⟩
  · -- Modulo `K`, the image of `a` lies in the image of `I`; reduction modulo `K` is bijective.
    have h := mem_map_of_mem (Ideal.Quotient.mk K) (mem_comap.mp ha)
    rw [map_sup, map_quotient_self, sup_bot_eq, map_map] at h
    rwa [← comap_map_of_bijective _ hf (I := I)]
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, ha⟩ := hf.2 (Ideal.Quotient.mk K b)
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [quotientMap_mk, Ideal.Quotient.eq]
    exact mem_sup_right (Ideal.Quotient.eq.mp ha)

/-- If `f : R →+* S` is surjective modulo `f ξ`, `I = (ξ)`, and divisibility by `ξ ^ n` descends
along `f`, then the induced quotient map `R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective. -/
theorem quotientMap_pow_bijective (f : R →+* S) {I : Ideal R} {ξ : R} (hI : I = span {ξ})
    (hsurj : ∀ y : S, ∃ x : R, f ξ ∣ y - f x) (n : ℕ)
    (hdvd : ∀ x : R, f ξ ^ n ∣ f x → ξ ^ n ∣ x) :
    Function.Bijective (Ideal.quotientMap (I := I ^ n) (span {f ξ} ^ n) f (by
      rw [hI, span_singleton_pow, span_singleton_pow, span_singleton_le_iff_mem, mem_comap,
        mem_span_singleton, map_pow])) := by
  subst hI
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, ?_⟩
  · rw [mem_comap, span_singleton_pow, mem_span_singleton] at hx
    rw [span_singleton_pow, mem_span_singleton]
    exact hdvd x hx
  · have hmap : (span {ξ}).map f = span {f ξ} := by rw [map_span, Set.image_singleton]
    have h1 : Function.Surjective ((Ideal.Quotient.mk ((span {ξ}).map f)).comp f) := fun q ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨x, ?_⟩
      rw [RingHom.comp_apply, eq_comm, Ideal.Quotient.eq, hmap, mem_span_singleton]
      exact hx
    have hn := Ideal.mk_map_pow_comp_surjective h1 n
    rw [hmap] at hn
    intro q
    obtain ⟨x, hx⟩ := hn q
    exact ⟨Ideal.Quotient.mk _ x, by rwa [Ideal.quotientMap_mk]⟩

/-- **Bijectivity modulo the powers of a regular element may be checked modulo the element.** If
`f ξ` is regular and the map `R ⧸ (ξ) → S ⧸ (f ξ)` induced by `f : R →+* S` is bijective, then so is
`R ⧸ (ξ) ^ n → S ⧸ (f ξ) ^ n` for every `n`. -/
theorem quotientMap_pow_bijective_of_isRegular (f : R →+* S) {I : Ideal R} {J : Ideal S} {ξ : R}
    (hI : I = span {ξ}) (hJ : J = span {f ξ}) (hξ : IsRegular (f ξ)) {hIJ : I ≤ J.comap f}
    (h : Function.Bijective (quotientMap J f hIJ)) (n : ℕ) {hn : I ^ n ≤ (J ^ n).comap f} :
    Function.Bijective (quotientMap (J ^ n) f hn) := by
  subst hI hJ
  refine quotientMap_pow_bijective f rfl (fun y ↦ ?_) n fun x ↦
    TauCeti.pow_dvd_of_map_pow_dvd f hξ fun a ha ↦ ?_
  · obtain ⟨x, hx⟩ := h.2 (Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    rw [quotientMap_mk, eq_comm, Quotient.eq, mem_span_singleton] at hx
    exact ⟨x, hx⟩
  · rw [← mem_span_singleton, ← Quotient.eq_zero_iff_mem] at ha ⊢
    exact h.1 (by rw [quotientMap_mk, ha, map_zero])

/-- If `A ⧸ I → B ⧸ IB` is surjective, then at a prime `Q` of `B` containing `IB`, lying over
`p`, the maximal ideal of `A_p` generates the maximal ideal of `B_Q`. -/
theorem map_maximalIdeal_localization_eq_of_quotientMap_surjective {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] {I : Ideal A}
    (hI : Function.Surjective
      (quotientMap (I.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)]
    (hQ : I.map (algebraMap A B) ≤ Q) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal,
    map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A B, ← map_map,
    over_def Q p, under_def, map_comap_of_quotientMap_surjective hI hQ]

/-- If `A ⧸ I → B ⧸ IB` is surjective, then at a prime `Q` of `B` containing `IB`, every element
of `B_Q` is congruent modulo `𝔪_p B_Q` to an element of the image of `A_p`, for any prime `p` of
`A` with `A → A_p → B_Q` the localization map of `B`. When `Q` lies over `p`, `𝔪_p B_Q` is the
maximal ideal of `B_Q` (`Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective`), so
this says that `B_Q` has the residue field of `A_p`; otherwise `𝔪_p B_Q = B_Q`. -/
theorem quotientMk_map_maximalIdeal_localization_comp_surjective_of_quotientMap_surjective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A}
    (hI : Function.Surjective
      (quotientMap (I.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)]
    (hQ : I.map (algebraMap A B) ≤ Q) :
    Function.Surjective ((Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)))).comp
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q))) := by
  -- `A ∖ p` maps to units of `B_Q`, so `Q ∩ A ⊆ p`; if this is strict, then `𝔪_p B_Q = B_Q`.
  have hunit (a : A) : IsUnit (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)
      (algebraMap A _ a)) ↔ algebraMap A B a ∈ Q.primeCompl := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B,
      IsLocalization.AtPrime.isUnit_to_map_iff _ Q]
  obtain hlt | hp := (show Q.under A ≤ p from fun a ha ↦ by_contra fun hap ↦ (hunit a).mp
    (((IsLocalization.AtPrime.isUnit_to_map_iff _ p a).mpr hap).map _) ha).lt_or_eq
  · obtain ⟨a, hap, haQ⟩ := exists_mem_notMem_of_lt hlt
    have := Quotient.subsingleton_iff.mpr (eq_top_of_isUnit_mem _ (mem_map_of_mem _
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p a).mpr hap)) ((hunit a).mpr haQ))
    exact fun z ↦ ⟨0, Subsingleton.elim _ _⟩
  have : Q.LiesOver p := ⟨hp.symm⟩
  -- Every element of `B` is congruent modulo `Q` to an element of the image of `A`.
  have hlift (b : B) : ∃ a : A, algebraMap A B a - b ∈ Q := by
    obtain ⟨⟨a⟩, hy⟩ := hI (Quotient.mk _ b)
    exact ⟨a, hQ (Quotient.eq.mp hy)⟩
  intro z
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl w
  -- Approximate `b / s` by `a / t` with `a ≡ b` and `t ≡ s` modulo `Q`; then `t ∉ p`.
  obtain ⟨a, ha⟩ := hlift b
  obtain ⟨t, ht⟩ := hlift s
  have htQ : algebraMap A B t ∉ Q := fun h ↦ s.property (by simpa using Q.sub_mem h ht)
  have htp : t ∉ p := fun h ↦ htQ (hp.ge h)
  refine ⟨IsLocalization.mk' (Localization.AtPrime p) a (⟨t, htp⟩ : p.primeCompl), ?_⟩
  rw [RingHom.comp_apply, Quotient.eq,
    map_maximalIdeal_localization_eq_of_quotientMap_surjective hI p Q hQ]
  -- After multiplying by the unit `s t`, the difference is the image of an element of `Q`.
  set u : Localization.AtPrime Q := algebraMap B _ (s * algebraMap A B t)
  have hu : IsUnit u :=
    IsLocalization.map_units (M := Q.primeCompl) _ ⟨_, Q.primeCompl.mul_mem s.property htQ⟩
  have h1 : algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)
      (IsLocalization.mk' (Localization.AtPrime p) a (⟨t, htp⟩ : p.primeCompl)) *
        algebraMap B _ (algebraMap A B t) = algebraMap B _ (algebraMap A B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime Q) t,
      IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime Q) a,
      ← map_mul, IsLocalization.mk'_spec]
  have h2 : IsLocalization.mk' (Localization.AtPrime Q) b s * algebraMap B _ s =
      algebraMap B _ b := IsLocalization.mk'_spec _ _ _
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.mul_unit_mem_iff_mem _ hu]
  have h3 : (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)
      (IsLocalization.mk' (Localization.AtPrime p) a (⟨t, htp⟩ : p.primeCompl)) -
        IsLocalization.mk' (Localization.AtPrime Q) b s) * u =
      algebraMap B _ ((algebraMap A B a - b) * s - b * (algebraMap A B t - s)) := by
    simp only [u, map_mul, map_sub]
    linear_combination (algebraMap B (Localization.AtPrime Q) s) * h1 -
      (algebraMap B (Localization.AtPrime Q) (algebraMap A B t)) * h2
  rw [h3]
  exact Ideal.mem_map_of_mem _ (Q.sub_mem (Q.mul_mem_right _ ha) (Q.mul_mem_left _ ht))

section BaseChange

open TensorProduct

variable {R R' A : Type*} [CommRing R] [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A]

/-- If `R ⧸ J → R' ⧸ J R'` is surjective, then so is its base change
`A ⧸ J A → (A ⊗[R] R') ⧸ J (A ⊗[R] R')`, for every `R`-algebra `A`. -/
theorem quotientMap_tensorProduct_surjective {J : Ideal R}
    (hJ : Function.Surjective
      (quotientMap (J.map (algebraMap R R')) (algebraMap R R') le_comap_map)) :
    Function.Surjective (quotientMap ((J.map (algebraMap R A)).map
      (algebraMap A (A ⊗[R] R'))) (algebraMap A (A ⊗[R] R')) le_comap_map) := by
  have hmap : (J.map (algebraMap R A)).map (algebraMap A (A ⊗[R] R')) =
      (J.map (algebraMap R R')).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A)).toRingHom := by
    rw [map_map, map_map, ← IsScalarTower.algebraMap_eq]
    congr 1
    ext r
    simp [Algebra.TensorProduct.algebraMap_apply]
  -- Every element of `A ⊗[R] R'` lies in the image of `A` modulo `J (A ⊗[R] R')`.
  suffices H : ∀ x : A ⊗[R] R', ∃ a : A, algebraMap A (A ⊗[R] R') a - x ∈
      (J.map (algebraMap R A)).map (algebraMap A (A ⊗[R] R')) by
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := H x
    exact ⟨Quotient.mk _ a, by rw [quotientMap_mk, Quotient.eq]; exact ha⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a r' =>
    obtain ⟨y, hy⟩ := hJ (Quotient.mk _ r')
    obtain ⟨r, rfl⟩ := Quotient.mk_surjective y
    rw [quotientMap_mk, Quotient.eq] at hy
    refine ⟨r • a, ?_⟩
    -- `r • a ⊗ 1 - a ⊗ r' = (a ⊗ 1) (1 ⊗ (r - r'))`, and `r - r' ∈ J R'`.
    have h : algebraMap A (A ⊗[R] R') (r • a) - a ⊗ₜ r' =
        (a ⊗ₜ 1) * Algebra.TensorProduct.includeRight (algebraMap R R' r - r') := by
      simp [mul_sub, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one r,
        tmul_sub, tmul_smul, smul_tmul']
    rw [h, hmap]
    exact mul_mem_left _ _ (mem_map_of_mem _ hy)
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem ha hb

end BaseChange

end Ideal
