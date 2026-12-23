/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.Maps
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

We also record `Ideal.quotientMap_pow_bijective`: for a principal ideal `I = (ξ)` of `R`, if
`f : R →+* S` is surjective modulo `f ξ` and divisibility by `ξ ^ n` descends along `f`, then
`R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective, and `Ideal.quotientMap_bijective_of_eq`, which
transports bijectivity of `Ideal.quotientMap` along an equality of target ideals.

Finally, `Ideal.map_comap_of_quotientMap_surjective` generalises Mathlib's
`Ideal.map_comap_of_surjective`: if `f` is surjective modulo `J S` for an ideal `J` of `R`, then
every ideal of `S` containing `J S` is extended from its contraction; dually, if `f` is bijective
modulo `J S`, every ideal of `R` containing `J` is the contraction of its extension
(`Ideal.comap_map_of_quotientMap_bijective`). As a consequence, for an algebra `A → B` that is
surjective modulo `I B`, at a prime `Q` of `B` containing `I B`, lying over `p`, the maximal ideal
of `A_p` generates that of `B_Q`
(`Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective`). If `A → B` is surjective
(resp. bijective) modulo `K B` for an ideal `K ≤ pⁿ`, then `A_p ⧸ 𝔪ⁿ → B_Q ⧸ 𝔪ⁿ` is surjective
(resp. bijective) (`Ideal.quotientMap_maximalIdeal_pow_localization_surjective`,
`Ideal.quotientMap_maximalIdeal_pow_localization_bijective`).

Separately, surjectivity and bijectivity modulo an ideal survive base change: if
`R ⧸ J → R' ⧸ J R'` is surjective (resp. bijective), then so is
`A ⧸ J A → (A ⊗[R] R') ⧸ J (A ⊗[R] R')` for every `R`-algebra `A`
(`Ideal.quotientMap_tensorProduct_surjective`, `Ideal.quotientMap_tensorProduct_bijective`).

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

/-- If `f : R →+* S` is bijective modulo `J S` for an ideal `J` of `R`, then every ideal `I` of
`R` containing `J` is the contraction of its extension. For `J = ⊥` this is
`Ideal.comap_map_of_bijective`. -/
theorem comap_map_of_quotientMap_bijective {J I : Ideal R}
    (hf : Function.Bijective (quotientMap (J.map f) f le_comap_map)) (hJ : J ≤ I) :
    (I.map f).comap f = I := by
  refine le_antisymm (fun x hx ↦ ?_) le_comap_map
  -- modulo `J S`, the extension of `I` is the image of `I ⧸ J` under the bijection
  have h : quotientMap (J.map f) f le_comap_map (Quotient.mk J x) ∈
      (I.map (Quotient.mk J)).map (quotientMap (J.map f) f le_comap_map) := by
    rw [quotientMap_mk, map_map, quotientMap_comp_mk, ← map_map]
    exact mem_map_of_mem _ hx
  rwa [← mem_comap, comap_map_of_bijective _ hf, mem_quotient_iff_mem hJ] at h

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

/-- If `A ⧸ K → B ⧸ K B` is surjective and `K B ≤ Q` for a prime `Q` lying over `p`, then every
element of `B` outside `Q` is congruent modulo `K B` to the image of an element outside `p`. -/
private theorem exists_notMem_algebraMap_sub_mem {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {K : Ideal A}
    (hK : Function.Surjective (quotientMap (K.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    {p : Ideal A} {Q : Ideal B} [Q.LiesOver p] (hKQ : K.map (algebraMap A B) ≤ Q) {t : B}
    (ht : t ∉ Q) : ∃ s ∉ p, algebraMap A B s - t ∈ K.map (algebraMap A B) := by
  obtain ⟨s, hs⟩ := hK (Quotient.mk _ t)
  obtain ⟨s, rfl⟩ := Quotient.mk_surjective s
  rw [quotientMap_mk, Quotient.eq] at hs
  refine ⟨s, fun hsp ↦ ht ?_, hs⟩
  rw [over_def Q p, under_def, mem_comap] at hsp
  simpa using sub_mem hsp (hKQ hs)

section Localization

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {K : Ideal A}
  (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)] {n : ℕ}
  {h : IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n ≤
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ n).comap
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q))}

/-- Let `Q` be a prime of `B` lying over `p`, and `K ≤ pⁿ` an ideal of `A` such that
`A ⧸ K → B ⧸ K B` is surjective. Then `A_p ⧸ 𝔪ⁿ → B_Q ⧸ 𝔪ⁿ` is surjective. -/
theorem quotientMap_maximalIdeal_pow_localization_surjective
    (hK : Function.Surjective (quotientMap (K.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    (hKp : K ≤ p ^ n) :
    Function.Surjective (quotientMap (IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ n)
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- modulo the unit ideal, the target is zero
    have : Subsingleton (Localization.AtPrime Q ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 0) :=
      Quotient.subsingleton_iff.2 (by rw [pow_zero, one_eq_top])
    exact Function.surjective_to_subsingleton _
  have hpQ : p.map (algebraMap A B) ≤ Q := by
    rw [over_def Q p, under_def]
    exact map_comap_le
  have hKQ : K.map (algebraMap A B) ≤ Q := (map_mono (hKp.trans (pow_le_self hn.ne'))).trans hpQ
  have hKQn : K.map (algebraMap A B) ≤ Q ^ n :=
    (map_mono hKp).trans (by rw [Ideal.map_pow]; exact pow_right_mono hpQ n)
  -- `b / t ≡ a / s` modulo `K B_Q`, where `a ≡ b` and `s ≡ t` modulo `K B`
  intro y
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
  obtain ⟨a, ha⟩ := hK (Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
  rw [quotientMap_mk, Quotient.eq] at ha
  obtain ⟨s, hs, hst⟩ := exists_notMem_algebraMap_sub_mem (p := p) hK hKQ t.property
  refine ⟨Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime p) a
    (⟨s, hs⟩ : p.primeCompl)), ?_⟩
  rw [quotientMap_mk, Quotient.eq, Localization.AtPrime.algebraMap_eq,
    Localization.localRingHom_mk', ← IsLocalization.mk'_sub, IsLocalization.mk'_mem_iff,
    ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  refine mem_map_of_mem _ (hKQn ?_)
  -- `a t - b s = (a - b) t - b (s - t)`
  have he : algebraMap A B a * t - b * algebraMap A B s =
      (algebraMap A B a - b) * t - b * (algebraMap A B s - t) := by ring
  simp only [he]
  exact sub_mem (mul_mem_right _ _ ha) (mul_mem_left _ _ hst)

/-- Let `Q` be a prime of `B` lying over `p`, and `K ≤ pⁿ` an ideal of `A` such that
`A ⧸ K → B ⧸ K B` is bijective. Then `A_p ⧸ 𝔪ⁿ → B_Q ⧸ 𝔪ⁿ` is injective. -/
theorem quotientMap_maximalIdeal_pow_localization_injective
    (hK : Function.Bijective (quotientMap (K.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    (hKp : K ≤ p ^ n) :
    Function.Injective (quotientMap (IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ n)
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- modulo the unit ideal, the source is zero
    have : Subsingleton (Localization.AtPrime p ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ 0) :=
      Quotient.subsingleton_iff.2 (by rw [pow_zero, one_eq_top])
    exact Function.injective_of_subsingleton _
  have hKQ : K.map (algebraMap A B) ≤ Q := by
    refine (map_mono (hKp.trans (pow_le_self hn.ne'))).trans ?_
    rw [over_def Q p, under_def]
    exact map_comap_le
  -- `Q` is extended from `p`, so `𝔪_Q ^ n` is extended from `p ^ n`
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ n =
      ((p ^ n).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime Q)) := by
    have hQp : p.map (algebraMap A B) = Q := by
      rw [over_def Q p, under_def]
      exact map_comap_of_quotientMap_surjective hK.2 hKQ
    rw [Ideal.map_pow, hQp, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  refine quotientMap_injective' fun x hx ↦ ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
  rw [mem_comap] at hx
  have ha : algebraMap B (Localization.AtPrime Q) (algebraMap A B a) ∈
      ((p ^ n).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime Q)) := by
    rw [← hmax, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime Q),
      ← IsLocalization.mk'_spec (Localization.AtPrime p) a s, map_mul]
    exact mul_mem_right _ _ hx
  rw [IsLocalization.mk'_mem_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl]
  obtain ⟨u, hu, hua⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q) _
      _).1 ha
  obtain ⟨v, hv, hvu⟩ := exists_notMem_algebraMap_sub_mem (p := p) hK.2 hKQ hu
  refine ⟨v, hv, ?_⟩
  -- `v a ≡ u a` modulo `K B`, and `u a ∈ pⁿ B`
  rw [← comap_map_of_quotientMap_bijective hK hKp, mem_comap, map_mul,
    ← sub_add_cancel (algebraMap A B v) u, add_mul]
  exact add_mem (map_mono hKp (mul_mem_right _ _ hvu)) hua

/-- **Infinitesimal neighbourhoods of a point along a map bijective modulo an ideal.** Let `Q` be
a prime of `B` lying over `p`, and `K ≤ pⁿ` an ideal of `A` such that `A ⧸ K → B ⧸ K B` is
bijective, for instance `K = Iⁿ` for an ideal `I ≤ p` along which `A → B` is bijective modulo
powers. Then `A_p ⧸ 𝔪ⁿ → B_Q ⧸ 𝔪ⁿ` is bijective. -/
theorem quotientMap_maximalIdeal_pow_localization_bijective
    (hK : Function.Bijective (quotientMap (K.map (algebraMap A B)) (algebraMap A B) le_comap_map))
    (hKp : K ≤ p ^ n) :
    Function.Bijective (quotientMap (IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ n)
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) h) :=
  ⟨quotientMap_maximalIdeal_pow_localization_injective p Q hK hKp,
    quotientMap_maximalIdeal_pow_localization_surjective p Q hK.2 hKp⟩

end Localization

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

/-- If `R ⧸ J → R' ⧸ J R'` is bijective, then so is its base change
`A ⧸ J A → (A ⊗[R] R') ⧸ J (A ⊗[R] R')`, for every `R`-algebra `A`. -/
theorem quotientMap_tensorProduct_bijective {J : Ideal R}
    (hJ : Function.Bijective
      (quotientMap (J.map (algebraMap R R')) (algebraMap R R') le_comap_map)) :
    Function.Bijective (quotientMap ((J.map (algebraMap R A)).map
      (algebraMap A (A ⊗[R] R'))) (algebraMap A (A ⊗[R] R')) le_comap_map) := by
  refine ⟨quotientMap_injective' fun a ha ↦ ?_, quotientMap_tensorProduct_surjective hJ.2⟩
  -- the `R`-algebra map `R' → R' ⧸ J R' ≅ R ⧸ J → A ⧸ J A`
  let e := RingEquiv.ofBijective _ hJ
  let g : R' →+* A ⧸ J.map (algebraMap R A) :=
    (quotientMap (J.map (algebraMap R A)) (algebraMap R A) le_comap_map).comp
      (e.symm.toRingHom.comp (Quotient.mk _))
  have hg (r : R) : g (algebraMap R R' r) = algebraMap R _ r := by
    have he : e (Quotient.mk J r) = Quotient.mk (J.map (algebraMap R R')) (algebraMap R R' r) := by
      simp [e]
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← he,
      RingEquiv.symm_apply_apply, quotientMap_mk]
    rfl
  -- it extends to `A ⊗[R] R' → A ⧸ J A`, which kills `J (A ⊗[R] R')`
  let φ : A ⊗[R] R' →ₐ[R] A ⧸ J.map (algebraMap R A) :=
    Algebra.TensorProduct.lift (Quotient.mkₐ R _) { g with commutes' := hg }
      fun _ _ ↦ .all _ _
  have hφ (x : A) : φ (algebraMap A (A ⊗[R] R') x) = Quotient.mk _ x := by
    simp [φ, Algebra.TensorProduct.algebraMap_apply]
  have hle : (J.map (algebraMap R A)).map (algebraMap A (A ⊗[R] R')) ≤
      RingHom.ker (φ : A ⊗[R] R' →+* A ⧸ J.map (algebraMap R A)) := by
    refine map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [mem_comap, RingHom.mem_ker, RingHom.coe_coe, hφ, Quotient.eq_zero_iff_mem]
    exact hx
  have := hle ha
  rwa [RingHom.mem_ker, RingHom.coe_coe, hφ, Quotient.eq_zero_iff_mem] at this

end BaseChange

end Ideal
