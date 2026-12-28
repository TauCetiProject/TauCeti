/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Module.LocalizedModule.Regular
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Exactness

import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.QuotSMulTop

import TauCeti.RingTheory.Regular.Pair

/-!
# Completions of localizations

This file compares adic completions with localizations, in three settings.

## Principal-adic completion of localization sequences

Suppose `f : M →ₗ[R] N` is localization at `S`, `r` is regular on `M`, and
every denominator is regular on `M / rM`. Then the sequence

`0 → M̂ → N̂ → (N / range f)^hat → 0`

is short exact for `(r)`-adic completion. There are no Noetherian or finite-module
hypotheses. Even injectivity of `f` is unnecessary: regularity modulo `rⁿ` makes
all its reductions injective, so its completion is injective.

For `S = {1, s, s², …}`, the hypotheses are exactly regularity of the pair
`(r, s)` (without a nonzero-quotient condition). In localization/completion
comparisons this is the reason the localization cokernel has no `r`-torsion;
regularity is proved before invoking exactness of completion.

Surjectivity of the completed quotient map is Mathlib's `AdicCompletion.map_surjective`.
The two results here supply injectivity and middle exactness on the native
`AdicCompletion` carrier.

## Flatness of completed localizations

Let `R` be a noetherian ring, `J` an ideal of `R` and `S` a localization of `R` at a submonoid
`M`. The completion `Ŝ` of `S` along `J S` is flat over the completion `R̂` of `R` along `J`.

Write `T` for the localization of `R̂` at the image of `M`. The localization map `S → T` induces
bijections `S ⧸ J ^ n S → T ⧸ J ^ n T` for every `n`, because modulo `J ^ n` both rings are the
localization of `R ⧸ J ^ n` at `M`. Hence `Ŝ` is also the completion of `T` along `J T`. Now `T` is
flat over `R̂`, being a localization, and the completion of `T` is flat over `T`, because `T` is
noetherian.

Completed localizations of this kind are the rings of sections of formal spectra over basic open
sets. For instance, for an open prime `𝔭` of an adic noetherian ring `A` with ideal of definition
`I`, the completion of `A_𝔭` along `I A_𝔭` is flat over every completed localization `A_{f}` with
`f ∉ 𝔭`.

## Inverting units modulo the ideal

Let `S = M⁻¹R` be a localization at a submonoid `M` whose elements are units modulo an ideal `I`.
They stay units modulo every power `I ^ n`, so `R ⧸ I ^ n → S ⧸ I ^ n S` is bijective for all `n`
(`IsLocalization.quotientMap_bijective`), and passing to the inverse limit gives a canonical
`R`-algebra isomorphism `AdicCompletion I R ≃ₐ[R] AdicCompletion (I S) S`, without any Noetherian
or finite-generation hypotheses. For instance, inverting `3` does not change the `2`-adic
completion `ℤ₂` of `ℤ`, whereas inverting `2` kills it.

For a maximal ideal `p` of `R` every element outside `p` is a unit modulo `p`, so for any
localization `Rₚ` of `R` at `p` this gives
`AdicCompletion p R ≃ₐ[R] AdicCompletion (maximalIdeal Rₚ) Rₚ`.

## Main results

* `AdicCompletion.map_span_singleton_injective_of_isLocalizedModule`: principal-adic completion
  of a localization map is injective under the regularity hypotheses above.
* `AdicCompletion.map_span_singleton_exact_of_isLocalizedModule`: principal-adic completion of
  a localization sequence is exact at the localized module.
* `AdicCompletion.flat_mapₐ_of_isLocalization`: the completion of a localization `S` of a
  noetherian ring `R` is flat over the completion of `R`.
* `AdicCompletion.mapₐ_ofId_bijective_of_isLocalization` and
  `AdicCompletion.equivOfIsLocalization`: localizing at elements that are units modulo `I` does not
  change the `I`-adic completion.
* `AdicCompletion.mapₐ_ofId_bijective_of_isMaximal` and
  `AdicCompletion.equivMaximalIdealOfAtPrime`: completing `R` at a maximal ideal `p` agrees
  canonically with completing the localization `Rₚ` at its maximal ideal.

## References

* Douglas–Francis–Henriques–Hill, *Topological Modular Forms*, Chapter 12, §8.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §7.6.
* H. Matsumura, *Commutative Ring Theory*, §8.
-/

public section

namespace AdicCompletion

section LocalizedModule

variable {R : Type*} [CommRing R] (S : Submonoid R)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) [IsLocalizedModule S f] {r : R}

/-- Completion of a localization map is injective if `r` is regular on the
source and all denominators are regular modulo `r`. No injectivity of the
uncompleted map is assumed. -/
theorem map_span_singleton_injective_of_isLocalizedModule (hr : IsSMulRegular M r)
    (hS : ∀ s : S, IsSMulRegular (QuotSMulTop r M) (s : R)) :
    Function.Injective (map (Ideal.span {r}) f) := by
  apply map_injective_of_reduceModIdeal_injective
  intro n
  rw [Ideal.span_singleton_pow]
  have hSn (s : S) : IsSMulRegular (QuotSMulTop (r ^ n) M) (s : R) := by
    have hpair : RingTheory.Sequence.IsWeaklyRegular M [r, (s : R)] := by
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      exact ⟨hr, hS s⟩
    simpa only [pow_one] using hpair.isSMulRegular_quotSMulTop_pow n 1
  have hinj := IsLocalizedModule.quotSMulTop_map_injective S f hSn
  -- Transport from the quotient by `rⁿ M` to the quotient by the ideal `(rⁿ)`.
  -- `reduceModIdeal` and `Ideal.mapQSMulTop` induce the same map on these quotients.
  have h := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq (r ^ n) f)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at h
  rw [Ideal.mapQSMulTop_eq_reduceModIdeal, LinearMap.coe_restrictScalars] at h
  exact (h ▸ hinj.comp (LinearEquiv.injective _)).of_comp

/-- Principal-adic completion is exact at the localized module when the
parameter is regular on the source and denominators are regular modulo it.
Together with `map_span_singleton_injective_of_isLocalizedModule` and
`map_surjective`, this gives a short exact completed localization sequence. -/
theorem map_span_singleton_exact_of_isLocalizedModule (hr : IsSMulRegular M r)
    (hS : ∀ s : S, IsSMulRegular (QuotSMulTop r M) (s : R)) :
    Function.Exact (map (Ideal.span {r}) f)
      (map (Ideal.span {r}) (LinearMap.range f).mkQ) :=
  map_span_singleton_exact_of_isSMulRegular (LinearMap.exact_map_mkQ_range f)
    (LinearMap.range f).mkQ_surjective
    (IsLocalizedModule.isSMulRegular_quotient_range S f hr hS)

end LocalizedModule

section Localization

variable {R : Type*} [CommRing R] (J : Ideal R) (M : Submonoid R) {S : Type*} [CommRing S]
  [Algebra R S] [IsLocalization M S]

/-- The localization of the completion `R̂` of `R` along `J` at the image of `M`. -/
private abbrev LocalizedCompletion : Type _ :=
  Localization (Algebra.algebraMapSubmonoid (AdicCompletion J R) M)

omit [IsLocalization M S] in
/-- The elements of `M` become units in the localization `T` of the completion. -/
private theorem isUnit_algebraMap (m : M) :
    IsUnit (algebraMap R (LocalizedCompletion J M) m) := by
  rw [IsScalarTower.algebraMap_apply R (AdicCompletion J R)]
  exact IsLocalization.map_units _ (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ :
    Algebra.algebraMapSubmonoid (AdicCompletion J R) M)

/-- The localization map `S → T` from the localization of `R` to the localization `T` of its
completion. -/
private noncomputable def toLocalization : S →ₐ[R] LocalizedCompletion J M :=
  IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R _) (isUnit_algebraMap J M)

omit [IsLocalization M S] in
/-- The powers of `J T` are the extensions of the powers of `J R̂`. -/
private theorem map_pow_eq (n : ℕ) : (J.map (algebraMap R (LocalizedCompletion J M))) ^ n =
    ((J ^ n).map (algebraMap R (AdicCompletion J R))).map
      (algebraMap (AdicCompletion J R) (LocalizedCompletion J M)) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_pow]

omit [IsLocalization M S] in
/-- If `x ∈ R̂` is congruent to `r ∈ R` modulo `J ^ n R̂`, their images in `T` are congruent modulo
`J ^ n T`. -/
private theorem algebraMap_sub_algebraMap_mem_map_pow {n : ℕ} {x : AdicCompletion J R} {r : R}
    (hr : x - algebraMap R (AdicCompletion J R) r ∈
      (J ^ n).map (algebraMap R (AdicCompletion J R))) :
    algebraMap R (LocalizedCompletion J M) r -
        algebraMap (AdicCompletion J R) (LocalizedCompletion J M) x ∈
      (J.map (algebraMap R (LocalizedCompletion J M))) ^ n := by
  rw [IsScalarTower.algebraMap_apply R (AdicCompletion J R), ← map_sub, map_pow_eq, ← neg_sub,
    map_neg]
  exact neg_mem (Ideal.mem_map_of_mem _ hr)

variable {J M} in
/-- The localization map `S → T` sends the ideal `J S` into `J T`. -/
private theorem le_comap_toLocalization {K : Ideal S} (hK : J.map (algebraMap R S) = K) :
    K ≤ (J.map (algebraMap R (LocalizedCompletion J M))).comap
      (toLocalization (S := S) J M : S →+* LocalizedCompletion J M) := by
  rw [← hK, ← Ideal.map_le_iff_le_comap, Ideal.map_map_algebraMap]

/-- Modulo `J ^ n`, the localization of `R` and the localization `T` of its completion agree: the
map `S ⧸ J ^ n S → T ⧸ J ^ n T` is bijective. -/
private theorem bijective_quotientMap_toLocalization (hJ : J.FG) {K : Ideal S}
    (hK : J.map (algebraMap R S) = K) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap ((J.map (algebraMap R (LocalizedCompletion J M))) ^ n)
      (toLocalization J M).toRingHom
      ((Ideal.pow_right_mono (le_comap_toLocalization hK) n).trans (Ideal.le_comap_pow _ n))) := by
  refine ⟨Ideal.quotientMap_injective' fun s hs ↦ ?_, Ideal.Quotient.mk_surjective.forall.2
    fun t ↦ ?_⟩
  · -- if `s = r / m` lies in `J ^ n T`, then `m₀ r ∈ J ^ n` for some `m₀ ∈ M`
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M s
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hr : algebraMap R (LocalizedCompletion J M) r ∈
        (J.map (algebraMap R (LocalizedCompletion J M))) ^ n := by
      rw [← AlgHom.commutes (toLocalization (S := S) J M), ← IsLocalization.mk'_spec S r m,
        map_mul]
      exact Ideal.mul_mem_right _ _ hs
    rw [map_pow_eq, IsScalarTower.algebraMap_apply R (AdicCompletion J R),
      IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Algebra.algebraMapSubmonoid (AdicCompletion J R) M)] at hr
    obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hm⟩ := hr
    rw [← map_mul, AdicCompletion.algebraMap_mem_map_pow_iff] at hm
    rw [← hK, ← Ideal.map_pow, ← Ideal.mul_unit_mem_iff_mem _
      (IsLocalization.map_units S (⟨m₀ * m, mul_mem hm₀ m.property⟩ : M)), map_mul,
      mul_left_comm, IsLocalization.mk'_spec, ← map_mul]
    exact Ideal.mem_map_of_mem _ hm
  · -- write `t = x / m₀` with `x ∈ R̂`, and `x ≡ r` modulo `J ^ n R̂` with `r ∈ R`
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Algebra.algebraMapSubmonoid (AdicCompletion J R) M) t
    obtain ⟨m₀, hm₀, hm⟩ := m.property
    obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hJ n x
    refine ⟨Ideal.Quotient.mk _ (IsLocalization.mk' S r ⟨m₀, hm₀⟩), ?_⟩
    -- after multiplying by the unit `m₀`, the difference is the image of `r - x ∈ J ^ n R̂`
    have ht : IsLocalization.mk' (LocalizedCompletion J M) x m *
        algebraMap R (LocalizedCompletion J M) m₀ =
          algebraMap (AdicCompletion J R) (LocalizedCompletion J M) x := by
      rw [IsScalarTower.algebraMap_apply R (AdicCompletion J R), hm, IsLocalization.mk'_spec]
    have hs : toLocalization J M (IsLocalization.mk' S r ⟨m₀, hm₀⟩) *
        algebraMap R (LocalizedCompletion J M) m₀ = algebraMap R (LocalizedCompletion J M) r := by
      rw [← AlgHom.commutes (toLocalization (S := S) J M) m₀, ← map_mul, IsLocalization.mk'_spec,
        AlgHom.commutes]
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← Ideal.mul_unit_mem_iff_mem _
      (isUnit_algebraMap J M ⟨m₀, hm₀⟩), sub_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hs, ht]
    exact algebraMap_sub_algebraMap_mem_map_pow J M hr

include M in
/-- **The completion of a localization is flat over the completion.** Let `R` be a noetherian
ring, `J` an ideal of `R` and `S` a localization of `R` at a submonoid. Then the completion of `S`
along `J S` is flat over the completion of `R` along `J`. -/
theorem flat_mapₐ_of_isLocalization [IsNoetherianRing R] {K : Ideal S}
    (hK : J.map (algebraMap R S) = K) :
    (mapₐ (Algebra.ofId R S) (hK ▸ Ideal.le_comap_map) :
      AdicCompletion J R →ₐ[R] AdicCompletion K S).toRingHom.Flat := by
  have hJ : J.FG := IsNoetherian.noetherian J
  -- the completion of `S` is the completion of the localization `T` of `R̂`
  have he := mapₐ_bijective _ (le_comap_toLocalization hK)
    (bijective_quotientMap_toLocalization J M hJ hK)
  rw [← RingHom.Flat.comp_iff_of_bijective_left he]
  have hcomp : (mapₐ (toLocalization J M) (le_comap_toLocalization hK)).toRingHom.comp
      (mapₐ (Algebra.ofId R S) (hK ▸ Ideal.le_comap_map) :
        AdicCompletion J R →ₐ[R] AdicCompletion K S).toRingHom =
      (algebraMap (LocalizedCompletion J M)
        (AdicCompletion (J.map (algebraMap R (LocalizedCompletion J M)))
          (LocalizedCompletion J M))).comp
        (algebraMap (AdicCompletion J R) (LocalizedCompletion J M)) := by
    refine RingHom.ext fun x ↦ ext_evalₐ fun n ↦ ?_
    -- modulo `J ^ n`, the element `x` of the completion is the image of some `r ∈ R`
    obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_pow hJ n x
    have hx : evalₐ J n x = Ideal.Quotient.mk _ r := by
      rw [← ker_evalₐ_eq_map_pow hJ, RingHom.mem_ker, map_sub, sub_eq_zero] at hr
      simpa [algebraMap_apply] using hr
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalₐ_mapₐ, hx,
      algebraMap_apply, evalₐ_of, Ideal.quotientMap_mk, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.ofId_apply, AlgHom.commutes, Ideal.Quotient.eq]
    exact algebraMap_sub_algebraMap_mem_map_pow J M hr
  -- `T` is flat over `R̂`, and its completion is flat over `T` since `T` is noetherian
  rw [hcomp]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

end Localization

section UnitsModuloIdeal

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Submonoid R} {S : Type*} [CommRing S]
  [Algebra R S] [IsLocalization M S] {J : Ideal S}

/-- Elements of `M` which are units modulo `I` stay units modulo every power `I ^ n`, so each map
`R ⧸ I ^ n → S ⧸ J ^ n` is bijective. -/
private theorem quotientMap_ofId_pow_bijective (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (J ^ n) (Algebra.ofId R S).toRingHom
      ((Ideal.pow_right_mono (hJ ▸ Ideal.le_comap_map : I ≤ J.comap (Algebra.ofId R S)) n).trans
        (Ideal.le_comap_pow _ n))) := by
  -- `Algebra.ofId R S` is `algebraMap R S` as a ring homomorphism
  simp only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]
  refine IsLocalization.quotientMap_bijective (M := M) (fun m hm ↦ ?_) (by rw [Ideal.map_pow, hJ])
  -- a unit modulo `I` stays a unit modulo `I ^ n`, as `I / I ^ n` is nilpotent
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact isUnit_of_subsingleton _
  · exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I hn).2 (hM m hm)

/-- **Inverting units modulo `I` does not change the `I`-adic completion.** If every element of
`M` is a unit modulo `I`, then the `I`-adic completion of `R` maps bijectively onto the completion
of the localization `S = M⁻¹R` along `J = I S`. Neither Noetherianity nor finite generation of `I`
is required. The hypothesis is needed: inverting `2` kills the `2`-adic completion of `ℤ`. -/
theorem mapₐ_ofId_bijective_of_isLocalization (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) :
    Function.Bijective (mapₐ (Algebra.ofId R S) (hJ ▸ Ideal.le_comap_map) :
      AdicCompletion I R →ₐ[R] AdicCompletion J S) :=
  mapₐ_bijective _ _ (quotientMap_ofId_pow_bijective hM hJ)

/-- The canonical `R`-algebra isomorphism between the `I`-adic completion of `R` and the
completion of a localization `S = M⁻¹R` along `J = I S`, when every element of `M` is a unit
modulo `I`. -/
noncomputable def equivOfIsLocalization (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) : AdicCompletion I R ≃ₐ[R] AdicCompletion J S :=
  mapEquivOfBijective (Algebra.ofId R S) (hJ ▸ Ideal.le_comap_map)
    (quotientMap_ofId_pow_bijective hM hJ)

/-- Applying `equivOfIsLocalization` agrees with `mapₐ (Algebra.ofId R S)`. -/
@[simp]
theorem equivOfIsLocalization_apply (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) (x : AdicCompletion I R) :
    equivOfIsLocalization hM hJ x = mapₐ (Algebra.ofId R S) (hJ ▸ Ideal.le_comap_map) x :=
  mapEquivOfBijective_apply _ _ _ x

/-- As an algebra homomorphism, `equivOfIsLocalization` is `mapₐ (Algebra.ofId R S)`. -/
@[simp]
theorem toAlgHom_equivOfIsLocalization (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) :
    (equivOfIsLocalization hM hJ : AdicCompletion I R →ₐ[R] AdicCompletion J S) =
      mapₐ (Algebra.ofId R S) (hJ ▸ Ideal.le_comap_map) :=
  AlgHom.ext (equivOfIsLocalization_apply hM hJ)

/-- `equivOfIsLocalization` extends `algebraMap R S` along `AdicCompletion.of`. -/
theorem equivOfIsLocalization_of (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (hJ : I.map (algebraMap R S) = J) (r : R) :
    equivOfIsLocalization hM hJ (of I R r) = of J S (algebraMap R S r) := by
  simp

end UnitsModuloIdeal

section MaximalIdeal

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]
  (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ]

/-- Completing a commutative ring `R` at a maximal ideal `p` is canonically bijective onto the
completion of any localization `Rₚ` at `p` along its maximal ideal. Neither Noetherianity nor
finite generation of `p` is required. -/
theorem mapₐ_ofId_bijective_of_isMaximal
    (hp : p ≤ (IsLocalRing.maximalIdeal Rₚ).comap (Algebra.ofId R Rₚ) :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal p Rₚ) ▸ Ideal.le_comap_map) :
    Function.Bijective (mapₐ (Algebra.ofId R Rₚ) hp) :=
  mapₐ_ofId_bijective_of_isLocalization (M := p.primeCompl)
    (fun _ hm ↦ pow_one p ▸ Ideal.Quotient.isUnit_mk_pow_of_notMem p (n := 1) hm)
    (IsLocalization.AtPrime.map_eq_maximalIdeal p Rₚ)

/-- The canonical `R`-algebra isomorphism between the `p`-adic completion of `R` at a maximal ideal
`p` and the completion of its localization `Rₚ` at the maximal ideal of `Rₚ`. This is the case
`M = p.primeCompl` of `equivOfIsLocalization`. -/
noncomputable def equivMaximalIdealOfAtPrime :
    AdicCompletion p R ≃ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal Rₚ) Rₚ :=
  equivOfIsLocalization (M := p.primeCompl)
    (fun _ hm ↦ pow_one p ▸ Ideal.Quotient.isUnit_mk_pow_of_notMem p (n := 1) hm)
    (IsLocalization.AtPrime.map_eq_maximalIdeal p Rₚ)

/-- As an algebra homomorphism, `equivMaximalIdealOfAtPrime` is `mapₐ (Algebra.ofId R Rₚ)`. -/
@[simp]
theorem toAlgHom_equivMaximalIdealOfAtPrime :
    (equivMaximalIdealOfAtPrime p Rₚ :
      AdicCompletion p R →ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal Rₚ) Rₚ) =
      mapₐ (Algebra.ofId R Rₚ)
        ((IsLocalization.AtPrime.map_eq_maximalIdeal p Rₚ) ▸ Ideal.le_comap_map) :=
  toAlgHom_equivOfIsLocalization _ _

/-- Applying `equivMaximalIdealOfAtPrime` agrees with `mapₐ (Algebra.ofId R Rₚ)`. -/
@[simp]
theorem equivMaximalIdealOfAtPrime_apply (x : AdicCompletion p R) :
    equivMaximalIdealOfAtPrime p Rₚ x =
      mapₐ (Algebra.ofId R Rₚ)
        ((IsLocalization.AtPrime.map_eq_maximalIdeal p Rₚ) ▸ Ideal.le_comap_map) x :=
  equivOfIsLocalization_apply _ _ x

/-- `equivMaximalIdealOfAtPrime` extends `algebraMap R Rₚ` along `AdicCompletion.of`. -/
theorem equivMaximalIdealOfAtPrime_of (r : R) :
    equivMaximalIdealOfAtPrime p Rₚ (of p R r) =
      of (IsLocalRing.maximalIdeal Rₚ) Rₚ (algebraMap R Rₚ r) :=
  equivOfIsLocalization_of _ _ r

end MaximalIdeal

end AdicCompletion
