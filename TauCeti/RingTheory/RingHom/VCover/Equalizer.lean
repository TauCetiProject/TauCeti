/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Descent of functions along a v-cover

Let `A →+* B` be a v-cover of rings. This file determines when the sequence `A → B ⇉ B ⊗[A] B` is
exact, that is, when every equalized element of `B`, an element `e` with `e ⊗ 1 = 1 ⊗ e`, comes from
`A`. In Mathlib's terminology this is `Algebra.IsEffective A B`. No flatness is assumed, and
exactness can fail even for an integral extension of domains. It holds exactly when every equalized
element whose square and cube come from `A` comes itself from `A`, a form of seminormality of `A` in
`B`. This is always the case if `A` is perfect for a prime `p` and `B` is reduced. Such an `A` is
itself reduced, so `A → B` is also injective by `RingHom.IsVCover.injective`, and `A` is the
equalizer of `B ⇉ B ⊗[A] B`. This is the algebra behind the fact that the v-topology on perfect
schemes is subcanonical.

The argument starts from the valuative lift. Let `g : B →+* K` be a homomorphism to a field and
`𝒪` a valuation subring of `K` containing the image of `A`. The v-cover lifts `A →+* 𝒪` to
`ψ : B →+* W` along an extension `ε : 𝒪 →+* W` of valuation domains. In the fraction field of `W`
the homomorphisms `ψ` and `ε ∘ g` agree on `A`, so they agree on every equalized element `e`. As
`W` dominates `𝒪`, this places `g e` in `𝒪` and gives `ψ e = ε (g e)`. Two consequences follow.

* An equalized element is integral over `A`, because integrality is tested on valuation subrings of
  the residue fields of `B`.
* `Spec B → Spec E` is surjective for every `A`-subalgebra `E` of `B` consisting of equalized
  elements: a valuation subring dominating the localization of `E` at a prime `𝔮` gives a prime of
  `B` over `𝔮`.

These are the hypotheses of `Algebra.TensorProduct.mem_range_algebraMap_of_tmul_one_eq_one_tmul`.

## Main results

* `RingHom.IsVCover.exists_lift_eq_of_tmul_one_eq_one_tmul`: the valuative lift above.
* `RingHom.IsVCover.isIntegral_of_tmul_one_eq_one_tmul`: equalized elements are integral.
* `RingHom.IsVCover.comap_algebraMap_surjective_of_le_equalizer`: `Spec B → Spec E` is surjective.
* `RingHom.IsVCover.isEffective_iff`: the criterion for exactness.
* `RingHom.IsVCover.isEffective_of_perfectRing`: exactness for `A` perfect and `B` reduced.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i) and Remark 4.2, for the statement on perfect rings: it is the
  degree-zero case of that theorem for the structure sheaf. The proof here is a different one.
-/

public section

universe u

open IsLocalRing TensorProduct

namespace RingHom.IsVCover

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `A →+* B` be a v-cover, `g : B →+* K` a homomorphism to a field and `𝒪` a valuation
subring of `K` containing the image of `A`. Then there are an extension `ε : 𝒪 →+* W` of valuation
domains and a homomorphism `ψ : B →+* W` such that every `e` with `e ⊗ 1 = 1 ⊗ e` in `B ⊗[A] B`
satisfies `g e ∈ 𝒪` and `ψ e = ε (g e)`. -/
theorem exists_lift_eq_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover) {K : Type u}
    [Field K] (g : B →+* K) (𝒪 : ValuationSubring K) (hg : ∀ a, g (algebraMap A B a) ∈ 𝒪) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (ε : 𝒪 →+* W)
      (ψ : B →+* W), Function.Injective ε ∧ IsLocalHom ε ∧
        ∀ e : B, e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e → ∃ he : g e ∈ 𝒪, ψ e = ε ⟨g e, he⟩ := by
  obtain ⟨W, i₁, i₂, i₃, ε, ψ, hε, hloc, hψ⟩ :=
    (isVCover_iff _).mp h 𝒪 ((g.comp (algebraMap A B)).codRestrict 𝒪.toSubring hg)
  refine ⟨W, i₁, i₂, i₃, ε, ψ, hε, hloc, fun e he ↦ ?_⟩
  -- Extend `ε` to the fraction fields; there `ψ` and `ε ∘ g` agree on `A`, hence at `e`.
  let L := FractionRing W
  have hinj : Function.Injective ((algebraMap W L).comp ε) :=
    (IsFractionRing.injective W L).comp hε
  let j : K →+* L := IsFractionRing.lift hinj
  have hj (x : 𝒪) : j x = algebraMap W L (ε x) := IsFractionRing.lift_algebraMap hinj x
  have hA : (j.comp g).comp (algebraMap A B) =
      ((algebraMap W L).comp ψ).comp (algebraMap A B) := by
    ext a
    simpa using (hj ⟨g (algebraMap A B a), hg a⟩).trans
      (congrArg (algebraMap W L) congr($hψ a).symm)
  have key : j (g e) = algebraMap W L (ψ e) := by
    simpa using congrArg (Algebra.TensorProduct.liftRingHom _ _ hA) he
  -- If `g e` were not in `𝒪`, its inverse would be a nonunit of `𝒪` that `ε` makes a unit.
  have hmem : g e ∈ 𝒪 := by
    by_contra hx
    have hne : g e ≠ 0 := fun h0 ↦ hx (h0 ▸ 𝒪.zero_mem)
    have hinv : (g e)⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem (g e)).resolve_left hx
    have hmul : ψ e * ε ⟨(g e)⁻¹, hinv⟩ = 1 := by
      apply IsFractionRing.injective W L
      rw [map_mul, ← key, ← hj, ← map_mul, mul_inv_cancel₀ hne, map_one, map_one]
    obtain ⟨u, hu⟩ : IsUnit (⟨(g e)⁻¹, hinv⟩ : 𝒪) :=
      (IsUnit.of_mul_eq_one (ψ e) ((mul_comm _ _).trans hmul)).of_map
    have h1 : (g e)⁻¹ * ((u⁻¹ : 𝒪ˣ) : 𝒪) = 1 := by
      simpa [hu] using congrArg Subtype.val u.mul_inv
    rw [inv_mul_eq_one₀ hne] at h1
    exact hx (h1 ▸ ((u⁻¹ : 𝒪ˣ) : 𝒪).property)
  exact ⟨hmem, IsFractionRing.injective W L (key.symm.trans (hj ⟨g e, hmem⟩))⟩

/-- If `A →+* B` is a v-cover, every `e : B` with `e ⊗ 1 = 1 ⊗ e` in `B ⊗[A] B` is integral
over `A`. -/
theorem isIntegral_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover) {e : B}
    (he : e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e) : _root_.IsIntegral A e :=
  -- Integrality may be tested modulo the minimal primes `J`, where `B` embeds into a residue field,
  -- and there on valuation subrings.
  TauCeti.isIntegral_of_forall_isMinimalPrime fun J hJ ↦ by
    have := hJ.isPrime
    refine (isIntegral_algebraMap_iff (B := J.ResidueField)).1
      (ValuationSubring.isIntegral_iff_forall_algebraMap_mem.2 fun 𝒪 h𝒪 ↦ ?_)
    obtain ⟨W, _, _, _, ε, ψ, -, -, H⟩ := h.exists_lift_eq_of_tmul_one_eq_one_tmul
      (algebraMap B J.ResidueField) 𝒪 fun a ↦ by simpa [← IsScalarTower.algebraMap_apply] using h𝒪 a
    exact (H e he).fst

/-- If `A →+* B` is a v-cover and `E` is an `A`-subalgebra of `B` contained in the equalizer of
the two coprojections `B ⇉ B ⊗[A] B`, then `Spec B → Spec E` is surjective. -/
theorem comap_algebraMap_surjective_of_le_equalizer (h : (algebraMap A B).IsVCover)
    {E : Subalgebra A B}
    (hE : E ≤ AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap E B)) := by
  intro 𝔮
  -- A minimal prime `𝔮₀ ≤ 𝔮` is contracted from a prime `𝔔₀` of `B`.
  obtain ⟨𝔮₀, h𝔮₀, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ 𝔮.asIdeal)
  obtain ⟨𝔔₀, _, h𝔔₀⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := algebraMap E B) Subtype.val_injective 𝔮₀ h𝔮₀
  let g : B →+* 𝔔₀.ResidueField := algebraMap B 𝔔₀.ResidueField
  -- The localization of `E` at `𝔮` maps to the residue field of `𝔔₀`; dominate its image.
  have hunit (s : 𝔮.asIdeal.primeCompl) : IsUnit ((g.comp (algebraMap E B)) s) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    refine s.property (hle ?_)
    rw [← h𝔔₀]
    exact (Ideal.algebraMap_residueField_eq_zero (I := 𝔔₀)).mp h0
  let f : Localization.AtPrime 𝔮.asIdeal →+* 𝔔₀.ResidueField := IsLocalization.lift hunit
  have hf (e : E) : f (algebraMap E (Localization.AtPrime 𝔮.asIdeal) e) = g e :=
    IsLocalization.lift_eq hunit e
  obtain ⟨𝒪, h𝒪, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  obtain ⟨W, _, _, _, ε, ψ, -, _, hψ⟩ := h.exists_lift_eq_of_tmul_one_eq_one_tmul g 𝒪 fun a ↦ by
    have := h𝒪 (algebraMap E (Localization.AtPrime 𝔮.asIdeal) (algebraMap A E a))
    rwa [hf] at this
  -- The lift `ψ` contracts the maximal ideal of `W` to a prime of `B` over `𝔮`.
  refine ⟨⟨(maximalIdeal W).comap ψ, inferInstance⟩, PrimeSpectrum.ext (Ideal.ext fun e ↦ ?_)⟩
  obtain ⟨he, heq⟩ := hψ e (hE e.property)
  have hcod : (⟨g e, he⟩ : 𝒪) = f.codRestrict 𝒪.toSubring h𝒪
      (algebraMap E (Localization.AtPrime 𝔮.asIdeal) e) := Subtype.ext (hf e).symm
  have hiff : IsUnit (ψ e) ↔ e ∈ 𝔮.asIdeal.primeCompl := by
    rw [heq, isUnit_map_iff ε, hcod, isUnit_map_iff (f.codRestrict 𝒪.toSubring h𝒪),
      IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮.asIdeal]
  simpa [Ideal.primeCompl] using hiff.not_left

/-- **Descent of functions along a v-cover.** For a v-cover `A →+* B`, the sequence
`A → B ⇉ B ⊗[A] B` is exact if and only if every `x` in `B` with `x ⊗ 1 = 1 ⊗ x` whose square and
cube come from `A` comes itself from `A`. -/
theorem isEffective_iff (h : (algebraMap A B).IsVCover) :
    Algebra.IsEffective A B ↔ ∀ x : B, x ⊗ₜ[A] (1 : B) = 1 ⊗ₜ x →
      x ^ 2 ∈ (algebraMap A B).range → x ^ 3 ∈ (algebraMap A B).range →
        x ∈ (algebraMap A B).range := by
  have key (x : B) : Algebra.TensorProduct.includeLeftSubRight A B x = 0 ↔
      x ⊗ₜ[A] (1 : B) = 1 ⊗ₜ x := by
    rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
  refine ⟨fun hAB x hx _ _ ↦ (hAB x).1 ((key x).2 hx), fun H b ↦
    ⟨fun hb ↦ ?_, Algebra.TensorProduct.includeLeftSubRight_zero_of_mem_range⟩⟩
  have hle : Algebra.adjoin A {b} ≤ AlgHom.equalizer
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) Algebra.TensorProduct.includeRight :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((key b).1 hb))
  exact Algebra.TensorProduct.mem_range_algebraMap_of_tmul_one_eq_one_tmul
    (h.isIntegral_of_tmul_one_eq_one_tmul ((key b).1 hb))
    (h.comap_algebraMap_surjective_of_le_equalizer hle) (fun x hx ↦ H x (hle hx)) ((key b).1 hb)

/-- **Functions on perfect rings descend along v-covers.** If `A →+* B` is a v-cover, `B` is
reduced and `x ↦ x ^ p` is bijective on `A` for some `p ≠ 1`, for instance if `A` is a perfect ring
of characteristic `p`, then the sequence `A → B ⇉ B ⊗[A] B` is exact. Together with
`RingHom.IsVCover.injective`, which applies because `A` is reduced, this says that `A` is the
equalizer of `B ⇉ B ⊗[A] B`. -/
theorem isEffective_of_perfectRing (p : ℕ) (hp : p ≠ 1) [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) : Algebra.IsEffective A B := by
  -- Replace `p` by a prime factor.
  obtain ⟨q, hq, hqp⟩ := Nat.exists_prime_and_dvd hp
  have : Fact q.Prime := ⟨hq⟩
  have : PerfectRing A q := .of_dvd hqp
  have hA := PerfectRing.bijective_frobenius (R := A) (p := q)
  have := TauCeti.isReduced_of_perfectRing A q
  refine h.isEffective_iff.2 fun x _ ⟨c, hc⟩ ⟨d, hd⟩ ↦ ?_
  -- As `q` is a sum of twos and threes, `x ^ q` comes from `A`. Let `a` be its `q`-th root in `A`.
  obtain ⟨i, j, hij⟩ : ∃ i j, q = 2 * i + 3 * j :=
    ⟨(q - 3 * (q % 2)) / 2, q % 2, by have := hq.two_le; lia⟩
  obtain ⟨a, ha⟩ := hA.surjective (c ^ i * d ^ j)
  replace ha : algebraMap A B a ^ q = x ^ q := by
    rw [← map_pow, show a ^ q = _ from ha, map_mul, map_pow, map_pow, hc, hd, ← pow_mul,
      ← pow_mul, ← pow_add, ← hij]
  -- Then `x` and `a` have the same square and the same cube, so `(x - a) ^ 3 = 0`.
  have key (e : A) (k : ℕ) (he : algebraMap A B e = x ^ k) : algebraMap A B a ^ k = x ^ k := by
    rw [← he, ← map_pow]
    refine congrArg _ (hA.injective (h.injective ?_))
    simp only [map_pow, he]
    rw [pow_right_comm, ha, pow_right_comm]
  refine ⟨a, (sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 3) ?_)).symm⟩
  linear_combination 3 * (algebraMap A B a + x) * key c 2 hc - 4 * key d 3 hd

end RingHom.IsVCover
