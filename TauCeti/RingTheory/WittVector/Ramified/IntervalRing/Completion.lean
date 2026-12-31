/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Untilt

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# The completed local ring of the relative annulus along an untilt

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`) and let `ξ ∈ W(A⁺)` be a distinguished element of
exponent `ρ ∈ [r, s]` (`TauCeti.RamifiedWittVector.IsDistinguishedAt`). It defines a closed Cartier
divisor on the annulus, which is the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`
(`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Untilt`). This file computes the completion of
`B_[r,s]` along this divisor. It is the completion of a ring without any topology or analysis:

```text
(W(A⁺)[1 / π])^∧_(ξ) ≃ (B_[r,s])^∧_(ξ).
```

So the completed local ring depends only on `W(A⁺)` and `ξ`, and restriction to a smaller annulus
that still contains the exponent `ρ` does not change it. The same holds for all infinitesimal
neighbourhoods of the divisor, that is, for the quotients by the powers of `ξ`.

As `ξ` is a nonzerodivisor of `B_[r,s]`, the statement for all powers of `ξ` follows from the one
for `ξ` itself. For that one, multiplying an element of `B_[r,s]` by a power of `π` makes it small,
and small elements are congruent modulo `ξ` to elements of `W(A⁺)`.

## Main definitions

* `TauCeti.RamifiedWittVector.awayToIntervalRing`: the map `W(A⁺)[1 / π] → B_[r,s]`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.awayCompletionEquiv`: the isomorphism between the
  completions of `W(A⁺)[1 / π]` and of `B_[r,s]` along `ξ`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.restrictCompletionEquiv`: the isomorphism between
  the completions along `ξ` of the rings of two nested annuli.

## Main results

* `TauCeti.RamifiedWittVector.IsDistinguishedAt.quotientMap_awayToIntervalRing_bijective` and
  `TauCeti.RamifiedWittVector.IsDistinguishedAt.quotientMap_pow_awayToIntervalRing_bijective`:
  the maps `W(A⁺)[1 / π] ⧸ (ξ)ⁿ → B_[r,s] ⧸ (ξ)ⁿ` are bijective.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.restrictCompletionEquiv_awayCompletionEquiv`: the
  two isomorphisms of completions are compatible.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §§11.3 and 12.2.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open Ideal (span)

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  {ξ : RamifiedWittVector π A'}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "B" => IntervalRing hpow hπ hc hr hs

/-- The integral Witt vectors with `π` inverted. -/
local notation "E" => Localization.Away (algebraMap O (W A') π)

/-- The map from integral Witt vectors to the interval ring. -/
local notation "ιB" => toIntervalRing hpow hπ hc hr hs hA'

/-- **The map `W(A⁺)[1 / π] → B_[r,s]`** that extends `toIntervalRing`. -/
noncomputable def awayToIntervalRing : E →ₐ[O] B :=
  IsLocalization.Away.liftAlgHom (algebraMap O (W A') π) (f := ιB) <| by
    rw [AlgHom.commutes]
    exact (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit

/-- The map `W(A⁺)[1 / π] → B_[r,s]` extends the map `W(A⁺) → B_[r,s]`. -/
@[simp]
theorem awayToIntervalRing_algebraMap (x : W A') :
    awayToIntervalRing hpow hπ hc hr hs hA' (algebraMap (W A') E x) = ιB x := by
  simp [awayToIntervalRing]

/-- The map `W(A⁺)[1 / π] → B_[r,s]` carries the ideal of `ξ` into the ideal of `ξ`. -/
theorem span_algebraMap_le_comap_awayToIntervalRing :
    span {algebraMap (W A') E ξ} ≤ (span {ιB ξ}).comap (awayToIntervalRing hpow hπ hc hr hs hA') :=
  Ideal.span_singleton_le_comap_span_singleton_iff.2 (by simp)

namespace IsDistinguishedAt

include hA'' in
/-- **The untilt is the divisor of `ξ` in `Spec W(A⁺)[1 / π]` and on the annulus**: if `ξ` has
exponent `ρ ∈ [r, s]`, then `W(A⁺)[1 / π] ⧸ (ξ) → B_[r,s] ⧸ (ξ)` is bijective. -/
theorem quotientMap_awayToIntervalRing_bijective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    Function.Bijective (Ideal.quotientMap (span {ιB ξ})
      (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B)
      (span_algebraMap_le_comap_awayToIntervalRing hpow hπ hc hr hs hA')) := by
  have hu : IsUnit (algebraMap (W A') E (algebraMap O (W A') π)) :=
    IsLocalization.Away.algebraMap_isUnit _
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨k, w, hw⟩ := IsLocalization.Away.surj (algebraMap O (W A') π) x
    have hx' := Ideal.mul_mem_right (awayToIntervalRing hpow hπ hc hr hs hA'
      (algebraMap (W A') E (algebraMap O (W A') π) ^ k)) _ (Ideal.mem_comap.1 hx)
    rw [RingHom.coe_coe, ← map_mul, hw, awayToIntervalRing_algebraMap,
      h.toIntervalRing_mem_span_iff hA'' hq hρ] at hx'
    rw [← Ideal.mul_unit_mem_iff_mem _ (hu.pow k), hw]
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (algebraMap (W A') E) hx'
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨k, hk⟩ := exists_mul_pow_lt ‖b‖ hc.2 hc.1
    obtain ⟨w, hw⟩ := h.exists_sub_toIntervalRing_mem_span (hpow := hpow) (hπ := hπ) (hc := hc)
      (hr := hr) (hs := hs) hA' hA'' hq (b := algebraMap O B π ^ k * b) <| by
        rw [norm_algebraMap_self_pow_mul_intervalRing, mul_comm]
        exact hk.le
    obtain ⟨x, hx⟩ := (hu.pow k).dvd (a := algebraMap (W A') E w)
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, ← Ideal.unit_mul_mem_iff_mem _
      ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.pow k), mul_sub]
    have hx' := congrArg (awayToIntervalRing hpow hπ hc hr hs hA') hx
    simp only [awayToIntervalRing_algebraMap, map_mul, map_pow, AlgHom.commutes] at hx'
    rwa [RingHom.coe_coe, ← hx']

include hA'' in
/-- **The infinitesimal neighbourhoods of the untilt** in `Spec W(A⁺)[1 / π]` and on the annulus
agree: if `ξ` has exponent `ρ ∈ [r, s]`, then `W(A⁺)[1 / π] ⧸ (ξ)ⁿ → B_[r,s] ⧸ (ξ)ⁿ` is
bijective. -/
theorem quotientMap_pow_awayToIntervalRing_bijective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (n : ℕ)
    {hn : span {algebraMap (W A') E ξ} ^ n ≤
      (span {ιB ξ} ^ n).comap (awayToIntervalRing hpow hπ hc hr hs hA')} :
    Function.Bijective (Ideal.quotientMap (span {ιB ξ} ^ n)
      (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B) hn) := by
  have hξ : (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B) (algebraMap (W A') E ξ) = ιB ξ :=
    awayToIntervalRing_algebraMap hpow hπ hc hr hs hA' ξ
  refine Ideal.quotientMap_pow_bijective_of_isRegular _ rfl (by rw [hξ]) ?_
    (h.quotientMap_awayToIntervalRing_bijective hpow hπ hc hr hs hA' hA'' hq hρ) n
  rw [hξ, isRegular_iff_mem_nonZeroDivisors]
  exact h.isDistinguished.toIntervalRing_mem_nonZeroDivisors ..

/-! ### The completion along the untilt -/

/-- **The completed local ring of the annulus along the untilt** defined by `ξ` is the completion of
`W(A⁺)[1 / π]` along `ξ`, if `ξ` has exponent `ρ ∈ [r, s]`. -/
noncomputable def awayCompletionEquiv
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    AdicCompletion (span {algebraMap (W A') E ξ}) E ≃ₐ[O] AdicCompletion (span {ιB ξ}) B :=
  AdicCompletion.mapEquivOfBijective (awayToIntervalRing hpow hπ hc hr hs hA')
    (span_algebraMap_le_comap_awayToIntervalRing hpow hπ hc hr hs hA') fun n ↦
      h.quotientMap_pow_awayToIntervalRing_bijective hpow hπ hc hr hs hA' hA'' hq hρ n

/-- `awayCompletionEquiv` is the map of completions induced by `awayToIntervalRing`. -/
@[simp]
theorem awayCompletionEquiv_apply
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (x : AdicCompletion (span {algebraMap (W A') E ξ}) E) :
    h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq hρ x =
      AdicCompletion.mapₐ (awayToIntervalRing hpow hπ hc hr hs hA')
        (span_algebraMap_le_comap_awayToIntervalRing hpow hπ hc hr hs hA') x :=
  AdicCompletion.mapEquivOfBijective_apply ..

/-- The inverse of `awayCompletionEquiv` sends the image of `x ∈ W(A⁺)[1 / π]` in the completion of
`B_[r,s]` to `x`. -/
@[simp]
theorem awayCompletionEquiv_symm_algebraMap
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (x : E) :
    (h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq hρ).symm
        (algebraMap B _ (awayToIntervalRing hpow hπ hc hr hs hA' x)) = algebraMap E _ x := by
  rw [AlgEquiv.symm_apply_eq, awayCompletionEquiv_apply]
  exact (AdicCompletion.mapₐ_of (awayToIntervalRing hpow hπ hc hr hs hA')
    (span_algebraMap_le_comap_awayToIntervalRing hpow hπ hc hr hs hA') x).symm

end IsDistinguishedAt

/-! ### Independence of the annulus -/

section Restrict

variable {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s)

/-- The interval ring of the subinterval. -/
local notation "B'" => IntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂)

local notation "ιB'" => toIntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂) hA'

local notation "res" => intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂

/-- Restriction to a subinterval is the identity on `W(A⁺)[1 / π]`. -/
@[simp]
theorem intervalRingRestrict_awayToIntervalRing (x : E) :
    res (awayToIntervalRing hpow hπ hc hr hs hA' x) =
      awayToIntervalRing hpow hπ hc _ _ hA' x := by
  have key : ((res : B →ₐ[Wᵇ] B').restrictScalars O).comp
      (awayToIntervalRing hpow hπ hc hr hs hA') = awayToIntervalRing hpow hπ hc _ _ hA' :=
    IsLocalization.algHom_ext (.powers (algebraMap O (W A') π)) <| AlgHom.ext fun x ↦ by
      simp [Algebra.algHom]
  exact DFunLike.congr_fun key x

/-- Restriction to a subinterval carries the ideal of `ξ` into the ideal of `ξ`. -/
theorem span_toIntervalRing_le_comap_intervalRingRestrict :
    span {ιB ξ} ≤ (span {ιB' ξ}).comap res :=
  Ideal.span_singleton_le_comap_span_singleton_iff.2 (by simp)

/-- **The completed local ring along the untilt does not depend on the annulus**: if `ξ` has
exponent `ρ ∈ [r', s']`, then restriction induces an isomorphism between the completions of
`B_[r,s]` and of `B_[r',s']` along `ξ`. Here the `q`-power map of `A` is surjective, and `A⁺` is any
subalgebra on which `f ≤ 1`. -/
noncomputable def IsDistinguishedAt.restrictCompletionEquiv
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') :
    AdicCompletion (span {ιB ξ}) B ≃ₐ[Wᵇ] AdicCompletion (span {ιB' ξ}) B' :=
  AdicCompletion.mapEquivOfBijective res
    (span_toIntervalRing_le_comap_intervalRingRestrict hpow hπ hc hr hs hA' h₁ h₁₂ h₂) fun n ↦
      h.quotientMap_pow_intervalRingRestrict_bijective hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ n

/-- `restrictCompletionEquiv` is the map of completions induced by restriction. -/
@[simp]
theorem IsDistinguishedAt.restrictCompletionEquiv_apply
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (x : AdicCompletion (span {ιB ξ}) B) :
    h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ x =
      AdicCompletion.mapₐ res
        (span_toIntervalRing_le_comap_intervalRingRestrict hpow hπ hc hr hs hA' h₁ h₁₂ h₂) x :=
  AdicCompletion.mapEquivOfBijective_apply ..

/-- The inverse of `restrictCompletionEquiv` sends the restriction of `b ∈ B_[r,s]` to `b`. -/
@[simp]
theorem IsDistinguishedAt.restrictCompletionEquiv_symm_algebraMap
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (b : B) :
    (h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ).symm
      (algebraMap B' _ (res b)) = algebraMap B _ b := by
  rw [AlgEquiv.symm_apply_eq, restrictCompletionEquiv_apply]
  exact (AdicCompletion.mapₐ_of _ _ b).symm

/-- Restricting to a subinterval and then to a smaller one induces the composite isomorphism of
completions. -/
theorem IsDistinguishedAt.restrictCompletionEquiv_restrictCompletionEquiv {r'' s'' : ℝ}
    (h₁' : r' ≤ r'') (h₁₂' : r'' ≤ s'') (h₂' : s'' ≤ s')
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r'' s'') (x : AdicCompletion (span {ιB ξ}) B) :
    h.restrictCompletionEquiv hpow hπ hc _ _ hA' h₁' h₁₂' h₂' hq hρ
        (h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq
          ⟨h₁'.trans hρ.1, hρ.2.trans h₂'⟩ x) =
      h.restrictCompletionEquiv hpow hπ hc hr hs hA' (h₁.trans h₁') h₁₂' (h₂'.trans h₂) hq hρ
        x := by
  simp only [restrictCompletionEquiv_apply]
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
  simp [← hy]

include hA'' in
/-- **The identifications of the completed local rings are compatible with restriction**: the
isomorphisms `awayCompletionEquiv` for two nested annuli that contain the untilt differ by
`restrictCompletionEquiv`. -/
theorem IsDistinguishedAt.restrictCompletionEquiv_awayCompletionEquiv
    (hq : Function.Surjective fun a : A ↦ a ^ q) (hq' : Function.Surjective fun a : A' ↦ a ^ q)
    (h : IsDistinguishedAt f c ρ ξ) (hρ : ρ ∈ Set.Icc r' s')
    (x : AdicCompletion (span {algebraMap (W A') E ξ}) E) :
    h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ
        (h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq'
          (Set.Icc_subset_uIcc ⟨h₁.trans hρ.1, hρ.2.trans h₂⟩) x) =
      h.awayCompletionEquiv hpow hπ hc _ _ hA' hA'' hq' (Set.Icc_subset_uIcc hρ) x := by
  rw [restrictCompletionEquiv_apply, awayCompletionEquiv_apply, awayCompletionEquiv_apply]
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
  simp [← hy]

end Restrict

end TauCeti.RamifiedWittVector
