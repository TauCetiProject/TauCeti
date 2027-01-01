/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Untilt

import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.Localization.Away.Quotient

/-!
# The completed local ring of the relative annulus along an untilt

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`), for an `O`-algebra `A` with `π = 0` and a
power-multiplicative ring seminorm `f`, and let `A⁺ ⊆ A` be a subalgebra with
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}` whose `q`-power map is surjective. Let `ξ ∈ W(A⁺)` be a distinguished
element of exponent `ρ ∈ [r, s]` (`TauCeti.RamifiedWittVector.IsDistinguishedAt`). It defines
a closed Cartier divisor on the annulus, which is the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`
(`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Untilt`). This file computes the completion of
`B_[r,s]` along this divisor. It is the completion of a ring without any topology or analysis:

```text
(W(A⁺)[1 / π])^∧_(ξ) ≃ (B_[r,s])^∧_(ξ).
```

So the completed local ring depends only on `W(A⁺)` and `ξ`, and restriction to a smaller annulus
that still contains the exponent `ρ` does not change it. The same holds for all infinitesimal
neighbourhoods of the divisor, that is, for the quotients by the powers of `ξ`. The statements that
only concern restriction hold for every subalgebra `A⁺ ⊆ {f ≤ 1}` if the `q`-power map of `A` is
surjective; for `A⁺` as above, it is
(`TauCeti.RamifiedWittVector.IsDistinguishedAt.pow_surjective`).

If the divisor is a closed point, that is, if the untilt is a field, then the completed local ring
is a discrete valuation ring.

As `ξ` is a nonzerodivisor of `B_[r,s]`, the statement for all powers of `ξ` follows from the one
for `ξ` itself. For that one, both quotients are the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`
(`TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`).

## Main definitions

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
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.isMaximal_span_toIntervalRing_iff`: the divisor is a
  closed point of the annulus exactly when it is one of `Spec W(A⁺)[1 / π]`.
* `TauCeti.RamifiedWittVector.IsDistinguished.isDiscreteValuationRing_adicCompletion_intervalRing`:
  the completed local ring at a closed point is a discrete valuation ring.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §§11.3 and 12.2.
-/

public section

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing
open _root_.Ideal (span)

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)
  {A' : Subalgebra O A} (hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1)
  (hA'' : ∀ a, f a < 1 → a ∈ A')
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

/-- The map `W(A⁺)[1 / π] → B_[r,s]` carries the ideal of `ξ` into the ideal of `ξ`. -/
theorem span_algebraMap_le_comap_awayToIntervalRing :
    span {algebraMap (W A') E ξ} ≤ (span {ιB ξ}).comap (awayToIntervalRing hpow hπ hc hr hs hA') :=
  Ideal.span_singleton_le_comap_span_singleton_iff.2 (by simp)

namespace IsDistinguishedAt

include hA'' in
/-- **The untilt is the divisor of `ξ` in `Spec W(A⁺)[1 / π]` and on the annulus**: if `A⁺` is as in
the introduction and `ξ` has exponent `ρ ∈ [r, s]`, then `W(A⁺)[1 / π] ⧸ (ξ) → B_[r,s] ⧸ (ξ)` is
bijective. -/
theorem quotientMap_awayToIntervalRing_bijective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    Function.Bijective (Ideal.quotientMap (span {ιB ξ})
      (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B)
      (span_algebraMap_le_comap_awayToIntervalRing hpow hπ hc hr hs hA')) := by
  -- both sides are `(W(A⁺) ⧸ (ξ))[1 / π]`; the ideal is a variable, so that it can be rewritten
  suffices H : ∀ I : Ideal E, I = (span {ξ}).map (algebraMap (W A') E) →
      ∀ hle : I ≤ (span {ιB ξ}).comap (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B),
      Function.Bijective (Ideal.quotientMap (span {ιB ξ}) _ hle) from
    H _ (by rw [Ideal.map_span, Set.image_singleton]) _
  rintro _ rfl hle
  let := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  have := h.isLocalizationAway_quotientToIntervalRingQuotient hpow hπ hc hr hs hA' hA'' hq hρ
  have := IsLocalization.Away.quotient (S := E) (algebraMap O (W A') π) (span {ξ})
  refine IsLocalization.bijective
    (.powers (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))) _ (RingHom.ext fun w ↦ ?_)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  simp [AlgHom.algebraMap_toAlgebra_apply]

include hA'' in
/-- **The infinitesimal neighbourhoods of the untilt** in `Spec W(A⁺)[1 / π]` and on the annulus
agree: if `A⁺` is as in the introduction and `ξ` has exponent `ρ ∈ [r, s]`, then
`W(A⁺)[1 / π] ⧸ (ξ)ⁿ → B_[r,s] ⧸ (ξ)ⁿ` is bijective. -/
theorem quotientMap_pow_awayToIntervalRing_bijective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (n : ℕ)
    {hn : span {algebraMap (W A') E ξ} ^ n ≤
      (span {ιB ξ} ^ n).comap (awayToIntervalRing hpow hπ hc hr hs hA')} :
    Function.Bijective (Ideal.quotientMap (span {ιB ξ} ^ n)
      (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B) hn) := by
  have hξ : (awayToIntervalRing hpow hπ hc hr hs hA' : E →+* B) (algebraMap (W A') E ξ) = ιB ξ := by
    rw [RingHom.coe_coe, awayToIntervalRing_algebraMap]
  refine Ideal.quotientMap_pow_bijective_of_isRegular _ rfl (by rw [hξ]) ?_
    (h.quotientMap_awayToIntervalRing_bijective hpow hπ hc hr hs hA' hA'' hq hρ) n
  rw [hξ, isRegular_iff_mem_nonZeroDivisors]
  exact h.isDistinguished.toIntervalRing_mem_nonZeroDivisors ..

/-! ### The completion along the untilt -/

/-- **The completed local ring of the annulus along the untilt** defined by `ξ` is the completion of
`W(A⁺)[1 / π]` along `ξ`, if `A⁺` is as in the introduction and `ξ` has exponent `ρ ∈ [r, s]`. -/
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

/-- `awayCompletionEquiv` extends the map `W(A⁺)[1 / π] → B_[r,s]`. -/
theorem awayCompletionEquiv_algebraMap
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (x : E) :
    h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq hρ (algebraMap E _ x) =
      algebraMap B _ (awayToIntervalRing hpow hπ hc hr hs hA' x) := by
  rw [awayCompletionEquiv_apply, AdicCompletion.mapₐ_algebraMap]

/-- The inverse of `awayCompletionEquiv` sends the image of `x ∈ W(A⁺)[1 / π]` in the completion of
`B_[r,s]` to `x`. -/
@[simp]
theorem awayCompletionEquiv_symm_algebraMap
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (x : E) :
    (h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq hρ).symm
        (algebraMap B _ (awayToIntervalRing hpow hπ hc hr hs hA' x)) = algebraMap E _ x := by
  rw [AlgEquiv.symm_apply_eq, awayCompletionEquiv_algebraMap]

include hA'' in
/-- The divisor of `ξ` on the annulus is a closed point, that is, `(ξ)` is a maximal ideal of
`B_[r,s]`, exactly when `(ξ)` is a maximal ideal of `W(A⁺)[1 / π]`, if `ξ` has exponent
`ρ ∈ [r, s]` and `A⁺` is as in the introduction. In other words, the untilt
`(W(A⁺) ⧸ (ξ))[1 / π]` is a field. -/
theorem isMaximal_span_toIntervalRing_iff
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    (span {ιB ξ}).IsMaximal ↔ (span {algebraMap (W A') E ξ}).IsMaximal :=
  (Ideal.bot_quotient_isMaximal_iff _).symm.trans <| (Ideal.isMaximal_iff_of_bijective _
    (h.quotientMap_awayToIntervalRing_bijective hpow hπ hc hr hs hA' hA'' hq hρ)).symm.trans
      (Ideal.bot_quotient_isMaximal_iff _)

end IsDistinguishedAt

/-- If the divisor of a distinguished element `ξ` on the annulus is a closed point, the completed
local ring at this point is a domain. -/
theorem IsDistinguished.isDomain_adicCompletion_intervalRing (hξ : ξ.IsDistinguished)
    [(span {ιB ξ}).IsMaximal] : IsDomain (AdicCompletion (span {ιB ξ}) B) :=
  AdicCompletion.isDomain_of_isMaximal_span <|
    isRegular_iff_mem_nonZeroDivisors.2 (hξ.toIntervalRing_mem_nonZeroDivisors ..)

/-- **The completed local ring of the annulus at a closed point** which is the divisor of a
distinguished element `ξ` is a discrete valuation ring. -/
theorem IsDistinguished.isDiscreteValuationRing_adicCompletion_intervalRing
    (hξ : ξ.IsDistinguished) [(span {ιB ξ}).IsMaximal] :
    let := hξ.isDomain_adicCompletion_intervalRing hpow hπ hc hr hs hA'
    IsDiscreteValuationRing (AdicCompletion (span {ιB ξ}) B) :=
  AdicCompletion.isDiscreteValuationRing_of_isMaximal_span <|
    isRegular_iff_mem_nonZeroDivisors.2 (hξ.toIntervalRing_mem_nonZeroDivisors ..)

/-! ### Independence of the annulus -/

section Restrict

variable {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s)

/-- The interval ring of the subinterval. -/
local notation "B'" => IntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂)

local notation "ιB'" => toIntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂) hA'

local notation "res" => intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂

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

/-- `restrictCompletionEquiv` extends the restriction `B_[r,s] → B_[r',s']`. -/
theorem IsDistinguishedAt.restrictCompletionEquiv_algebraMap
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (b : B) :
    h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ (algebraMap B _ b) =
      algebraMap B' _ (res b) := by
  rw [restrictCompletionEquiv_apply, AdicCompletion.mapₐ_algebraMap]

/-- The inverse of `restrictCompletionEquiv` sends the restriction of `b ∈ B_[r,s]` to `b`. -/
@[simp]
theorem IsDistinguishedAt.restrictCompletionEquiv_symm_algebraMap
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (b : B) :
    (h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ).symm
      (algebraMap B' _ (res b)) = algebraMap B _ b := by
  rw [AlgEquiv.symm_apply_eq, restrictCompletionEquiv_algebraMap]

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
  exact (AdicCompletion.mapₐ_mapₐ ..).trans (AdicCompletion.mapₐ_congr (fun b ↦ by simp) x)

include hA'' in
/-- **The identifications of the completed local rings are compatible with restriction**: the
isomorphisms `awayCompletionEquiv` for two nested annuli that contain the untilt differ by
`restrictCompletionEquiv`. Here `A⁺` is as in the introduction; the `q`-power map of `A` is then
surjective by `IsDistinguishedAt.pow_surjective`. -/
theorem IsDistinguishedAt.restrictCompletionEquiv_awayCompletionEquiv
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (x : AdicCompletion (span {algebraMap (W A') E ξ}) E) :
    h.restrictCompletionEquiv hpow hπ hc hr hs hA' h₁ h₁₂ h₂
        (h.pow_surjective hc.2.ne hA'' hq) hρ
        (h.awayCompletionEquiv hpow hπ hc hr hs hA' hA'' hq
          (Set.Icc_subset_uIcc ⟨h₁.trans hρ.1, hρ.2.trans h₂⟩) x) =
      h.awayCompletionEquiv hpow hπ hc _ _ hA' hA'' hq (Set.Icc_subset_uIcc hρ) x := by
  rw [restrictCompletionEquiv_apply, awayCompletionEquiv_apply, awayCompletionEquiv_apply]
  -- restriction is linear over `Wᵇ`, and `awayToIntervalRing` only over `O`
  rw [AdicCompletion.mapₐ_congr (f₁ := res) (f₂ := (res : B →ₐ[Wᵇ] B').restrictScalars O)
    (hf₂ := span_toIntervalRing_le_comap_intervalRingRestrict hpow hπ hc hr hs hA' h₁ h₁₂ h₂)
    fun _ ↦ (AlgHom.restrictScalars_apply ..).symm]
  exact (AdicCompletion.mapₐ_mapₐ ..).trans (AdicCompletion.mapₐ_congr (fun y ↦ by simp) x)

end Restrict

end TauCeti.RamifiedWittVector
