/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Ideal.Span.Comap
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Distinguished
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.UnitClosedBall
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.WittVector.Ramified.Complete
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Integral
import TauCeti.RingTheory.WittVector.Ramified.Quotient
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The interval ring modulo a distinguished element is the untilt

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`), for an `O`-algebra `A` with `π = 0` and a
power-multiplicative ring seminorm `f`, and let `A⁺ ⊆ A` be a subalgebra with
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}` whose `q`-power map is surjective; for instance, `(A, A⁺)` is a perfectoid
Tate pair. Let `ξ ∈ W(A⁺)` be a distinguished element of exponent `ρ ∈ [r, s]`
(`TauCeti.RamifiedWittVector.IsDistinguishedAt`): then `ξ = [ξ₀] + π u` for a unit `u`, and `[ξ₀]`
and `π` have the same absolute value at the exponent `ρ`. The *untilt* of `(A, A⁺)` defined by `ξ`
is `(W(A⁺) ⧸ (ξ))[1 / π]`, with the topology in which the image of `W(A⁺) ⧸ (ξ)` is open and carries
its `π`-adic topology.

This file shows that the closed Cartier divisor of `ξ` on the annulus is the untilt: the natural map

```text
(W(A⁺) ⧸ (ξ))[1 / π] → B_[r,s] ⧸ (ξ)
```

is an isomorphism, also of topological rings. In particular `B_[r,s] ⧸ (ξ)` depends only on `ξ`, and
restriction to a smaller annulus which still contains the exponent `ρ` does not change it; for this
last statement, it suffices that the `q`-power map of `A` is surjective and `A⁺ ⊆ {f ≤ 1}`. On
annuli which do not contain `ρ`, the divisor is empty
(`TauCeti.RamifiedWittVector.IsDistinguishedAt.isUnit_toIntervalRing`).

The ring `B_[r,s]` is defined for `r` and `s` in any order, so `ρ ∈ [r, s]` is expressed by the
unordered interval `Set.uIcc r s`.

The same holds for the infinitesimal neighbourhoods of the divisor: `(W(A⁺) ⧸ (ξⁿ))[1 / π]` is
isomorphic to `B_[r,s] ⧸ (ξⁿ)`, also as a topological ring, and restriction to a smaller annulus
which still contains the exponent `ρ` does not change this quotient.

## Proof outline

The key step concerns the ring `W(A⁺)[1 / π, 1 / [ξ₀]]`, whose image in `B_[r,s]` is dense: if
`‖z‖ ≤ c ^ (k + 1)`, where `c` is the value of `π`, then `z ∈ πᵏ W(A⁺) + (ξ)`. Write
`z = w / (π [ξ₀]) ^ n` with `w ∈ W(A⁺)`. The bound for `|w|_ρ` says that high powers of `ξ₀` divide
the first coordinates of `w`, so that `w ∈ (π, [ξ₀]) ^ (2 n + k)`. Modulo `ξ`, the
elements `π` and `[ξ₀]` are associated, and the denominator cancels.

By successive approximation, and because the ideal `(ξ)` of `B_[r,s]` is closed, every `b ∈ B_[r,s]`
with `‖b‖ ≤ c` is congruent to an element of `W(A⁺)` modulo `ξ`. Conversely, if `x ∈ W(A⁺)` is a
multiple of `ξ` in `B_[r,s]`, then approximating the quotient shows that the class of `x` in
`W(A⁺) ⧸ (ξ)` is divisible by all powers of `π`. It is therefore zero, since `W(A⁺) ⧸ (ξ)` is
`π`-adically separated. This also uses that `W(A⁺) ⧸ (ξ)` has no `π`-torsion. If `A⁺` is not
reduced, then `W(A⁺)` itself has `π`-torsion, but its coordinates are nilpotent, hence divisible in
`A⁺` by all powers of `ξ₀`, so that it lies in `(ξ)`.

The statements for `ξⁿ` follow by induction, since multiplication by `ξ` on `B_[r,s]` is injective
and decreases norms at most by the factor `c`.

## Main definitions

* `TauCeti.RamifiedWittVector.quotientToIntervalRingQuotient`: the map
  `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.

## Main results

* `TauCeti.RamifiedWittVector.IsDistinguishedAt.toIntervalRing_mem_span_iff`: the preimage of
  `ξ B_[r,s]` in `W(A⁺)` is `ξ W(A⁺)`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`:
  `B_[r,s] ⧸ (ξ)` is `(W(A⁺) ⧸ (ξ))[1 / π]`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.hasBasis_nhds_zero_quotientToIntervalRingQuotient`:
  the images of the ideals `(πⁿ)` of `W(A⁺) ⧸ (ξ)` are a basis of neighbourhoods of zero in
  `B_[r,s] ⧸ (ξ)`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective`:
  independence of the annulus.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.toIntervalRing_dvd_intervalRingRestrict_iff`:
  divisibility by `ξ` can be tested on a smaller annulus which contains the exponent of `ξ`, if the
  `q`-power map of `A` is surjective.

The versions of these results for the powers of `ξ`, in the namespace
`TauCeti.RamifiedWittVector.IsDistinguishedAt`, are `toIntervalRing_mem_span_pow_iff`,
`isLocalizationAway_quotientToIntervalRingQuotient_pow`,
`hasBasis_nhds_zero_quotientToIntervalRingQuotient_pow` and
`quotientMap_pow_intervalRingRestrict_bijective`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §11.3.
* The `p`-typical untilt `(W(R⁺) ⧸ J)[1 / [ϖ]]` of a Huber pair along an ideal `J` is constructed in
  `TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Basic`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace TauCeti.Huber
open Ideal (span)
open scoped Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r} {hs : 0 < s}
  {A' : Subalgebra O A} {hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1} (hA'' : ∀ a, f a < 1 → a ∈ A')
  {ξ : RamifiedWittVector π A'}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "L" => IntervalLocalization hpow hπ hc hr hs
local notation "B" => IntervalRing hpow hπ hc hr hs

/-- The map from integral Witt vectors to the interval ring. -/
local notation "ιB" => toIntervalRing hpow hπ hc hr hs hA'

/-! ### Small elements of the ring of bounded vectors with `π` inverted -/

/-- Let `w` lie in `(π, [ξ₀]) ^ m` for a distinguished `ξ`. Modulo `ξ`, some multiple `[ξ₀] ^ n e`
is `π ^ n`, and `w e` is divisible by `π ^ m`. -/
private theorem IsDistinguished.exists_sub_eq_mul_of_mem
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (hξ : ξ.IsDistinguished)
    (hπ' : algebraMap O A' π = 0) {w : W A'} {m n : ℕ}
    (hw : w ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ m) :
    ∃ e v t t' : W A', algebraMap O (W A') π ^ n - teichmuller (ξ.coeff 0) ^ n * e = ξ * t ∧
      w * e - algebraMap O (W A') π ^ m * v = ξ * t' := by
  replace hw := Ideal.mem_map_of_mem (Ideal.Quotient.mk (span {ξ})) hw
  rw [Ideal.map_pow, map_span_algebraMap_self_teichmuller_coeff_zero hπ' hq ξ,
    Ideal.span_singleton_pow] at hw
  obtain ⟨e, he⟩ := ((hξ.associated_mk_teichmuller hπ' hq).symm.pow_pow (n := n)).dvd
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 (Ideal.mul_mem_right (Ideal.Quotient.mk _ e) _ hw)
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  simp only [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    at he hv
  obtain ⟨t, ht⟩ := he
  obtain ⟨t', ht'⟩ := hv
  exact ⟨e, v, t, t', by simpa only [map_pow] using ht, by simpa only [map_pow] using ht'⟩

local notation "ιL" => toIntervalLocalization hpow hπ hc hr hs hA'

omit [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] in
include hA'' in
/-- An element `a` of `A'` with `f(a) ≤ f(ξ₀) ^ (n + 1)` is divisible by `ξ₀ ^ n` in `A'`. -/
private theorem IsDistinguishedAt.coeff_zero_pow_dvd (h : IsDistinguishedAt f c ρ ξ)
    (hc : c ∈ Set.Ioo 0 1) (hρ : 0 < ρ) {n : ℕ} {a : A'}
    (ha : f a ≤ f (ξ.coeff 0 : A) ^ (n + 1)) : ξ.coeff 0 ^ n ∣ a := by
  obtain ⟨b, hb⟩ := (h.isUnit_coeff_zero.pow n).dvd (a := (a : A))
  have hfb : f b < 1 := by
    rw [hb, pow_mul_apply_eq_pow_mul f h.map_coeff_zero_mul, pow_succ] at ha
    have h0 := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
    exact (le_of_mul_le_mul_left ha (pow_pos h0 n)).trans_lt (h.map_coeff_zero_lt_one hc.2 hρ.le)
  exact ⟨⟨b, hA'' b hfb⟩, Subtype.ext (by simpa using hb)⟩

include hπ hA'' in
/-- An integral Witt vector with `|w|_ρ ≤ c ^ (n + 1)` lies in `(π, [ξ₀]) ^ n`, if `ξ` has
exponent `ρ`. -/
private theorem IsDistinguishedAt.mem_span_pow_of_gaussNorm_le
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hc : c ∈ Set.Ioo 0 1) (hρ : 0 < ρ) {w : W A'} {n : ℕ}
    (hw : HasGaussNorm f c ρ (map (IsScalarTower.toAlgHom O A' A) w))
    (hn : gaussNorm f c ρ (map (IsScalarTower.toAlgHom O A' A) w) ≤ c ^ (n + 1)) :
    w ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ n := by
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  have h0 := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
  refine mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd (Subtype.ext (by simpa using hπ))
    hq fun i hi ↦ h.coeff_zero_pow_dvd hA'' hc hρ ?_
  -- the bound for the `i`-th term of the Gauss norm, in terms of `f(ξ₀) = c ^ ρ⁻¹`
  have hle := (gaussTerm_le_iff hc.1 hρ (pow_nonneg hc.1.le _) _ i).1 ((hw.gaussTerm_le i).trans hn)
  have hroot : c ^ ρ⁻¹ = f (ξ.coeff 0 : A) := by
    rw [← h.map_coeff_zero_rpow, Real.rpow_rpow_inv h0.le hρ.ne']
  simp only [coeff_map, IsScalarTower.coe_toAlgHom', Subalgebra.algebraMap_apply] at hle
  rw [div_eq_mul_inv, ← pow_sub₀ _ hc.1.ne' (by omega : i ≤ n + 1), ← Real.rpow_pow_comm hc.1.le,
    hroot, ← pow_mul] at hle
  refine hle.trans (pow_le_pow_of_le_one h0.le h1.le ?_)
  rw [Nat.sub_add_comm hi.le, add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.pow_pos Nat.card_pos) _

namespace IsDistinguishedAt

include hA'' in
/-- **The key step.** If `ξ` has exponent `ρ ∈ [r, s]`, then every bounded vector `z` with `π`
inverted such that `‖z‖ ≤ c ^ (k + 1)` is the sum of `πᵏ w` for an integral Witt vector `w` and of a
multiple of `ξ`. -/
private theorem exists_eq_of_norm_le
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {z : L} {k : ℕ} (hz : ‖z‖ ≤ c ^ (k + 1)) :
    ∃ (w : W A') (l : L), z = algebraMap O L π ^ k * ιL w + ιL ξ * l := by
  have hρ0 : 0 < ρ := (lt_min hr hs).trans_le hρ.1
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  -- after multiplication by powers of `π` and `[ξ₀]`, `z` becomes an integral Witt vector `w` whose
  -- size puts it into a power of `(π, [ξ₀])`
  obtain ⟨n, y, w, hy, hw⟩ := exists_algebraMap_self_pow_mul_eq_and_boundedTeichmuller_pow_mul_eq
    hpow hπ hc hr hs hA' one_pos (by simpa using hA'')
    (h.map_coeff_zero_lt_one hc.2 hρ0.le) z
  have hbdd (x : Wᵇ) {σ : ℝ} (hσ : 0 < σ) : HasGaussNorm f c σ (x : W A) :=
    hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ x.property hc.1.le hc.2.le hσ.le
  have hyρ : gaussNorm f c ρ (y : W A) ≤ c ^ (n + k + 1) := by
    have hmax : gaussNorm f c ρ (y : W A) ≤
        max (gaussNorm f c r (y : W A)) (gaussNorm f c s (y : W A)) := by
      rcases Set.mem_uIcc.1 hρ with h | h
      · exact gaussNorm_le_max_of_mem_Icc (apply_nonneg f) hc.1.le hr.le h (hbdd y hr) (hbdd y hs)
      · rw [max_comm]
        exact gaussNorm_le_max_of_mem_Icc (apply_nonneg f) hc.1.le hs.le h (hbdd y hs) (hbdd y hr)
    refine hmax.trans ?_
    rw [← IntervalLocalization.norm_algebraMap hpow hπ hc hr hs, ← hy,
      IntervalLocalization.norm_algebraMap_self_pow_mul, add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left hz (pow_pos hc.1 n).le
  -- multiplication by `[ξ₀]` multiplies the Gauss norm for `ρ` by `c`
  have hcoe := coe_mapBounded (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
    hπ hA' w
  have hwρ : gaussNorm f c ρ (map (IsScalarTower.toAlgHom O A' A) w) ≤ c ^ (n + (n + k) + 1) := by
    have hmul := pow_mul_apply_eq_pow_mul (gaussNorm f c ρ : W A → ℝ)
      (x := teichmuller (ξ.coeff 0 : A)) (fun x ↦ by
        rw [gaussNorm_teichmuller_mul h.map_coeff_zero_mul, gaussNorm_teichmuller hρ0]) n (y : W A)
    rw [gaussNorm_teichmuller hρ0, h.map_coeff_zero_rpow] at hmul
    simp only [← hcoe, ← hw, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_boundedTeichmuller, hmul]
    rw [add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left hyρ (pow_pos hc.1 n).le
  have hmem := h.mem_span_pow_of_gaussNorm_le (hπ := hπ) hA'' hq hc hρ0 (hcoe ▸ hbdd _ hρ0) hwρ
  -- modulo `ξ`, this gives `[ξ₀]ⁿ e ≡ πⁿ` and `w e ≡ π ^ (2 n + k) v`
  obtain ⟨e, v, t, t', ht, ht'⟩ := h.isDistinguished.exists_sub_eq_mul_of_mem hq hπ' hmem
  obtain ⟨p, hp⟩ := (IntervalLocalization.isUnit_algebraMap_self hpow hπ hc hr hs).exists_right_inv
  replace hp : algebraMap O L π ^ (n + n) * p ^ (n + n) = 1 := pow_mul_pow_eq_one (n + n) hp
  replace hw : ιL (teichmuller (ξ.coeff 0)) ^ n * (algebraMap O L π ^ n * z) = ιL w := by
    simp only [hy, toIntervalLocalization_apply, ← hw, mapBounded_teichmuller,
      Subalgebra.algebraMap_apply, map_mul, map_pow]
  replace ht := congrArg ιL ht
  replace ht' := congrArg ιL ht'
  simp only [map_mul, map_sub, map_pow, AlgHom.commutes] at ht ht'
  refine ⟨v, p ^ (n + n) * (ιL t' + ιL t * algebraMap O L π ^ n * z), ?_⟩
  linear_combination p ^ (n + n) * ht' + p ^ (n + n) * algebraMap O L π ^ n * z * ht +
    p ^ (n + n) * ιL e * hw + (algebraMap O L π ^ k * ιL v - z) * hp

include hA'' in
/-- If an integral Witt vector is a multiple of `ξ` in the ring of bounded vectors with `π`
inverted, then it is one in `W(A')`. -/
private theorem mem_span_of_toIntervalLocalization_eq_mul
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    {x : W A'} {l : L} (hx : ιL x = ιL ξ * l) : x ∈ span {ξ} := by
  have hρ : 0 < ρ := h.exponent_pos (apply_nonneg f _) (by simpa using hA' (ξ.coeff 0)) hc
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  let := (toIntervalLocalization hpow hπ hc hr hs hA').toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap O (W A') π * teichmuller (ξ.coeff 0)) L :=
    isLocalizationAway_intervalLocalization hpow hπ hc hr hs hA'
      ⟨0, fun _ _ h ↦ congrArg _ (FaithfulSMul.algebraMap_injective A' A h)⟩
      one_pos (by simpa using hA'') (by simpa using h.isUnit_coeff_zero)
      (by simpa using h.map_coeff_zero_lt_one hc.2 hρ.le)
  -- `ξ` divides `(π [ξ₀]) ^ n x` in `W(A')`
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_dvd_algebraMap_iff (S := L)
    (algebraMap O (W A') π * teichmuller (ξ.coeff 0)) (a := ξ) (b := x)).1 <| by
      simpa only [AlgHom.algebraMap_toAlgebra_apply] using Dvd.intro l hx.symm
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_mul] at hn
  -- `π` and `[ξ₀]` are associated nonzerodivisors modulo `ξ`
  have hreg := mk_algebraMap_self_mem_nonZeroDivisors hπ' hq h.coeff_zero_mem_nonZeroDivisors
    fun a ha n ↦ h.coeff_zero_pow_dvd hA'' hc hρ <|
      (hpow.eq_zero_of_isNilpotent (map_zero f) (ha.map A'.val)).trans_le
        (pow_nonneg (apply_nonneg f _) _)
  obtain ⟨u, hu⟩ := h.isDistinguished.associated_mk_teichmuller hπ' hq
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact mem_nonZeroDivisors_iff_left.1 (pow_mem (mul_mem hreg
    (hu ▸ mul_mem hreg u.isUnit.mem_nonZeroDivisors)) n) _ hn

include hA'' in
/-- A sequence of bounded vectors with `π` inverted that starts at `0` and has increments
`‖l (n + 1) - l n‖ ≤ c ^ (n + 1)` converges modulo `ξ` to an integral Witt vector. -/
private theorem exists_limit
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {l : ℕ → L} (hl0 : l 0 = 0)
    (hl : ∀ n, ‖l (n + 1) - l n‖ ≤ c ^ (n + 1)) :
    ∃ (v : W A') (m : ℕ → L), ∀ N, ∃ t : W A',
      l N = ιL v + ιL ξ * m N + algebraMap O L π ^ N * ιL t := by
  have := isAdicComplete_span_algebraMap_self (π := π) (A := A')
    (Subtype.ext (by simpa using hπ))
  choose w m hwm using fun n ↦ h.exists_eq_of_norm_le (hA' := hA') hA'' hq hρ (hl n)
  -- the sum of the `πⁿ wₙ` converges `π`-adically
  obtain ⟨v, hv⟩ := IsAdicComplete.exists_smodEq_sum_range
    (Ideal.mem_span_singleton_self (algebraMap O (W A') π)) w
  refine ⟨v, fun N ↦ ∑ n ∈ Finset.range N, m n, fun N ↦ ?_⟩
  obtain ⟨t, ht⟩ := (sModEq_span_singleton_pow_iff _ _ _ N).1 (hv N)
  simp only [smul_eq_mul] at ht
  have hlN : l N = ιL (∑ n ∈ Finset.range N, algebraMap O (W A') π ^ n * w n) +
      ιL ξ * ∑ n ∈ Finset.range N, m n := by
    rw [← sub_zero (l N), ← hl0, ← Finset.sum_range_sub, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hwm, map_mul, map_pow, AlgHom.commutes]
  replace ht := congrArg ιL ht
  rw [map_mul, map_pow, AlgHom.commutes, map_sub] at ht
  exact ⟨t, by linear_combination hlN + ht⟩

/-! ### The interval ring modulo a distinguished element

As in the introduction, the results of this section on elements `ξ` with an exponent assume that
`A⁺` contains `{f < 1}` and that the `q`-power map of `A⁺` is surjective. -/

variable (hA') in
include hA'' in
/-- **Small functions are integral modulo `ξ`.** If `ξ` has some exponent, then every `b ∈ B_[r,s]`
with `‖b‖ ≤ c` is congruent to an element of `W(A⁺)` modulo `ξ`. -/
theorem exists_sub_toIntervalRing_mem_span
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    {b : B} (hb : ‖b‖ ≤ c) : ∃ w : W A', b - ιB w ∈ span {ιB ξ} := by
  by_cases hρ : ρ ∈ Set.uIcc r s
  swap
  · exact ⟨0, Ideal.mem_span_singleton.2
      (h.isUnit_toIntervalRing hpow hπ hc hr hs hA' hρ).dvd⟩
  -- approximate `b` by bounded vectors `l n` with `π` inverted, starting with `l 0 = 0`
  have happrox (n : ℕ) : ∃ l : L, ‖b - l‖ ≤ c ^ (n + 1) ∧ (n = 0 → l = 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, by simpa using hb, fun _ ↦ rfl⟩
    · obtain ⟨l, hl⟩ := Completion.denseRange_coe.exists_dist_lt b (pow_pos hc.1 (n + 1))
      exact ⟨l, dist_eq_norm b (l : B) ▸ hl.le, fun h ↦ absurd h hn.ne'⟩
  choose l hl hl0 using happrox
  have hdiff (n : ℕ) : ‖l (n + 1) - l n‖ ≤ c ^ (n + 1) := by
    rw [← Completion.norm_coe, Completion.coe_sub]
    refine (IsUltrametricDist.norm_sub_le_max_norm_sub _ b _).trans (max_le ?_ ?_) <;>
      rw [norm_sub_rev]
    · exact (hl (n + 1)).trans (pow_le_pow_of_le_one hc.1.le hc.2.le (n + 1).le_succ)
    · exact hl n
  obtain ⟨v, m, hvm⟩ := h.exists_limit (hA' := hA') hA'' hq hρ (hl0 0 rfl) hdiff
  refine ⟨v, (h.isDistinguished.isClosed_span_toIntervalRing hpow hπ hc hr hs hA').closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc.2
  obtain ⟨t, ht⟩ := hvm N
  refine ⟨ιB ξ * m N, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  have hlN : (l N : B) = ιB v + ιB ξ * m N + algebraMap O B π ^ N * ιB t := by
    rw [ht, ← map_pow, ← map_pow]
    simp only [Completion.algebraMap_def, Completion.coe_add, Completion.coe_mul,
      coe_toIntervalLocalization]
  have hsub : b - ιB v - ιB ξ * m N = (b - l N) + algebraMap O B π ^ N * ιB t := by
    linear_combination hlN
  rw [dist_eq_norm, hsub]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hl N).trans
    (pow_le_pow_of_le_one hc.1.le hc.2.le N.le_succ)) ?_)).trans_lt hN
  rw [norm_algebraMap_self_pow_mul_intervalRing]
  exact mul_le_of_le_one_right (pow_pos hc.1 N).le
    (norm_toIntervalRing_le_one hpow hπ hc hr hs hA' t)

include hA'' in
/-- **The preimage of `ξ B_[r,s]` under `W(A⁺) → B_[r,s]` is `ξ W(A⁺)`** for a distinguished element
`ξ` of exponent `ρ ∈ [r, s]`. -/
theorem toIntervalRing_mem_span_iff
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {x : W A'} : ιB x ∈ span {ιB ξ} ↔ x ∈ span {ξ} := by
  have := isAdicComplete_quotient_span_singleton (π := π) (A := A')
    (Subtype.ext (by simpa using hπ)) h.coeff_zero_mem_nonZeroDivisors
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- the class of `x` is divisible by all powers of `π` in `W(A') ⧸ (ξ)`
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine IsHausdorff.eq_zero_of_forall_pow_dvd (Ideal.Quotient.mk (span {ξ})
      (algebraMap O (W A') π)) fun k ↦ ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨l, hl⟩ := Completion.denseRange_coe.exists_dist_lt b (pow_pos hc.1 (k + 1))
    rw [dist_eq_norm] at hl
    have hcoe : ((ιL x - ιL ξ * l : L) : B) = ιB ξ * (b - l) := by
      simp only [Completion.coe_sub, Completion.coe_mul, coe_toIntervalLocalization]
      linear_combination -hb
    have hz : ‖ιL x - ιL ξ * l‖ ≤ c ^ (k + 1) := by
      rw [← Completion.norm_coe, hcoe]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_toIntervalRing_le_one hpow hπ hc hr hs hA' ξ)).trans hl.le)
    obtain ⟨w, l', hw⟩ := h.exists_eq_of_norm_le (hA' := hA') hA'' hq hρ hz
    have hmem : x - algebraMap O _ π ^ k * w ∈ span {ξ} :=
      h.mem_span_of_toIntervalLocalization_eq_mul (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
        (hs := hs) (hA' := hA') hA'' hq (l := l + l') <| by
          simp only [map_sub, map_mul, map_pow, AlgHom.commutes]
          linear_combination hw
    rw [(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hmem, map_mul, map_pow]
    exact dvd_mul_right _ _
  · rw [Ideal.mem_span_singleton] at hx ⊢
    exact map_dvd ιB hx

include hA'' in
/-- **The preimage of `ξⁿ B_[r,s]` under `W(A⁺) → B_[r,s]` is `ξⁿ W(A⁺)`** for a distinguished
element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem toIntervalRing_mem_span_pow_iff
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (n : ℕ) {x : W A'} :
    ιB x ∈ span {ιB (ξ ^ n)} ↔ x ∈ span {ξ ^ n} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, map_dvd ιB⟩
  refine pow_dvd_of_map_pow_dvd ιB (isRegular_iff_mem_nonZeroDivisors.2 <|
    h.isDistinguished.toIntervalRing_mem_nonZeroDivisors hpow hπ hc hr hs hA') (fun a ha ↦ ?_)
      (map_pow ιB ξ n ▸ hx)
  rw [← Ideal.mem_span_singleton] at ha ⊢
  exact (h.toIntervalRing_mem_span_iff hA'' hq hρ).1 ha

end IsDistinguishedAt

variable (hpow hπ hc hr hs hA' ξ) in
/-- **The map `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.** If `ξ` has exponent
`ρ ∈ [r, s]` and `A⁺` is as in the introduction, it is the localization that inverts `π`
(`IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`). -/
noncomputable def quotientToIntervalRingQuotient : W A' ⧸ span {ξ} →ₐ[O] B ⧸ span {ιB ξ} :=
  Ideal.quotientMapₐ _ ιB <| Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl

@[simp]
theorem quotientToIntervalRingQuotient_mk (x : W A') :
    quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (ιB x) := by
  rw [quotientToIntervalRingQuotient, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

/-- `π` is a unit of `B_[r,s] ⧸ (ξ)`. -/
private theorem isUnit_algebraMap_self_quotient :
    IsUnit (algebraMap O (B ⧸ span {ιB ξ}) π) := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.map _

namespace IsDistinguishedAt

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- If `ξ` has exponent `ρ ∈ [r, s]`, then `W(A⁺) ⧸ (ξⁿ)` embeds into `B_[r,s] ⧸ (ξⁿ)`. -/
theorem quotientToIntervalRingQuotient_pow_injective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (n : ℕ) :
    Function.Injective (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)) :=
  -- by definition, the function underlying `Ideal.quotientMapₐ` is `Ideal.quotientMap`
  Ideal.quotientMap_injective' (f := (ιB : W A' →+* B))
    (H := Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)
    fun _ hx ↦ (h.toIntervalRing_mem_span_pow_iff hA'' hq hρ n).1 hx

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- If `ξ` has exponent `ρ ∈ [r, s]`, then `W(A⁺) ⧸ (ξ)` embeds into `B_[r,s] ⧸ (ξ)`. -/
theorem quotientToIntervalRingQuotient_injective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    Function.Injective (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ) := by
  have := h.quotientToIntervalRingQuotient_pow_injective hpow hπ hc hr hs hA' hA'' hq hρ 1
  rwa [pow_one] at this

variable (hA') in
include hA'' in
/-- If `ξ` has some exponent, then an element of `B_[r,s]` of norm at most `c ^ (n + 1)` is `πⁿ`
times an element of `W(A⁺)` modulo `ξ`. -/
theorem exists_quotientToIntervalRingQuotient_eq
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    {b : B} {n : ℕ} (hb : ‖b‖ ≤ c ^ (n + 1)) :
    ∃ w, quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ
      (Ideal.Quotient.mk _ (algebraMap O (W A') π) ^ n * w) = Ideal.Quotient.mk _ b := by
  obtain ⟨b, rfl⟩ := ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs
    ).isUnit.pow n).dvd (a := b)
  rw [norm_algebraMap_self_pow_mul_intervalRing, pow_succ] at hb
  obtain ⟨w, hw⟩ := h.exists_sub_toIntervalRing_mem_span hA' hA'' hq
    (le_of_mul_le_mul_left hb (pow_pos hc.1 n))
  refine ⟨Ideal.Quotient.mk _ w, ?_⟩
  have hw' : Ideal.Quotient.mk (span {ιB ξ}) b = Ideal.Quotient.mk _ (ιB w) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hw
  simp only [map_mul, map_pow, quotientToIntervalRingQuotient_mk, AlgHom.commutes, hw']

variable (hA') in
include hA'' in
/-- **Small functions are integral modulo `ξⁿ`.** If `ξ` has some exponent, then an element of
`B_[r,s]` of norm at most `c ^ (k + 2 n)` is `πᵏ` times an element of `W(A⁺)` modulo `ξⁿ`. For
`n = 1` the exponent `k + 1` suffices, by `exists_quotientToIntervalRingQuotient_eq`. -/
theorem exists_quotientToIntervalRingQuotient_pow_eq
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ) (n : ℕ)
    {b : B} {k : ℕ} (hb : ‖b‖ ≤ c ^ (k + 2 * n)) :
    ∃ w, quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)
      (Ideal.Quotient.mk _ (algebraMap O (W A') π) ^ k * w) = Ideal.Quotient.mk _ b := by
  suffices H : ∃ w : W A', ιB (ξ ^ n) ∣ ιB (algebraMap O (W A') π ^ k * w) - b by
    obtain ⟨w, hw⟩ := H
    refine ⟨Ideal.Quotient.mk _ w, ?_⟩
    rw [← map_pow, ← map_mul, quotientToIntervalRingQuotient_mk]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hw)
  induction n generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    -- write `b = π ^ (k + 2 n + 1) w - ξ b₁`; the bound for `ξ b₁` gives one for `b₁`
    obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRingQuotient_eq hA' hA'' hq
      (n := k + 2 * n + 1) hb
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_pow, ← map_mul, quotientToIntervalRingQuotient_mk, Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hw
    obtain ⟨b₁, hb₁⟩ := hw
    have hle : c * ‖b₁‖ ≤ c * c ^ (k + 2 * n) := by
      refine (h.isDistinguished.mul_norm_le_intervalRing hpow hπ hc hr hs hA' b₁).trans ?_
      rw [← hb₁, ← pow_succ']
      refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_
        (hb.trans (pow_le_pow_of_le_one hc.1.le hc.2.le (by omega))))
      rw [map_mul, map_pow, AlgHom.commutes, norm_algebraMap_self_pow_mul_intervalRing]
      exact mul_le_of_le_one_right (pow_pos hc.1 _).le
        (norm_toIntervalRing_le_one hpow hπ hc hr hs hA' w)
    obtain ⟨w₁, l, hl⟩ := ih (le_of_mul_le_mul_left hle hc.1)
    refine ⟨algebraMap O (W A') π ^ (2 * n + 1) * w - ξ * w₁, -l, ?_⟩
    simp only [map_mul, map_sub, map_pow, AlgHom.commutes] at hb₁ hl ⊢
    linear_combination hb₁ - ιB ξ * hl

include hA'' in
/-- Every element of `B_[r,s] ⧸ (ξⁿ)` comes from `W(A⁺) ⧸ (ξⁿ)` after multiplication by a power
of `π`. -/
private theorem exists_pow_mul_eq_quotientToIntervalRingQuotient
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ) (n : ℕ)
    (b : B ⧸ span {ιB (ξ ^ n)}) :
    ∃ (k : ℕ) (w : W A' ⧸ span {ξ ^ n}),
      algebraMap O _ π ^ k * b = quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n) w := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨k, hk⟩ := exists_mul_pow_lt ‖b‖ hc.2 (pow_pos hc.1 (0 + 2 * n))
  obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRingQuotient_pow_eq hA' hA'' hq n
    (b := algebraMap O B π ^ k * b)
    (by rw [norm_algebraMap_self_pow_mul_intervalRing, mul_comm]; exact hk.le)
  exact ⟨k, _, by rw [hw, map_mul, map_pow (Ideal.Quotient.mk _), Ideal.Quotient.mk_algebraMap]⟩

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- **The finite thickenings of the untilt**: `B_[r,s] ⧸ (ξⁿ)` is `(W(A⁺) ⧸ (ξⁿ))[1 / π]`, for a
distinguished element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem isLocalizationAway_quotientToIntervalRingQuotient_pow
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) (n : ℕ) :
    letI := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (span {ξ ^ n}) (algebraMap O (W A') π))
      (B ⧸ span {ιB (ξ ^ n)}) := by
  let := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)).toRingHom.toAlgebra
  have hmap := AlgHom.algebraMap_toAlgebra_apply
    (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n))
  have hself : algebraMap _ (B ⧸ span {ιB (ξ ^ n)}) (Ideal.Quotient.mk (span {ξ ^ n})
      (algebraMap O (W A') π)) = algebraMap O _ π := by
    rw [hmap, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  refine IsLocalization.Away.mk _ ?_ (fun b ↦ ?_) fun x y hxy ↦ ?_
  · rw [hself]
    exact isUnit_algebraMap_self_quotient
  · obtain ⟨k, w, hw⟩ := h.exists_pow_mul_eq_quotientToIntervalRingQuotient hA'' hq n b
    exact ⟨k, w, by rw [hself, mul_comm, hw, hmap]⟩
  · rw [hmap, hmap] at hxy
    exact ⟨0, congrArg _
      (h.quotientToIntervalRingQuotient_pow_injective hpow hπ hc hr hs hA' hA'' hq hρ n hxy)⟩

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- **`B_[r,s] ⧸ (ξ)` is the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`** defined by `ξ`, for a distinguished
element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem isLocalizationAway_quotientToIntervalRingQuotient
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    letI := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
      (B ⧸ span {ιB ξ}) := by
  have := h.isLocalizationAway_quotientToIntervalRingQuotient_pow hpow hπ hc hr hs hA' hA'' hq hρ 1
  rwa [pow_one] at this

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- **The topology of `B_[r,s] ⧸ (ξⁿ)`**: if `ξ` has some exponent, then the images of the ideals
`(πᵏ)` of `W(A⁺) ⧸ (ξⁿ)` are a basis of neighbourhoods of zero. So the finite thickenings of the
untilt, computed on any annulus that contains it, carry the topology in which the image of
`W(A⁺) ⧸ (ξⁿ)` is open with its `π`-adic topology. -/
theorem hasBasis_nhds_zero_quotientToIntervalRingQuotient_pow
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ) (n : ℕ) :
    letI := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)).toRingHom.toAlgebra
    (𝓝 (0 : B ⧸ span {ιB (ξ ^ n)})).HasBasis (fun _ : ℕ ↦ True) fun k ↦
      (awayNhd (Ideal.Quotient.mk (span {ξ ^ n}) (algebraMap O (W A') π))
        (B ⧸ span {ιB (ξ ^ n)}) k : Set (B ⧸ span {ιB (ξ ^ n)})) := by
  let := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n)).toRingHom.toAlgebra
  have hmap := AlgHom.algebraMap_toAlgebra_apply
    (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' (ξ ^ n))
  have hmk : IsOpenQuotientMap (Ideal.Quotient.mk (span {ιB (ξ ^ n)})) :=
    QuotientRing.isOpenQuotientMap_mk _
  rw [← map_zero (Ideal.Quotient.mk (span {ιB (ξ ^ n)})), ← hmk.map_nhds_eq]
  refine ((Metric.nhds_basis_closedBall_pow hc.1 hc.2).map _).to_hasBasis (fun k _ ↦
    ⟨k, trivial, fun x hx ↦ ?_⟩) fun k _ ↦ ⟨k + 2 * n, trivial, ?_⟩
  · obtain ⟨w, rfl⟩ := mem_awayNhd.1 hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨ιB (algebraMap O _ π ^ k * w), ?_, by
      simp only [hmap, map_mul, map_pow, quotientToIntervalRingQuotient_mk]⟩
    rw [mem_closedBall_zero_iff, map_mul, map_pow, AlgHom.commutes,
      norm_algebraMap_self_pow_mul_intervalRing]
    exact mul_le_of_le_one_right (pow_pos hc.1 k).le
      (norm_toIntervalRing_le_one hpow hπ hc hr hs hA' w)
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRingQuotient_pow_eq hA' hA'' hq n
      (mem_closedBall_zero_iff.1 hb)
    exact mem_awayNhd.2 ⟨w, by rw [hmap, hw]⟩

variable (hpow hπ hc hr hs hA') in
include hA'' in
/-- **The topology of `B_[r,s] ⧸ (ξ)`**: if `ξ` has some exponent `ρ`, then the images of the ideals
`(πⁿ)` of `W(A⁺) ⧸ (ξ)` are a basis of neighbourhoods of zero. If `ρ ∈ [r, s]`, then `B_[r,s] ⧸ (ξ)`
is the untilt defined by `ξ` (`isLocalizationAway_quotientToIntervalRingQuotient`), and this is its
topology. Otherwise `B_[r,s] ⧸ (ξ)` is zero. -/
theorem hasBasis_nhds_zero_quotientToIntervalRingQuotient
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ) :
    letI := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    (𝓝 (0 : B ⧸ span {ιB ξ})).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
        (B ⧸ span {ιB ξ}) n : Set (B ⧸ span {ιB ξ})) := by
  have := h.hasBasis_nhds_zero_quotientToIntervalRingQuotient_pow hpow hπ hc hr hs hA' hA'' hq 1
  rwa [pow_one] at this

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

include hA'' in
/-- `IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective` for a subalgebra `A'` which
contains `{f < 1}` and has surjective `q`-power map: both sides are `(W(A') ⧸ (ξ))[1 / π]`. The
ideals are variables, so that `A'` can be changed. -/
private theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective_aux
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') {I : Ideal B} {J : Ideal B'} (hI : I = span {ιB ξ})
    (hJ : J = span {ιB' ξ}) (hIJ : I ≤ J.comap (res : B →+* B')) :
    Function.Bijective (Ideal.quotientMap J (res : B →+* B') hIJ) := by
  subst hI hJ
  let := (quotientToIntervalRingQuotient hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  let := (quotientToIntervalRingQuotient hpow hπ hc (hr.trans_le h₁)
    ((hr.trans_le h₁).trans_le h₁₂) hA' ξ).toRingHom.toAlgebra
  have := h.isLocalizationAway_quotientToIntervalRingQuotient hpow hπ hc hr hs hA' hA''
    hq (Set.Icc_subset_uIcc ⟨h₁.trans hρ.1, hρ.2.trans h₂⟩)
  have := h.isLocalizationAway_quotientToIntervalRingQuotient hpow hπ hc
    (hr.trans_le h₁) ((hr.trans_le h₁).trans_le h₁₂) hA' hA'' hq (Set.Icc_subset_uIcc hρ)
  refine IsLocalization.bijective
    (.powers (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))) _ (RingHom.ext fun w ↦ ?_)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  simp [AlgHom.algebraMap_toAlgebra_apply]

variable (hpow hπ hc hr hs hA') in
/-- **The quotient by `ξ` does not depend on the annulus**: if `ξ` has exponent `ρ ∈ [r', s']`, then
restriction induces an isomorphism `B_[r,s] ⧸ (ξ) ≃ B_[r',s'] ⧸ (ξ)`. Here the `q`-power map of `A`
is surjective, and `A⁺` is any subalgebra on which `f ≤ 1`. -/
theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') :
    Function.Bijective (Ideal.quotientMap (span {ιB' ξ}) (res : B →+* B') (I := span {ιB ξ})
      (Ideal.span_singleton_le_comap_span_singleton_iff.2 (by simp))) := by
  -- replace `A'` by the larger algebra `A₀ = {f ≤ 1}`
  have hf : IsNonarchimedean f :=
    hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  let A₀ : Subalgebra O A := hf.unitClosedBall
    (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  have hle : A' ≤ A₀ := fun a ha ↦
    IsNonarchimedean.mem_unitClosedBall.2 (by simpa using hA' ⟨a, ha⟩)
  exact (h.map_inclusion hle).quotientMap_intervalRingRestrict_bijective_aux
    (hA' := fun a ↦ by simpa using IsNonarchimedean.mem_unitClosedBall.1 a.property)
    (fun a ha ↦ IsNonarchimedean.mem_unitClosedBall.2 ha.le) h₁ h₁₂ h₂
    (hpow.pow_surjective_unitClosedBall hq) hρ
    (by rw [toIntervalRing_map_inclusion]) (by rw [toIntervalRing_map_inclusion]) _

/-- If `ξ` has exponent `ρ ∈ [r', s']`, and the `q`-power map of `A` is surjective, then a function
on the annulus with exponents in `[r, s]` is divisible by `ξ` if and only if its restriction to
`[r', s']` is. -/
theorem IsDistinguishedAt.toIntervalRing_dvd_intervalRingRestrict_iff
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') {b : B} : ιB' ξ ∣ res b ↔ ιB ξ ∣ b := by
  have h := (h.quotientMap_intervalRingRestrict_bijective hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq
    hρ).injective.eq_iff (a := Ideal.Quotient.mk _ b) (b := 0)
  rw [map_zero, Ideal.quotientMap_mk, RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at h
  exact h

variable (hpow hπ hc hr hs hA') in
/-- **The finite thickenings of the divisor of `ξ` do not depend on the annulus**: if `ξ` has
exponent `ρ ∈ [r', s']`, then restriction induces isomorphisms
`B_[r,s] ⧸ (ξ)ⁿ ≃ B_[r',s'] ⧸ (ξ)ⁿ`. The hypotheses on `A` and `A⁺` are those of
`IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective`. -/
theorem IsDistinguishedAt.quotientMap_pow_intervalRingRestrict_bijective
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') (n : ℕ) {hn : span {ιB ξ} ^ n ≤ (span {ιB' ξ} ^ n).comap res} :
    Function.Bijective (Ideal.quotientMap (span {ιB' ξ} ^ n) (res : B →+* B') hn) := by
  have hξ : (res : B →+* B') (ιB ξ) = ιB' ξ := by
    rw [RingHom.coe_coe, intervalRingRestrict_toIntervalRing]
  refine Ideal.quotientMap_pow_bijective_of_isRegular _ rfl (by rw [hξ]) ?_
    (h.quotientMap_intervalRingRestrict_bijective hpow hπ hc hr hs hA' h₁ h₁₂ h₂ hq hρ) n
  rw [hξ, isRegular_iff_mem_nonZeroDivisors]
  exact h.isDistinguished.toIntervalRing_mem_nonZeroDivisors ..

end Restrict

end TauCeti.RamifiedWittVector
