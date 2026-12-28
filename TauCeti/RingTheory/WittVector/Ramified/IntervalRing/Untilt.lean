/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Distinguished
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.RingTheory.WittVector.Ramified.Complete
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The interval ring modulo a distinguished element is the untilt

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`), for an `O`-algebra `A` with `π = 0` and a
power-multiplicative ring seminorm `f`, and let `A⁺ ⊆ A` be a perfect subalgebra with
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`; for instance, `(A, A⁺)` is a perfectoid Tate pair. Let `ξ ∈ W(A⁺)` be a
distinguished element of exponent `ρ ∈ [r, s]` (`TauCeti.RamifiedWittVector.IsDistinguishedAt`):
then `ξ = [ξ₀] + π u` for a unit `u`, and `[ξ₀]` and `π` have the same absolute value at the
exponent `ρ`. The *untilt* of `(A, A⁺)` defined by `ξ` is `(W(A⁺) ⧸ (ξ))[1 / π]`, with the topology
in which the image of `W(A⁺) ⧸ (ξ)` is open and carries its `π`-adic topology.

This file shows that the closed Cartier divisor of `ξ` on the annulus is the untilt: the natural map

```text
(W(A⁺) ⧸ (ξ))[1 / π] → B_[r,s] ⧸ (ξ)
```

is an isomorphism, also of topological rings. In particular `B_[r,s] ⧸ (ξ)` depends only on `ξ`, and
restriction to a smaller annulus which still contains the exponent `ρ` does not change it; for this
last statement, it suffices that `A` is perfect and `A⁺ ⊆ {f ≤ 1}`. On annuli which do not contain
`ρ`, the divisor is empty (`TauCeti.RamifiedWittVector.IsDistinguishedAt.isUnit_toIntervalRing`).

The ring `B_[r,s]` is defined for `r` and `s` in any order, so `ρ ∈ [r, s]` is expressed by the
unordered interval `Set.uIcc r s`.

## Proof outline

The key step concerns the dense subring `W(A⁺)[1 / π, 1 / [ξ₀]]` of `B_[r,s]`: if
`‖z‖ ≤ c ^ (k + 1)`, where `c` is the value of `π`, then `z ∈ πᵏ W(A⁺) + (ξ)`. Write
`z = w / (π [ξ₀]) ^ n` with `w ∈ W(A⁺)`. The bound for `|w|_ρ` says that high powers of `ξ₀` divide
the first coordinates of `w`, so that `w ∈ (π, [ξ₀]) ^ (2 n + k)`. Modulo `ξ`, the
elements `π` and `[ξ₀]` are associated, and the denominator cancels.

By successive approximation, and because the ideal `(ξ)` of `B_[r,s]` is closed, every `b ∈ B_[r,s]`
with `‖b‖ ≤ c` is congruent to an element of `W(A⁺)` modulo `ξ`. Conversely, if `x ∈ W(A⁺)` is a
multiple of `ξ` in `B_[r,s]`, then approximating the quotient shows that the class of `x` in
`W(A⁺) ⧸ (ξ)` is divisible by all powers of `π`. It is therefore zero, since `W(A⁺) ⧸ (ξ)` is
`π`-adically separated.

## Main definitions

* `TauCeti.RamifiedWittVector.quotientToIntervalRing`: the map `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.

## Main results

* `TauCeti.RamifiedWittVector.IsDistinguishedAt.toIntervalRing_mem_span_iff`:
  `ξ B_[r,s] ∩ W(A⁺) = ξ W(A⁺)`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRing`:
  `B_[r,s] ⧸ (ξ)` is `(W(A⁺) ⧸ (ξ))[1 / π]`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.hasBasis_nhds_zero_quotientToIntervalRing`: the
  images of the ideals `(πⁿ)` of `W(A⁺) ⧸ (ξ)` are a basis of neighbourhoods of zero in
  `B_[r,s] ⧸ (ξ)`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective`:
  independence of the annulus.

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
  {A' : Subalgebra O A} {hA' : ∀ a ∈ A', f a ≤ 1} (hA'' : ∀ a, f a < 1 → a ∈ A')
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
local notation "θ" => toIntervalRing hpow hπ hc hr hs hA'

/-! ### Small elements of the dense subring -/

/-- Let `w` lie in `(π, [ξ₀]) ^ m` for a distinguished `ξ`. Modulo `ξ`, some multiple `[ξ₀] ^ n e`
is `π ^ n`, and `w e` is divisible by `π ^ m`. -/
private theorem IsDistinguished.exists_sub_eq_mul_of_mem
    [PerfectRing A' (Nat.card (ResidueField O))]
    (hξ : ξ.IsDistinguished) (hπ' : algebraMap O A' π = 0) {w : W A'} {m n : ℕ}
    (hw : w ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ m) :
    ∃ e v t t' : W A', algebraMap O (W A') π ^ n - teichmuller (ξ.coeff 0) ^ n * e = ξ * t ∧
      w * e - algebraMap O (W A') π ^ m * v = ξ * t' := by
  replace hw := Ideal.mem_map_of_mem (Ideal.Quotient.mk (span {ξ})) hw
  rw [Ideal.map_pow, map_span_algebraMap_self_teichmuller_coeff_zero hπ' ξ,
    Ideal.span_singleton_pow] at hw
  obtain ⟨e, he⟩ := ((hξ.associated_mk_teichmuller hπ').symm.pow_pow (n := n)).dvd
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 (Ideal.mul_mem_right (Ideal.Quotient.mk _ e) _ hw)
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  simp only [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    at he hv
  obtain ⟨t, ht⟩ := he
  obtain ⟨t', ht'⟩ := hv
  exact ⟨e, v, t, t', by simpa only [map_pow] using ht, by simpa only [map_pow] using ht'⟩

variable (hpow hπ hc hr hs hA') in
/-- The map from integral Witt vectors to the dense subring of the interval ring. -/
private noncomputable def toIntervalLocalization : W A' →ₐ[O] L :=
  (IsScalarTower.toAlgHom O Wᵇ L).comp (mapBounded _ _ hπ hA')

local notation "ι" => toIntervalLocalization hpow hπ hc hr hs hA'

private theorem toIntervalLocalization_apply (x : W A') :
    ι x = algebraMap Wᵇ L (mapBounded _ _ hπ hA' x) :=
  rfl

private theorem coe_toIntervalLocalization (x : W A') : (ι x : B) = θ x := by
  rw [toIntervalLocalization_apply, toIntervalRing_apply, Completion.algebraMap_def]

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
    exact (le_of_mul_le_mul_left ha (pow_pos (h.map_coeff_zero_pos (apply_nonneg f) hc.1 hρ.ne') n)
      ).trans_lt (h.map_coeff_zero_lt_one hc.2 hρ.le)
  exact ⟨⟨b, hA'' b hfb⟩, Subtype.ext (by simpa using hb)⟩

include hπ hA'' in
/-- An integral Witt vector with `|w|_ρ ≤ c ^ (n + 1)` lies in `(π, [ξ₀]) ^ n`, if `ξ` has
exponent `ρ`. -/
private theorem IsDistinguishedAt.mem_span_pow_of_gaussNorm_le
    [PerfectRing A' (Nat.card (ResidueField O))]
    (h : IsDistinguishedAt f c ρ ξ) (hc : c ∈ Set.Ioo 0 1) (hρ : 0 < ρ) {w : W A'} {n : ℕ}
    (hw : HasGaussNorm f c ρ (map A'.val w))
    (hn : gaussNorm f c ρ (map A'.val w) ≤ c ^ (n + 1)) :
    w ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ n := by
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  have h0 := h.map_coeff_zero_pos (apply_nonneg f) hc.1 hρ.ne'
  refine mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd (Subtype.ext (by simpa using hπ))
    (powMulEquiv A' q).surjective fun i hi ↦ h.coeff_zero_pow_dvd hA'' hc hρ ?_
  have hq : (0 : ℝ) < (q : ℝ) ^ i := pow_pos (Nat.cast_pos.2 Nat.card_pos) i
  -- the `i`-th term of the Gauss norm gives `f(wᵢ) ^ (ρ / qⁱ) ≤ c ^ (n + 1 - i)`
  have hle : f (w.coeff i : A) ^ (ρ / (q : ℝ) ^ i) ≤ c ^ (n + 1 - i) := by
    have h2 := (hw.gaussTerm_le i).trans hn
    rw [gaussTerm_def, coeff_map, ← Nat.sub_add_cancel (by omega : i ≤ n + 1), pow_add] at h2
    exact le_of_mul_le_mul_right h2 (pow_pos hc.1 i)
  have hcpow : c ^ (n + 1 - i) =
      (f (ξ.coeff 0 : A) ^ ((n + 1 - i) * q ^ i)) ^ (ρ / (q : ℝ) ^ i) := by
    rw [← h.map_coeff_zero_rpow, ← Real.rpow_natCast_mul h0.le, ← Real.rpow_mul_natCast h0.le]
    congr 1
    push_cast; field_simp
  rw [hcpow, Real.rpow_le_rpow_iff (apply_nonneg f _) (pow_pos h0 _).le (by positivity)] at hle
  refine hle.trans (pow_le_pow_of_le_one h0.le h1.le ?_)
  rw [Nat.sub_add_comm hi.le, add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.pow_pos Nat.card_pos) _

include hA'' in
/-- Every element of the dense subring becomes a bounded vector after multiplication by a power of
`π`, and an integral one after further multiplication by the same power of `[ϖ]`, where `ϖ ∈ A'` is
a unit of `A` with `f(ϖ) < 1`. -/
private theorem exists_pow_mul_eq {ϖ : A'} (hϖ : IsUnit (ϖ : A)) (h1 : f (ϖ : A) < 1) (l : L) :
    ∃ (n : ℕ) (y : Wᵇ) (w : W A'), algebraMap O L π ^ n * l = algebraMap Wᵇ L y ∧
      boundedTeichmuller _ _ hπ (ϖ : A) ^ n * y = mapBounded _ _ hπ hA' w := by
  let := (mapBounded (π := π) (f := f)
    (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
    (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ hA'
    ).toRingHom.toAlgebra
  have := isLocalizationAway_boundedSubalgebra (π := π) (f := f)
    (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
    (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ hA' hA'' hϖ h1
  obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj (algebraMap O Wᵇ π) l
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (teichmuller ϖ : W A') y
  simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mapBounded_teichmuller] at hw
  rw [← IsScalarTower.algebraMap_apply O Wᵇ L] at hy
  refine ⟨m + n, algebraMap O Wᵇ π ^ n * y, algebraMap O _ π ^ n * teichmuller ϖ ^ m * w, ?_, ?_⟩
  · rw [map_mul, ← hy, map_pow, ← IsScalarTower.algebraMap_apply O Wᵇ L]
    ring
  · rw [map_mul, ← hw, map_mul, map_pow, map_pow, mapBounded_teichmuller, AlgHom.commutes]
    ring

namespace IsDistinguishedAt

variable [PerfectRing A' (Nat.card (ResidueField O))]

include hA'' in
/-- **The key step.** If `ξ` has exponent `ρ ∈ [r, s]`, then every `z` in the dense subring with
`‖z‖ ≤ c ^ (k + 1)` is the sum of `πᵏ w` for an integral Witt vector `w` and of a multiple of `ξ`.

After multiplication by powers of `π` and `[ξ₀]`, `z` becomes an integral Witt vector whose size
puts it into a power of `(π, [ξ₀])`. Modulo `ξ`, this is a power of `(π)`, and the powers of `[ξ₀]`
by which one has multiplied are powers of `π`, up to units. -/
private theorem exists_eq_of_norm_le (h : IsDistinguishedAt f c ρ ξ) (hρ : ρ ∈ Set.uIcc r s) {z : L}
    {k : ℕ} (hz : ‖z‖ ≤ c ^ (k + 1)) :
    ∃ (w : W A') (l : L), z = algebraMap O L π ^ k * ι w + ι ξ * l := by
  have hρ0 : 0 < ρ := (lt_min hr hs).trans_le hρ.1
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  obtain ⟨n, y, w, hy, hw⟩ := exists_pow_mul_eq (hA' := hA') hA'' h.isUnit_coeff_zero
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
    (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ hA' w
  have hwρ : gaussNorm f c ρ (map A'.val w) ≤ c ^ (n + (n + k) + 1) := by
    have hmul := pow_mul_apply_eq_pow_mul (gaussNorm f c ρ : W A → ℝ)
      (x := teichmuller (ξ.coeff 0 : A)) (fun x ↦ by
        rw [gaussNorm_teichmuller_mul h.map_coeff_zero_mul, gaussNorm_teichmuller hρ0]) n (y : W A)
    rw [← hcoe, ← hw, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_boundedTeichmuller, hmul,
      gaussNorm_teichmuller hρ0, h.map_coeff_zero_rpow, add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left hyρ (pow_pos hc.1 n).le
  have hmem := h.mem_span_pow_of_gaussNorm_le (hπ := hπ) hA'' hc hρ0 (hcoe ▸ hbdd _ hρ0) hwρ
  -- modulo `ξ`, this gives `[ξ₀]ⁿ e ≡ πⁿ` and `w e ≡ π ^ (2 n + k) v`
  obtain ⟨e, v, t, t', ht, ht'⟩ := h.isDistinguished.exists_sub_eq_mul_of_mem hπ' hmem
  obtain ⟨p, hp⟩ := (IntervalLocalization.isUnit_algebraMap_self hpow hπ hc hr hs).exists_right_inv
  replace hp : algebraMap O L π ^ (n + n) * p ^ (n + n) = 1 := by rw [← mul_pow, hp, one_pow]
  replace hw : ι (teichmuller (ξ.coeff 0)) ^ n * (algebraMap O L π ^ n * z) = ι w := by
    rw [hy, toIntervalLocalization_apply, toIntervalLocalization_apply, ← hw,
      mapBounded_teichmuller, map_mul, map_pow]
  replace ht := congrArg ι ht
  replace ht' := congrArg ι ht'
  simp only [map_mul, map_sub, map_pow, AlgHom.commutes] at ht ht'
  refine ⟨v, p ^ (n + n) * (ι t' + ι t * algebraMap O L π ^ n * z), ?_⟩
  linear_combination p ^ (n + n) * ht' + p ^ (n + n) * algebraMap O L π ^ n * z * ht +
    p ^ (n + n) * ι e * hw + (algebraMap O L π ^ k * ι v - z) * hp

include hA'' in
/-- If an integral Witt vector is a multiple of `ξ` in the dense subring, then it is one in
`W(A')`. -/
private theorem mem_span_of_toIntervalLocalization_eq_mul (h : IsDistinguishedAt f c ρ ξ)
    (hρ : 0 < ρ) {x : W A'} {l : L} (hx : ι x = ι ξ * l) : x ∈ span {ξ} := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  obtain ⟨n, y, w, hy, hw⟩ := exists_pow_mul_eq (hA' := hA') hA'' h.isUnit_coeff_zero
    (h.map_coeff_zero_lt_one hc.2 hρ.le) l
  have hxw : ι (algebraMap O _ π ^ n * teichmuller (ξ.coeff 0) ^ n * x) = ι (ξ * w) := by
    have hw' : ι w = ι (teichmuller (ξ.coeff 0)) ^ n * (algebraMap O L π ^ n * l) := by
      rw [hy, toIntervalLocalization_apply, toIntervalLocalization_apply, ← hw,
        mapBounded_teichmuller, map_mul, map_pow]
    simp only [map_mul, map_pow, AlgHom.commutes, hx, hw']
    ring
  rw [toIntervalLocalization_apply, toIntervalLocalization_apply] at hxw
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (algebraMap O Wᵇ π) hxw
  rw [← AlgHom.commutes (mapBounded _ _ hπ hA'), ← map_pow, ← map_mul, ← map_mul] at hm
  replace hm := congrArg (Ideal.Quotient.mk (span {ξ})) (mapBounded_injective _ _ hπ hA' hm)
  -- `π` and `[ξ₀]` are associated nonzerodivisors modulo `ξ`
  have hreg := mk_algebraMap_self_mem_nonZeroDivisors hπ' h.coeff_zero_mem_nonZeroDivisors
  obtain ⟨u, hu⟩ := h.isDistinguished.associated_mk_teichmuller hπ'
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine mem_nonZeroDivisors_iff_left.1 (mul_mem (pow_mem hreg (m + n))
    (pow_mem (hu ▸ mul_mem hreg u.isUnit.mem_nonZeroDivisors) n)) _ ?_
  simp only [map_mul, map_pow, Ideal.Quotient.mk_singleton_self, zero_mul, mul_zero] at hm
  linear_combination hm

include hA'' in
/-- A sequence in the dense subring that starts at `0` and has the increments
`‖l (n + 1) - l n‖ ≤ c ^ (n + 1)` converges modulo `ξ` to an integral Witt vector. -/
private theorem exists_limit (h : IsDistinguishedAt f c ρ ξ) (hρ : ρ ∈ Set.uIcc r s) {l : ℕ → L}
    (hl0 : l 0 = 0) (hl : ∀ n, ‖l (n + 1) - l n‖ ≤ c ^ (n + 1)) :
    ∃ (v : W A') (m : ℕ → L), ∀ N, ∃ t : W A',
      l N = ι v + ι ξ * m N + algebraMap O L π ^ N * ι t := by
  have := (isStrictLift_ghostComponent_zero (π := π) (A := A')
    (Subtype.ext (by simpa using hπ))).isAdicComplete
  choose w m hwm using fun n ↦ h.exists_eq_of_norm_le (hA' := hA') hA'' hρ (hl n)
  -- the sum of the `πⁿ wₙ` converges `π`-adically
  obtain ⟨v, hv⟩ := IsPrecomplete.prec (I := span {algebraMap O (W A') π}) inferInstance
    (f := fun N ↦ ∑ n ∈ Finset.range N, algebraMap O (W A') π ^ n * w n) fun {M N} hMN ↦ by
      rw [SModEq.comm, SModEq.sub_mem, ← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left,
        smul_eq_mul, Ideal.mul_top]
      exact Ideal.sum_mem _ fun n hn ↦ Ideal.mul_mem_right _ _ <| Ideal.pow_le_pow_right
        (Finset.mem_Ico.1 hn).1 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
  refine ⟨v, fun N ↦ ∑ n ∈ Finset.range N, m n, fun N ↦ ?_⟩
  have hvN := hv N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at hvN
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hvN
  have hlN : l N = ι (∑ n ∈ Finset.range N, algebraMap O (W A') π ^ n * w n) +
      ι ξ * ∑ n ∈ Finset.range N, m n := by
    rw [← sub_zero (l N), ← hl0, ← Finset.sum_range_sub, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hwm, map_mul, map_pow, AlgHom.commutes]
  replace ht := congrArg ι ht
  rw [map_mul, map_pow, AlgHom.commutes, map_sub] at ht
  exact ⟨t, by linear_combination hlN - ht⟩

/-! ### The interval ring modulo a distinguished element -/

include hA'' in
/-- **Small functions are integral modulo `ξ`.** If `ξ` has some exponent, then every `b ∈ B_[r,s]`
with `‖b‖ ≤ c` is congruent to an element of `W(A⁺)` modulo `ξ`. -/
theorem exists_sub_toIntervalRing_mem_span (h : IsDistinguishedAt f c ρ ξ)
    {b : B} (hb : ‖b‖ ≤ c) : ∃ w : W A', b - θ w ∈ span {θ ξ} := by
  by_cases hρ : ρ ∈ Set.uIcc r s
  swap
  · exact ⟨0, Ideal.mem_span_singleton.2 (h.isUnit_toIntervalRing hρ).dvd⟩
  -- approximate `b` by elements `l n` of the dense subring, starting with `l 0 = 0`
  have happrox (n : ℕ) : ∃ l : L, ‖b - l‖ ≤ c ^ (n + 1) ∧ (n = 0 → l = 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, by simpa using hb, fun _ ↦ rfl⟩
    · obtain ⟨l, hl⟩ := Completion.denseRange_coe.exists_dist_lt b (pow_pos hc.1 (n + 1))
      exact ⟨l, dist_eq_norm b (l : B) ▸ hl.le, fun h ↦ absurd h hn.ne'⟩
  choose l hl hl0 using happrox
  have hdiff (n : ℕ) : ‖l (n + 1) - l n‖ ≤ c ^ (n + 1) := by
    rw [← Completion.norm_coe, Completion.coe_sub, ← sub_sub_sub_cancel_left _ _ b]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (hl n) ((hl (n + 1)).trans (pow_le_pow_of_le_one hc.1.le hc.2.le (by omega))))
  obtain ⟨v, m, hvm⟩ := h.exists_limit (hA' := hA') hA'' hρ (hl0 0 rfl) hdiff
  refine ⟨v, h.isDistinguished.isClosed_span_toIntervalRing.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc.2
  obtain ⟨t, ht⟩ := hvm N
  refine ⟨θ ξ * m N, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  have hlN : (l N : B) = θ v + θ ξ * m N + algebraMap O B π ^ N * θ t := by
    rw [ht, ← coe_toIntervalLocalization, ← coe_toIntervalLocalization,
      ← coe_toIntervalLocalization, ← map_pow, ← map_pow, Completion.algebraMap_def,
      Completion.coe_add, Completion.coe_add, Completion.coe_mul, Completion.coe_mul]
  rw [dist_eq_norm, show b - θ v - θ ξ * m N = (b - l N) + algebraMap O B π ^ N * θ t by
    rw [hlN]; ring]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hl N).trans
    (pow_le_pow_of_le_one hc.1.le hc.2.le N.le_succ)) ?_)).trans_lt hN
  rw [norm_algebraMap_self_pow_mul_intervalRing]
  exact mul_le_of_le_one_right (pow_pos hc.1 N).le (norm_toIntervalRing_le_one t)

include hA'' in
/-- **`ξ B_[r,s] ∩ W(A⁺) = ξ W(A⁺)`** for a distinguished element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem toIntervalRing_mem_span_iff (h : IsDistinguishedAt f c ρ ξ) (hρ : ρ ∈ Set.uIcc r s)
    {x : W A'} : θ x ∈ span {θ ξ} ↔ x ∈ span {ξ} := by
  have := isAdicComplete_quotient_span_singleton (π := π) (A := A')
    (Subtype.ext (by simpa using hπ)) h.coeff_zero_mem_nonZeroDivisors
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- the class of `x` is divisible by all powers of `π` in `W(A') ⧸ (ξ)`
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine IsHausdorff.haus (I := span {Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π)})
      inferInstance _ fun k ↦ ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨l, hl⟩ := Completion.denseRange_coe.exists_dist_lt b (pow_pos hc.1 (k + 1))
    rw [dist_eq_norm] at hl
    have hz : ‖ι x - ι ξ * l‖ ≤ c ^ (k + 1) := by
      rw [← Completion.norm_coe, Completion.coe_sub, Completion.coe_mul, coe_toIntervalLocalization,
        coe_toIntervalLocalization, ← hb, mul_comm b, ← mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_toIntervalRing_le_one ξ)).trans hl.le)
    obtain ⟨w, l', hw⟩ := h.exists_eq_of_norm_le (hA' := hA') hA'' hρ hz
    have hmem : x - algebraMap O _ π ^ k * w ∈ span {ξ} :=
      h.mem_span_of_toIntervalLocalization_eq_mul (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
        (hs := hs) (hA' := hA') hA'' ((lt_min hr hs).trans_le hρ.1) (l := l + l') <| by
          rw [map_sub, map_mul, map_pow, AlgHom.commutes]
          linear_combination hw
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hmem, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end IsDistinguishedAt

variable (hpow hπ hc hr hs hA' ξ) in
/-- **The map `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.** If `ξ` is distinguished of exponent `ρ ∈ [r, s]`, it
inverts `π` (`IsDistinguishedAt.isLocalizationAway_quotientToIntervalRing`). -/
noncomputable def quotientToIntervalRing : W A' ⧸ span {ξ} →ₐ[O] B ⧸ span {θ ξ} :=
  Ideal.quotientMapₐ _ θ <| (Ideal.span_singleton_le_iff_mem _).2 <|
    Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _)

@[simp]
theorem quotientToIntervalRing_mk (x : W A') :
    quotientToIntervalRing hpow hπ hc hr hs hA' ξ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (θ x) :=
  (rfl)

/-- `π` is a unit of `B_[r,s] ⧸ (ξ)`. -/
private theorem isUnit_algebraMap_self_quotient :
    IsUnit (algebraMap O (B ⧸ span {θ ξ}) π) := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.map _

namespace IsDistinguishedAt

variable [PerfectRing A' (Nat.card (ResidueField O))]

include hA'' in
/-- `W(A⁺) ⧸ (ξ)` embeds into `B_[r,s] ⧸ (ξ)`. -/
theorem quotientToIntervalRing_injective (h : IsDistinguishedAt f c ρ ξ) (hρ : ρ ∈ Set.uIcc r s) :
    Function.Injective (quotientToIntervalRing hpow hπ hc hr hs hA' ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientToIntervalRing_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((h.toIntervalRing_mem_span_iff hA'' hρ).1 hx)

include hA'' in
/-- An element of `B_[r,s]` of norm at most `c ^ (n + 1)` is `πⁿ` times an element of `W(A⁺)`
modulo `ξ`. -/
theorem exists_quotientToIntervalRing_eq (h : IsDistinguishedAt f c ρ ξ)
    {b : B} {n : ℕ} (hb : ‖b‖ ≤ c ^ (n + 1)) :
    ∃ w, quotientToIntervalRing hpow hπ hc hr hs hA' ξ
      (Ideal.Quotient.mk _ (algebraMap O (W A') π) ^ n * w) = Ideal.Quotient.mk _ b := by
  obtain ⟨b, rfl⟩ := ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs
    ).isUnit.pow n).dvd (a := b)
  rw [norm_algebraMap_self_pow_mul_intervalRing, pow_succ] at hb
  obtain ⟨w, hw⟩ := h.exists_sub_toIntervalRing_mem_span (hA' := hA') hA''
    (le_of_mul_le_mul_left hb (pow_pos hc.1 n))
  refine ⟨Ideal.Quotient.mk _ w, ?_⟩
  rw [← map_pow, ← map_mul, quotientToIntervalRing_mk, map_mul θ, map_pow θ, AlgHom.commutes,
    map_mul, map_mul, (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hw]

include hA'' in
/-- Every element of `B_[r,s] ⧸ (ξ)` comes from `W(A⁺) ⧸ (ξ)` after multiplication by a power
of `π`. -/
private theorem exists_pow_mul_eq_quotientToIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (b : B ⧸ span {θ ξ}) :
    ∃ (n : ℕ) (w : W A' ⧸ span {ξ}),
      algebraMap O _ π ^ n * b = quotientToIntervalRing hpow hπ hc hr hs hA' ξ w := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const ‖b‖
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hc.1).exists
  obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRing_eq (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) (hA' := hA') hA'' (b := algebraMap O B π ^ n * b) (n := 0)
    (by rwa [norm_algebraMap_self_pow_mul_intervalRing, zero_add, pow_one])
  exact ⟨n, _, by rw [hw, map_mul, map_pow, Ideal.Quotient.mk_algebraMap]⟩

include hA'' in
/-- **`B_[r,s] ⧸ (ξ)` is the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`** defined by `ξ`, for a distinguished
element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem isLocalizationAway_quotientToIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    letI := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
      (B ⧸ span {θ ξ}) := by
  let := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  have hmap (x : W A' ⧸ span {ξ}) : algebraMap _ (B ⧸ span {θ ξ}) x =
      quotientToIntervalRing hpow hπ hc hr hs hA' ξ x := rfl
  have hself : algebraMap _ (B ⧸ span {θ ξ}) (Ideal.Quotient.mk (span {ξ})
      (algebraMap O (W A') π)) = algebraMap O _ π := by
    rw [hmap, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  refine IsLocalization.Away.mk _ ?_ (fun b ↦ ?_) fun x y hxy ↦
    ⟨0, by rw [h.quotientToIntervalRing_injective hA'' hρ hxy]⟩
  · rw [hself]
    exact isUnit_algebraMap_self_quotient
  · obtain ⟨n, w, hw⟩ := h.exists_pow_mul_eq_quotientToIntervalRing hA'' b
    exact ⟨n, w, by rw [hself, mul_comm, hw, hmap]⟩

include hA'' in
/-- **The topology of `B_[r,s] ⧸ (ξ)` is that of the untilt**: the images of the ideals `(πⁿ)` of
`W(A⁺) ⧸ (ξ)` are a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_quotientToIntervalRing (h : IsDistinguishedAt f c ρ ξ) :
    letI := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    (𝓝 (0 : B ⧸ span {θ ξ})).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
        (B ⧸ span {θ ξ}) n : Set (B ⧸ span {θ ξ})) := by
  let := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  have hmk : IsOpenQuotientMap (Ideal.Quotient.mk (span {θ ξ})) :=
    QuotientRing.isOpenQuotientMap_mk _
  rw [← map_zero (Ideal.Quotient.mk (span {θ ξ})), ← hmk.map_nhds_eq]
  refine ((Metric.nhds_basis_closedBall_pow hc.1 hc.2).map _).to_hasBasis (fun n _ ↦
    ⟨n, trivial, fun x hx ↦ ?_⟩) fun n _ ↦ ⟨n + 1, trivial, ?_⟩
  · obtain ⟨w, rfl⟩ := mem_awayNhd.1 hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨θ (algebraMap O _ π ^ n * w), ?_, rfl⟩
    rw [mem_closedBall_zero_iff, map_mul, map_pow, AlgHom.commutes,
      norm_algebraMap_self_pow_mul_intervalRing]
    exact mul_le_of_le_one_right (pow_pos hc.1 n).le (norm_toIntervalRing_le_one w)
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRing_eq (hA' := hA') hA''
      (mem_closedBall_zero_iff.1 hb)
    exact mem_awayNhd.2 ⟨w, hw⟩

end IsDistinguishedAt

/-! ### Independence of the annulus -/

section Restrict

variable {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s)

/-- The interval ring of the subinterval. -/
local notation "B'" => IntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂)

local notation "θ'" => toIntervalRing hpow hπ hc (LT.lt.trans_le hr h₁)
  (LT.lt.trans_le (LT.lt.trans_le hr h₁) h₁₂) hA'

local notation "res" => intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂

/-- Restriction to a subinterval is the identity on integral Witt vectors. -/
@[simp]
theorem intervalRingRestrict_toIntervalRing (x : W A') : res (θ x) = θ' x := by
  rw [toIntervalRing_apply, AlgHom.commutes, toIntervalRing_apply]

include hA'' in
/-- `IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective` for a perfect subalgebra `A'`
which contains `{f < 1}`. The ideals are variables, so that `A'` can be changed. -/
private theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective_aux
    [PerfectRing A' (Nat.card (ResidueField O))] (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') {I : Ideal B} {J : Ideal B'} (hI : I = span {θ ξ})
    (hJ : J = span {θ' ξ}) (hIJ : I ≤ J.comap (res : B →+* B')) :
    Function.Bijective (Ideal.quotientMap J (res : B →+* B') hIJ) := by
  subst hI hJ
  set φ := Ideal.quotientMap (span {θ' ξ}) (res : B →+* B') hIJ
  have hφ (w : W A' ⧸ span {ξ}) : φ (quotientToIntervalRing hpow hπ hc hr hs hA' ξ w) =
      quotientToIntervalRing hpow hπ hc _ _ hA' ξ w := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    simp [φ]
  have hφπ : φ (algebraMap O _ π) = algebraMap O _ π := by
    simpa using hφ (algebraMap O _ π)
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨n, w, hw⟩ := h.exists_pow_mul_eq_quotientToIntervalRing hA'' b
    have hw0 : w = 0 := h.quotientToIntervalRing_injective (hpow := hpow) (hπ := hπ) (hc := hc)
      (hr := hr.trans_le h₁) (hs := (hr.trans_le h₁).trans_le h₁₂) (hA' := hA') hA''
      (Set.Icc_subset_uIcc hρ) (by
        rw [← hφ, ← hw, map_mul, hb, mul_zero, map_zero])
    rw [hw0, map_zero] at hw
    exact (isUnit_algebraMap_self_quotient.pow n).mul_right_eq_zero.1 hw
  · obtain ⟨n, w, hw⟩ := h.exists_pow_mul_eq_quotientToIntervalRing hA'' b
    obtain ⟨x, hx⟩ := (isUnit_algebraMap_self_quotient.pow n).dvd
      (a := quotientToIntervalRing hpow hπ hc hr hs hA' ξ w)
    refine ⟨x, (isUnit_algebraMap_self_quotient.pow n).mul_left_cancel ?_⟩
    rw [hw, ← hφ, hx, map_mul, map_pow, hφπ]

omit [Fact (π ∈ nonZeroDivisors O)] in
/-- The perfect subalgebra `{f ≤ 1}` of a perfect algebra `A`. -/
private theorem exists_perfectRing_subalgebra (hpow : IsPowMul f) (hπ : algebraMap O A π = 0)
    [PerfectRing A (Nat.card (ResidueField O))] :
    ∃ A₀ : Subalgebra O A, (∀ a, a ∈ A₀ ↔ f a ≤ 1) ∧
      PerfectRing A₀ (Nat.card (ResidueField O)) := by
  have hna := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  let A₀ : Subalgebra O A :=
    { carrier := {a | f a ≤ 1}
      mul_mem' := fun ha hb ↦ (map_mul_le_mul f _ _).trans <|
        (mul_le_mul ha hb (apply_nonneg f _) zero_le_one).trans_eq (one_mul 1)
      add_mem' := fun ha hb ↦ (hna _ _).trans (max_le ha hb)
      algebraMap_mem' := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ }
  have hq : 1 ≤ Nat.card (ResidueField O) := Nat.card_pos
  refine ⟨A₀, fun _ ↦ Iff.rfl, ⟨fun a b hab ↦ Subtype.ext ?_, fun a ↦ ?_⟩⟩
  · exact (powMulEquiv A q).injective (congrArg Subtype.val hab)
  · obtain ⟨b, hb⟩ := (powMulEquiv A q).surjective a
    have hfb : f b ^ q ≤ 1 := by
      rw [← hpow b hq]
      exact (congrArg f hb).trans_le a.property
    exact ⟨⟨b, (pow_le_one_iff_of_nonneg (apply_nonneg f b) (by omega)).1 hfb⟩, Subtype.ext hb⟩

/-- **The quotient by `ξ` does not depend on the annulus**: if `ξ` has exponent `ρ ∈ [r', s']`, then
restriction induces an isomorphism `B_[r,s] ⧸ (ξ) ≃ B_[r',s'] ⧸ (ξ)`. Here `A` is perfect, and
`A⁺` is any subalgebra on which `f ≤ 1`. -/
theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective
    [PerfectRing A (Nat.card (ResidueField O))] (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') :
    Function.Bijective (Ideal.quotientMap (span {θ' ξ}) (res : B →+* B') (I := span {θ ξ})
      ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2
        (Ideal.mem_span_singleton.2 (by simp))))) := by
  obtain ⟨A₀, hA₀, _⟩ := exists_perfectRing_subalgebra hpow hπ
  -- replace `A'` by the larger algebra `A₀ = {f ≤ 1}`
  have hle : A' ≤ A₀ := fun a ha ↦ (hA₀ a).2 (hA' a ha)
  exact (h.map_inclusion hle).quotientMap_intervalRingRestrict_bijective_aux
    (hA' := fun a ha ↦ (hA₀ a).1 ha) (fun a ha ↦ (hA₀ a).2 ha.le) h₁ h₁₂ h₂ hρ
    (by rw [toIntervalRing_map_inclusion]) (by rw [toIntervalRing_map_inclusion]) _

end Restrict

end TauCeti.RamifiedWittVector
