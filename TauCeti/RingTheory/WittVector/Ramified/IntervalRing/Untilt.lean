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

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.UnitBall
import TauCeti.RingTheory.WittVector.Ramified.Complete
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

## Main definitions

* `TauCeti.RamifiedWittVector.quotientToIntervalRing`: the map `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.

## Main results

* `TauCeti.RamifiedWittVector.IsDistinguishedAt.toIntervalRing_mem_span_iff`: the preimage of
  `ξ B_[r,s]` in `W(A⁺)` is `ξ W(A⁺)`.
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

local notation "ι" => toIntervalLocalization hpow hπ hc hr hs hA'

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
    (hw : HasGaussNorm f c ρ (map A'.val w))
    (hn : gaussNorm f c ρ (map A'.val w) ≤ c ^ (n + 1)) :
    w ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ n := by
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  have h0 := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
  refine mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd (Subtype.ext (by simpa using hπ))
    hq fun i hi ↦ h.coeff_zero_pow_dvd hA'' hc hρ ?_
  have hqi : (0 : ℝ) < (q : ℝ) ^ i := pow_pos (Nat.cast_pos.2 Nat.card_pos) i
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

include hpow hπ hA'' in
/-- `W(A') ⧸ (ξ)` has no `π`-torsion if `ξ` has a positive exponent. If `π z = ξ y`, then
`y = π y'`, and `t = z - ξ y'` is killed by `π`. So `f` vanishes at the coordinates of `t`, and `t`
lies in all the ideals `(π, [ξ₀]) ^ n`, hence in `(ξ)`. -/
private theorem IsDistinguishedAt.mk_algebraMap_self_mem_nonZeroDivisors
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hc : c ∈ Set.Ioo 0 1) (hρ : 0 < ρ) :
    Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π) ∈ nonZeroDivisors (W A' ⧸ span {ξ}) := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  have := isAdicComplete_quotient_span_singleton hπ' h.coeff_zero_mem_nonZeroDivisors
  refine mem_nonZeroDivisors_iff_left.2 fun z hz ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', rfl⟩ := (algebraMap_dvd_iff_coeff_zero_eq_zero hπ' hq).2 <|
    mem_nonZeroDivisors_iff_left.1 h.coeff_zero_mem_nonZeroDivisors _ <| by
      rw [← mul_coeff_zero, ← hy, mul_coeff_zero, algebraMap_coeff_zero, hπ', zero_mul]
  have ht : algebraMap O (W A') π * (z - ξ * y') = 0 := by linear_combination hy
  have hcoeff (i : ℕ) : f ((z - ξ * y').coeff i : A) = 0 := by
    refine hpow.eq_zero_of_isNilpotent (map_zero f) ⟨q, ?_⟩
    rw [← Subalgebra.coe_pow, ← coeff_succ_algebraMap_mul hπ', ht, zero_coeff,
      ZeroMemClass.coe_zero]
  have hmem (n : ℕ) :
      z - ξ * y' ∈ span {algebraMap O (W A') π, teichmuller (ξ.coeff 0)} ^ n :=
    mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd hπ' hq fun i _ ↦
      h.coeff_zero_pow_dvd hA'' hc hρ ((hcoeff i).trans_le (pow_nonneg (apply_nonneg f _) _))
  have hmk : Ideal.Quotient.mk (span {ξ}) z = Ideal.Quotient.mk (span {ξ}) (z - ξ * y') := by
    simp
  rw [hmk]
  refine IsHausdorff.haus (I := span {Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π)})
    inferInstance _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top,
    ← map_span_algebraMap_self_teichmuller_coeff_zero hπ' hq ξ, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (hmem n)

namespace IsDistinguishedAt

include hA'' in
/-- **The key step.** If `ξ` has exponent `ρ ∈ [r, s]`, then every bounded vector `z` with `π`
inverted such that `‖z‖ ≤ c ^ (k + 1)` is the sum of `πᵏ w` for an integral Witt vector `w` and of a
multiple of `ξ`.

After multiplication by powers of `π` and `[ξ₀]`, `z` becomes an integral Witt vector whose size
puts it into a power of `(π, [ξ₀])`. Modulo `ξ`, this is a power of `(π)`, and the powers of `[ξ₀]`
by which one has multiplied are powers of `π`, up to units. -/
private theorem exists_eq_of_norm_le
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {z : L} {k : ℕ} (hz : ‖z‖ ≤ c ^ (k + 1)) :
    ∃ (w : W A') (l : L), z = algebraMap O L π ^ k * ι w + ι ξ * l := by
  have hρ0 : 0 < ρ := (lt_min hr hs).trans_le hρ.1
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  obtain ⟨n, y, w, hy, hw⟩ := exists_algebraMap_self_pow_mul_eq_and_boundedTeichmuller_pow_mul_eq
    (hA' := hA') hA'' h.isUnit_coeff_zero (h.map_coeff_zero_lt_one hc.2 hρ0.le) z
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
    rw [gaussNorm_teichmuller hρ0, h.map_coeff_zero_rpow] at hmul
    simp only [← hcoe, ← hw, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_boundedTeichmuller, hmul]
    rw [add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left hyρ (pow_pos hc.1 n).le
  have hmem := h.mem_span_pow_of_gaussNorm_le (hπ := hπ) hA'' hq hc hρ0 (hcoe ▸ hbdd _ hρ0) hwρ
  -- modulo `ξ`, this gives `[ξ₀]ⁿ e ≡ πⁿ` and `w e ≡ π ^ (2 n + k) v`
  obtain ⟨e, v, t, t', ht, ht'⟩ := h.isDistinguished.exists_sub_eq_mul_of_mem hq hπ' hmem
  obtain ⟨p, hp⟩ := (IntervalLocalization.isUnit_algebraMap_self hpow hπ hc hr hs).exists_right_inv
  replace hp : algebraMap O L π ^ (n + n) * p ^ (n + n) = 1 := by rw [← mul_pow, hp, one_pow]
  replace hw : ι (teichmuller (ξ.coeff 0)) ^ n * (algebraMap O L π ^ n * z) = ι w := by
    simp only [hy, toIntervalLocalization_apply, ← hw, mapBounded_teichmuller, map_mul, map_pow]
  replace ht := congrArg ι ht
  replace ht' := congrArg ι ht'
  simp only [map_mul, map_sub, map_pow, AlgHom.commutes] at ht ht'
  refine ⟨v, p ^ (n + n) * (ι t' + ι t * algebraMap O L π ^ n * z), ?_⟩
  linear_combination p ^ (n + n) * ht' + p ^ (n + n) * algebraMap O L π ^ n * z * ht +
    p ^ (n + n) * ι e * hw + (algebraMap O L π ^ k * ι v - z) * hp

include hA'' in
/-- If an integral Witt vector is a multiple of `ξ` in the ring of bounded vectors with `π`
inverted, then it is one in `W(A')`. -/
private theorem mem_span_of_toIntervalLocalization_eq_mul
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : 0 < ρ) {x : W A'} {l : L} (hx : ι x = ι ξ * l) : x ∈ span {ξ} := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  obtain ⟨n, y, w, hy, hw⟩ := exists_algebraMap_self_pow_mul_eq_and_boundedTeichmuller_pow_mul_eq
    (hA' := hA') hA'' h.isUnit_coeff_zero (h.map_coeff_zero_lt_one hc.2 hρ.le) l
  have hxw : ι (algebraMap O _ π ^ n * teichmuller (ξ.coeff 0) ^ n * x) = ι (ξ * w) := by
    have hw' : ι w = ι (teichmuller (ξ.coeff 0)) ^ n * (algebraMap O L π ^ n * l) := by
      simp only [hy, toIntervalLocalization_apply, ← hw, mapBounded_teichmuller, map_mul, map_pow]
    simp only [map_mul, map_pow, AlgHom.commutes, hx, hw']
    ring
  simp only [toIntervalLocalization_apply] at hxw
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (algebraMap O Wᵇ π) hxw
  simp only [← AlgHom.commutes (mapBounded _ _ hπ hA'), ← map_pow, ← map_mul] at hm
  replace hm := congrArg (Ideal.Quotient.mk (span {ξ})) (mapBounded_injective _ _ hπ hA' hm)
  -- `π` and `[ξ₀]` are associated nonzerodivisors modulo `ξ`
  have hreg := h.mk_algebraMap_self_mem_nonZeroDivisors (hpow := hpow) (hπ := hπ) hA'' hq hc hρ
  obtain ⟨u, hu⟩ := h.isDistinguished.associated_mk_teichmuller hπ' hq
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine mem_nonZeroDivisors_iff_left.1 (mul_mem (pow_mem hreg (m + n))
    (pow_mem (hu ▸ mul_mem hreg u.isUnit.mem_nonZeroDivisors) n)) _ ?_
  simp only [map_mul, map_pow, Ideal.Quotient.mk_singleton_self, zero_mul, mul_zero] at hm
  linear_combination hm

include hA'' in
/-- A sequence of bounded vectors with `π` inverted that starts at `0` and has increments
`‖l (n + 1) - l n‖ ≤ c ^ (n + 1)` converges modulo `ξ` to an integral Witt vector. -/
private theorem exists_limit
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {l : ℕ → L} (hl0 : l 0 = 0)
    (hl : ∀ n, ‖l (n + 1) - l n‖ ≤ c ^ (n + 1)) :
    ∃ (v : W A') (m : ℕ → L), ∀ N, ∃ t : W A',
      l N = ι v + ι ξ * m N + algebraMap O L π ^ N * ι t := by
  have := isAdicComplete_span_algebraMap_self (π := π) (A := A')
    (Subtype.ext (by simpa using hπ))
  choose w m hwm using fun n ↦ h.exists_eq_of_norm_le (hA' := hA') hA'' hq hρ (hl n)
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
theorem exists_sub_toIntervalRing_mem_span
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    {b : B} (hb : ‖b‖ ≤ c) : ∃ w : W A', b - θ w ∈ span {θ ξ} := by
  by_cases hρ : ρ ∈ Set.uIcc r s
  swap
  · exact ⟨0, Ideal.mem_span_singleton.2 (h.isUnit_toIntervalRing hρ).dvd⟩
  -- approximate `b` by bounded vectors `l n` with `π` inverted, starting with `l 0 = 0`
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
  obtain ⟨v, m, hvm⟩ := h.exists_limit (hA' := hA') hA'' hq hρ (hl0 0 rfl) hdiff
  refine ⟨v, h.isDistinguished.isClosed_span_toIntervalRing.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc.2
  obtain ⟨t, ht⟩ := hvm N
  refine ⟨θ ξ * m N, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  have hlN : (l N : B) = θ v + θ ξ * m N + algebraMap O B π ^ N * θ t := by
    rw [ht, ← map_pow, ← map_pow]
    simp only [Completion.algebraMap_def, Completion.coe_add, Completion.coe_mul,
      coe_toIntervalLocalization]
  have hsub : b - θ v - θ ξ * m N = (b - l N) + algebraMap O B π ^ N * θ t := by
    linear_combination hlN
  rw [dist_eq_norm, hsub]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hl N).trans
    (pow_le_pow_of_le_one hc.1.le hc.2.le N.le_succ)) ?_)).trans_lt hN
  rw [norm_algebraMap_self_pow_mul_intervalRing]
  exact mul_le_of_le_one_right (pow_pos hc.1 N).le (norm_toIntervalRing_le_one t)

include hA'' in
/-- **The preimage of `ξ B_[r,s]` under `W(A⁺) → B_[r,s]` is `ξ W(A⁺)`** for a distinguished element
`ξ` of exponent `ρ ∈ [r, s]`. -/
theorem toIntervalRing_mem_span_iff
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) {x : W A'} : θ x ∈ span {θ ξ} ↔ x ∈ span {ξ} := by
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
    have hcoe : ((ι x - ι ξ * l : L) : B) = θ ξ * (b - l) := by
      simp only [Completion.coe_sub, Completion.coe_mul, coe_toIntervalLocalization]
      linear_combination -hb
    have hz : ‖ι x - ι ξ * l‖ ≤ c ^ (k + 1) := by
      rw [← Completion.norm_coe, hcoe]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_toIntervalRing_le_one ξ)).trans hl.le)
    obtain ⟨w, l', hw⟩ := h.exists_eq_of_norm_le (hA' := hA') hA'' hq hρ hz
    have hmem : x - algebraMap O _ π ^ k * w ∈ span {ξ} :=
      h.mem_span_of_toIntervalLocalization_eq_mul (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
        (hs := hs) (hA' := hA') hA'' hq ((lt_min hr hs).trans_le hρ.1) (l := l + l') <| by
          simp only [map_sub, map_mul, map_pow, AlgHom.commutes]
          linear_combination hw
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    rw [(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hmem, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.mem_span_singleton] at hx ⊢
    exact map_dvd θ hx

end IsDistinguishedAt

variable (hpow hπ hc hr hs hA' ξ) in
/-- **The map `W(A⁺) ⧸ (ξ) → B_[r,s] ⧸ (ξ)`.** If `ξ` is distinguished of exponent `ρ ∈ [r, s]`, it
inverts `π` (`IsDistinguishedAt.isLocalizationAway_quotientToIntervalRing`). -/
noncomputable def quotientToIntervalRing : W A' ⧸ span {ξ} →ₐ[O] B ⧸ span {θ ξ} :=
  Ideal.quotientMapₐ _ θ <| Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl

@[simp]
theorem quotientToIntervalRing_mk (x : W A') :
    quotientToIntervalRing hpow hπ hc hr hs hA' ξ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (θ x) := by
  rw [quotientToIntervalRing, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

/-- The structure map of `B_[r,s] ⧸ (ξ)` as an algebra over `W(A⁺) ⧸ (ξ)` is
`quotientToIntervalRing`. -/
private theorem algebraMap_quotient_eq (x : W A' ⧸ span {ξ}) :
    letI := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    algebraMap _ (B ⧸ span {θ ξ}) x = quotientToIntervalRing hpow hπ hc hr hs hA' ξ x := by
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- `π` is a unit of `B_[r,s] ⧸ (ξ)`. -/
private theorem isUnit_algebraMap_self_quotient :
    IsUnit (algebraMap O (B ⧸ span {θ ξ}) π) := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.map _

namespace IsDistinguishedAt

include hA'' in
/-- `W(A⁺) ⧸ (ξ)` embeds into `B_[r,s] ⧸ (ξ)`. -/
theorem quotientToIntervalRing_injective
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    Function.Injective (quotientToIntervalRing hpow hπ hc hr hs hA' ξ) := by
  have hmap : ⇑(quotientToIntervalRing hpow hπ hc hr hs hA' ξ) =
      Ideal.quotientMap (span {θ ξ}) (θ : W A' →+* B)
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl) :=
    funext <| Ideal.Quotient.mk_surjective.forall.2 fun x ↦ by simp
  rw [hmap]
  exact Ideal.quotientMap_injective' fun x hx ↦ (h.toIntervalRing_mem_span_iff hA'' hq hρ).1 hx

include hA'' in
/-- An element of `B_[r,s]` of norm at most `c ^ (n + 1)` is `πⁿ` times an element of `W(A⁺)`
modulo `ξ`. -/
theorem exists_quotientToIntervalRing_eq
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    {b : B} {n : ℕ} (hb : ‖b‖ ≤ c ^ (n + 1)) :
    ∃ w, quotientToIntervalRing hpow hπ hc hr hs hA' ξ
      (Ideal.Quotient.mk _ (algebraMap O (W A') π) ^ n * w) = Ideal.Quotient.mk _ b := by
  obtain ⟨b, rfl⟩ := ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs
    ).isUnit.pow n).dvd (a := b)
  rw [norm_algebraMap_self_pow_mul_intervalRing, pow_succ] at hb
  obtain ⟨w, hw⟩ := h.exists_sub_toIntervalRing_mem_span (hA' := hA') hA'' hq
    (le_of_mul_le_mul_left hb (pow_pos hc.1 n))
  refine ⟨Ideal.Quotient.mk _ w, ?_⟩
  have hw' : Ideal.Quotient.mk (span {θ ξ}) b = Ideal.Quotient.mk _ (θ w) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 hw
  simp only [map_mul, map_pow, quotientToIntervalRing_mk, AlgHom.commutes, hw']

include hA'' in
/-- Every element of `B_[r,s] ⧸ (ξ)` comes from `W(A⁺) ⧸ (ξ)` after multiplication by a power
of `π`. -/
private theorem exists_pow_mul_eq_quotientToIntervalRing
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (b : B ⧸ span {θ ξ}) :
    ∃ (n : ℕ) (w : W A' ⧸ span {ξ}),
      algebraMap O _ π ^ n * b = quotientToIntervalRing hpow hπ hc hr hs hA' ξ w := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const ‖b‖
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hc.1).exists
  obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRing_eq (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) (hA' := hA') hA'' hq (b := algebraMap O B π ^ n * b) (n := 0)
    (by rwa [norm_algebraMap_self_pow_mul_intervalRing, zero_add, pow_one])
  exact ⟨n, _, by rw [hw, map_mul, map_pow, Ideal.Quotient.mk_algebraMap]⟩

include hA'' in
/-- **`B_[r,s] ⧸ (ξ)` is the untilt `(W(A⁺) ⧸ (ξ))[1 / π]`** defined by `ξ`, for a distinguished
element `ξ` of exponent `ρ ∈ [r, s]`. -/
theorem isLocalizationAway_quotientToIntervalRing
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.uIcc r s) :
    letI := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
      (B ⧸ span {θ ξ}) := by
  let := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  have hmap := algebraMap_quotient_eq (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr) (hs := hs)
    (hA' := hA') (ξ := ξ)
  have hself : algebraMap _ (B ⧸ span {θ ξ}) (Ideal.Quotient.mk (span {ξ})
      (algebraMap O (W A') π)) = algebraMap O _ π := by
    rw [hmap, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  refine IsLocalization.Away.mk _ ?_ (fun b ↦ ?_) fun x y hxy ↦ ?_
  · rw [hself]
    exact isUnit_algebraMap_self_quotient
  · obtain ⟨n, w, hw⟩ := h.exists_pow_mul_eq_quotientToIntervalRing hA'' hq b
    exact ⟨n, w, by rw [hself, mul_comm, hw, hmap]⟩
  · rw [hmap, hmap] at hxy
    exact ⟨0, congrArg _ (h.quotientToIntervalRing_injective hA'' hq hρ hxy)⟩

include hA'' in
/-- **The topology of `B_[r,s] ⧸ (ξ)`**: if `ξ` has some exponent `ρ`, then the images of the ideals
`(πⁿ)` of `W(A⁺) ⧸ (ξ)` are a basis of neighbourhoods of zero. If `ρ ∈ [r, s]`, then `B_[r,s] ⧸ (ξ)`
is the untilt defined by `ξ` (`isLocalizationAway_quotientToIntervalRing`), and this is its
topology. Otherwise `B_[r,s] ⧸ (ξ)` is zero. -/
theorem hasBasis_nhds_zero_quotientToIntervalRing
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ) :
    letI := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
    (𝓝 (0 : B ⧸ span {θ ξ})).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))
        (B ⧸ span {θ ξ}) n : Set (B ⧸ span {θ ξ})) := by
  let := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  have hmap := algebraMap_quotient_eq (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr) (hs := hs)
    (hA' := hA') (ξ := ξ)
  have hmk : IsOpenQuotientMap (Ideal.Quotient.mk (span {θ ξ})) :=
    QuotientRing.isOpenQuotientMap_mk _
  rw [← map_zero (Ideal.Quotient.mk (span {θ ξ})), ← hmk.map_nhds_eq]
  refine ((Metric.nhds_basis_closedBall_pow hc.1 hc.2).map _).to_hasBasis (fun n _ ↦
    ⟨n, trivial, fun x hx ↦ ?_⟩) fun n _ ↦ ⟨n + 1, trivial, ?_⟩
  · obtain ⟨w, rfl⟩ := mem_awayNhd.1 hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨θ (algebraMap O _ π ^ n * w), ?_, by
      simp only [hmap, map_mul, map_pow, quotientToIntervalRing_mk]⟩
    rw [mem_closedBall_zero_iff, map_mul, map_pow, AlgHom.commutes,
      norm_algebraMap_self_pow_mul_intervalRing]
    exact mul_le_of_le_one_right (pow_pos hc.1 n).le (norm_toIntervalRing_le_one w)
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw⟩ := h.exists_quotientToIntervalRing_eq (hA' := hA') hA'' hq
      (mem_closedBall_zero_iff.1 hb)
    exact mem_awayNhd.2 ⟨w, by rw [hmap, hw]⟩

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

include hA'' in
/-- `IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective` for a subalgebra `A'` which
contains `{f < 1}` and has surjective `q`-power map: both sides are `(W(A') ⧸ (ξ))[1 / π]`. The
ideals are variables, so that `A'` can be changed. -/
private theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective_aux
    (hq : Function.Surjective fun a : A' ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') {I : Ideal B} {J : Ideal B'} (hI : I = span {θ ξ})
    (hJ : J = span {θ' ξ}) (hIJ : I ≤ J.comap (res : B →+* B')) :
    Function.Bijective (Ideal.quotientMap J (res : B →+* B') hIJ) := by
  subst hI hJ
  let := (quotientToIntervalRing hpow hπ hc hr hs hA' ξ).toRingHom.toAlgebra
  let := (quotientToIntervalRing hpow hπ hc (hr.trans_le h₁) ((hr.trans_le h₁).trans_le h₁₂) hA' ξ
    ).toRingHom.toAlgebra
  have := h.isLocalizationAway_quotientToIntervalRing (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) (hA' := hA') hA'' hq
    (Set.Icc_subset_uIcc ⟨h₁.trans hρ.1, hρ.2.trans h₂⟩)
  have := h.isLocalizationAway_quotientToIntervalRing (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr.trans_le h₁) (hs := (hr.trans_le h₁).trans_le h₁₂) (hA' := hA') hA'' hq
    (Set.Icc_subset_uIcc hρ)
  refine IsLocalization.bijective
    (.powers (Ideal.Quotient.mk (span {ξ}) (algebraMap O (W A') π))) _ (RingHom.ext fun w ↦ ?_)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  simp [RingHom.algebraMap_toAlgebra]

/-- **The quotient by `ξ` does not depend on the annulus**: if `ξ` has exponent `ρ ∈ [r', s']`, then
restriction induces an isomorphism `B_[r,s] ⧸ (ξ) ≃ B_[r',s'] ⧸ (ξ)`. Here the `q`-power map of `A`
is surjective, and `A⁺` is any subalgebra on which `f ≤ 1`. -/
theorem IsDistinguishedAt.quotientMap_intervalRingRestrict_bijective
    (hq : Function.Surjective fun a : A ↦ a ^ q) (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r' s') :
    Function.Bijective (Ideal.quotientMap (span {θ' ξ}) (res : B →+* B') (I := span {θ ξ})
      (Ideal.span_singleton_le_comap_span_singleton_iff.2 (by simp))) := by
  -- replace `A'` by the larger algebra `A₀ = {f ≤ 1}`
  let A₀ : Subalgebra O A := RingSeminorm.unitBall
    (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
    (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  have hle : A' ≤ A₀ := fun a ha ↦ RingSeminorm.mem_unitBall.2 (hA' a ha)
  exact (h.map_inclusion hle).quotientMap_intervalRingRestrict_bijective_aux
    (hA' := fun a ha ↦ RingSeminorm.mem_unitBall.1 ha)
    (fun a ha ↦ RingSeminorm.mem_unitBall.2 ha.le) h₁ h₁₂ h₂
    (hpow.pow_surjective_unitBall Nat.card_pos.ne' hq) hρ
    (by rw [toIntervalRing_map_inclusion]) (by rw [toIntervalRing_map_inclusion]) _

end Restrict

end TauCeti.RamifiedWittVector
