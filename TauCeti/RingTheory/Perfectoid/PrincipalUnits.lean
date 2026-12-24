/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Perfectoid.Basic

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.RingTheory.Huber.Normed

/-!
# Perfectoid Tate rings from `p`-th roots of principal units

Let `A` be a complete Tate ring whose topology is defined by a power-multiplicative norm with
`‖p‖ < 1`. If every element at distance less than `1` from `1` has a `p`-th root, then `A` is a
perfectoid Tate ring at `p`. In contrast with the criterion for algebraically closed fields, no
`p`-th roots of arbitrary power-bounded elements are assumed.

The power-bounded subring `A°` is the closed unit ball. For `x ∈ A°` with `‖x‖ < 1`, a `p`-th root
`1 + z` of `1 + x` gives `x = z ^ p + p z r` with `r ∈ A°` and `‖z‖ < 1`; in particular `z` divides
`x`, so `z` is a unit of `A` if `x` is one. Starting from any pseudouniformiser and iterating, one
finds a pseudouniformiser `b` with `b ^ (2 * p) ∣ p` in `A°`. For `x ∈ A°`, a `p`-th root of
`1 + b ^ p x` is then of the form `1 + b w` with `w ^ p ≡ x` modulo `b ^ p`.

## Main results

* `TauCeti.Perfectoid.isPerfectoidTateRing_of_isPowMul`: a complete normed Tate ring with
  power-multiplicative norm and `‖p‖ < 1`, in which every element at distance less than `1` from `1`
  is a `p`-th power, is a perfectoid Tate ring at `p`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 3.1.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439, §4.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

section Root

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A] {O : Subring A}
  {p : ℕ} [Fact p.Prime]

/-- In a subring `O` which is the closed unit ball, a `p`-th root `z + 1` of `1 + x`, `‖x‖ < 1`, has
`‖z‖ < 1`, and `x = z ^ p + p z r = z (z ^ (p - 1) + p r)`. -/
private theorem exists_add_one_pow_eq (hO : ∀ x : A, x ∈ O ↔ ‖x‖ ≤ 1)
    (hA : IsPowMul (‖·‖ : A → ℝ)) (hpA : ‖(p : A)‖ < 1)
    (hroot : ∀ x : A, ‖x - 1‖ < 1 → ∃ y, y ^ p = x) {x : O} (hx : ‖(x : A)‖ < 1) :
    ∃ z r : O, ‖(z : A)‖ < 1 ∧ (z + 1) ^ p = 1 + x ∧ x = z * (z ^ (p - 1) + p * r) := by
  obtain ⟨y, hy⟩ := hroot (1 + x) (by rwa [add_sub_cancel_left])
  have hz : ‖y - 1‖ < 1 := by
    by_contra! h
    have := norm_one_add_pow_prime_sub_one hA Fact.out hpA h
    rw [add_sub_cancel, hy, add_sub_cancel_left] at this
    exact hx.not_ge (this ▸ one_le_pow₀ h)
  let z : O := ⟨y - 1, (hO _).mpr hz.le⟩
  have hzx : (z + 1) ^ p = 1 + x := Subtype.ext (by simpa [z] using hy)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) z 1
  exact ⟨z, r, hz, hzx, by
    linear_combination hr - hzx - mul_pow_sub_one (Fact.out : p.Prime).ne_zero z⟩

/-- If a unit `x` of `A` divides `p` in the closed unit ball `O` and `‖x‖ < 1`, there is a unit `z`
of `A` with `‖z‖ < 1` whose `p`-th power divides `x` in `O`. -/
private theorem exists_pow_dvd_of_dvd_natCast [CompleteSpace A] (hO : ∀ x : A, x ∈ O ↔ ‖x‖ ≤ 1)
    (hA : IsPowMul (‖·‖ : A → ℝ)) (hpA : ‖(p : A)‖ < 1)
    (hroot : ∀ x : A, ‖x - 1‖ < 1 → ∃ y, y ^ p = x) {x : O} (hx : ‖(x : A)‖ < 1)
    (hxu : IsUnit (x : A)) (hxp : x ∣ (p : O)) :
    ∃ z : O, IsUnit (z : A) ∧ ‖(z : A)‖ < 1 ∧ z ^ p ∣ x := by
  obtain ⟨q, hq⟩ := hxp
  obtain ⟨z, r, hz, -, hzr⟩ := exists_add_one_pow_eq hO hA hpA hroot hx
  -- `x (1 - q z r) = z ^ p`, where `1 - q z r` is a unit of `O`.
  have hxz : x * (1 - q * z * r) = z ^ p := by
    linear_combination hzr + z * r * hq + mul_pow_sub_one (NeZero.ne p) z
  have hzu : IsUnit (z : A) := isUnit_of_dvd_unit ⟨_, congrArg Subtype.val hzr⟩ hxu
  have hw : ‖((q * z * r : O) : A)‖ < 1 := by
    rw [mul_right_comm]
    exact (norm_mul_le _ _).trans_lt <|
      (mul_le_of_le_one_left (norm_nonneg _) ((hO _).mp (q * r).property)).trans_lt hz
  refine ⟨z, hzu, hz, ⟨_, (hO _).mpr (norm_inverse_one_sub hw).le⟩, Subtype.ext ?_⟩
  have h : (x : A) * (1 - (q * z * r : O)) = z ^ p := by simpa using congrArg Subtype.val hxz
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, ← h, mul_assoc]
  rw [← Subring.coe_mul, ← Subring.coe_mul, ← mul_assoc q,
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hw), mul_one]

/-- If some unit `x` of `A` with `‖x‖ < 1` divides a power of `p` in the closed unit ball `O`, then
some unit `z` of `A` with `‖z‖ < 1` divides `p` in `O`. -/
private theorem exists_dvd_natCast (hO : ∀ x : A, x ∈ O ↔ ‖x‖ ≤ 1)
    (hA : IsPowMul (‖·‖ : A → ℝ)) (hpA : ‖(p : A)‖ < 1)
    (hroot : ∀ x : A, ‖x - 1‖ < 1 → ∃ y, y ^ p = x) (n : ℕ) {x : O} (hx : ‖(x : A)‖ < 1)
    (hxu : IsUnit (x : A)) (hxp : x ∣ (p : O) ^ (n + 1)) :
    ∃ z : O, IsUnit (z : A) ∧ ‖(z : A)‖ < 1 ∧ z ∣ (p : O) := by
  induction n generalizing x with
  | zero => exact ⟨x, hxu, hx, by simpa using hxp⟩
  | succ n ih =>
    have hp : p.Prime := Fact.out
    obtain ⟨q, hq⟩ := hxp
    obtain ⟨z, r, hz, -, hzr⟩ := exists_add_one_pow_eq hO hA hpA hroot hx
    have hzx : (x : A) = z * ((z : A) ^ (p - 1) + p * r) := by simpa using congrArg Subtype.val hzr
    have hzu : IsUnit (z : A) := isUnit_of_dvd_unit ⟨_, hzx⟩ hxu
    -- `u = p ^ (n + 1) / z` satisfies a monic equation of degree `p` over `O`.
    obtain ⟨u, hu⟩ := hzu.dvd (a := (p : A) ^ (n + 1))
    obtain ⟨m, hm⟩ : ∃ m, (n + 1) * p = n + 2 + m := Nat.exists_eq_add_of_le (by
      nlinarith [hp.two_le])
    have hq' : (p : A) ^ (n + 1 + 1) = x * q := by simpa using congrArg Subtype.val hq
    have hup : u ^ p = (p ^ m * q + r * q * u ^ (p - 1) : A) := by
      refine (hxu.mul (hzu.pow (p - 1))).mul_left_cancel ?_
      calc (x : A) * z ^ (p - 1) * u ^ p
          = ((z : A) ^ (p - 1) + p * r) * (z * z ^ (p - 1) * u ^ p) := by rw [hzx]; ring
        _ = ((z : A) ^ (p - 1) + p * r) * (z * u) ^ (p - 1 + 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le, mul_pow]
        _ = (z : A) ^ (p - 1) * (p ^ (n + 1)) ^ p +
            r * (z * u) ^ (p - 1) * p ^ (n + 1 + 1) := by
          rw [← hu, add_mul, Nat.sub_add_cancel hp.one_le, ← pow_sub_one_mul hp.ne_zero
            ((p : A) ^ (n + 1))]
          ring
        _ = _ := by
          rw [← pow_mul, hm, show n + 2 + m = n + 1 + 1 + m by ring, pow_add _ (n + 1 + 1), hq',
            mul_pow]
          ring
    have hun : ‖u‖ ≤ 1 := by
      by_contra! h
      have h1 : ‖((p ^ m * q : O) : A)‖ ≤ 1 := (hO _).mp (p ^ m * q : O).property
      have h2 : ‖((r * q : O) : A)‖ ≤ 1 := (hO _).mp (r * q).property
      have hle : ‖u‖ ^ p ≤ max 1 (‖u‖ ^ (p - 1)) := by
        rw [← hA u hp.one_le, ← hA u (Nat.sub_pos_of_lt hp.one_lt), hup]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (by simpa using h1) ?_)
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa using h2))
      exact hle.not_gt (max_lt (one_lt_pow₀ h hp.ne_zero)
        (pow_lt_pow_right₀ h (Nat.sub_lt hp.pos one_pos)))
    exact ih hz hzu ⟨⟨u, (hO u).mpr hun⟩, Subtype.ext (by simpa using hu)⟩

/-- Let `O` be integrally closed in `A` and let `b ∈ O` be a unit of `A` such that `p` is divisible
by `b ^ (2 * p)` in `O`. If `1 + b ^ p x` has a `p`-th root `z + 1` in `O`, then `x` is a `p`-th
power modulo `b ^ p`: modulo `p z` the equation reads `z ^ p = b ^ p x`, so `b` divides `z`, and
`x ≡ (z / b) ^ p`. -/
private theorem exists_pow_dvd_sub_pow_of_add_one_pow_eq {A : Type*} [CommRing A] {O : Subring A}
    [IsIntegrallyClosedIn O A] {p : ℕ} [Fact p.Prime] {b e x z : O} (hb : IsUnit (b : A))
    (hpe : (p : O) = b ^ p * (b ^ p * e)) (hz : (z + 1) ^ p = 1 + b ^ p * x) :
    ∃ w, b ^ p ∣ x - w ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) z 1
  have hzr : z ^ p = b ^ p * (x - b ^ p * e * z * r) := by
    linear_combination hz - hr - z * r * hpe
  obtain ⟨w, rfl⟩ := (IsIntegrallyClosedIn.pow_dvd_pow_iff (NeZero.ne p) hb).mp ⟨_, hzr⟩
  have hw : w ^ p = x - b ^ p * e * (b * w) * r := Subtype.ext <| (hb.pow p).mul_left_cancel <| by
    simpa [mul_pow] using congrArg Subtype.val hzr
  exact ⟨w, e * (b * w) * r, by rw [hw]; ring⟩

end Root

/-- **Uniform Banach rings with `p`-th roots near `1` are perfectoid.** Let `A` be a complete normed
ring with power-multiplicative norm which is a Tate ring and in which `‖p‖ < 1`. If every element of
`A` at distance less than `1` from `1` is a `p`-th power, then `A` is a perfectoid Tate ring at
`p`. -/
theorem isPerfectoidTateRing_of_isPowMul {A : Type*} [NormedCommRing A] [CompleteSpace A]
    [IsTateRing A] (hA : IsPowMul (‖·‖ : A → ℝ)) {p : ℕ} [Fact p.Prime] (hpA : ‖(p : A)‖ < 1)
    (hroot : ∀ x : A, ‖x - 1‖ < 1 → ∃ y, y ^ p = x) : IsPerfectoidTateRing p A := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact isPerfectoidTateRing_of_subsingleton p A
  have := hA.normOneClass
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have := IsUniform.of_isPowMul hϖ hA
  have hO (x : A) : x ∈ powerBoundedSubring A ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hϖ.isPowerBounded_iff_norm_le_one hA)
  -- The natural numbers are power-bounded, so their norms are at most `1` and `A` is ultrametric.
  have := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm <|
    (normRingSeminorm A).isNonarchimedean_of_isPowMul hA fun n ↦ (hO _).mp (natCast_mem _ n)
  -- `ϖ` divides a power of `p`, so some pseudouniformiser divides `p`; take `p`-th roots twice.
  have hϖ1 : ‖ϖ‖ < 1 :=
    (isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul hA).mp hϖ.isTopologicallyNilpotent
  obtain ⟨t, ht⟩ := hϖ.isUnit.exists_right_inv
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (‖t‖ + 1)⁻¹ by positivity) hpA
  have hdvd : (⟨ϖ, (hO _).mpr hϖ1.le⟩ : powerBoundedSubring A) ∣ p ^ (n + 1) := by
    refine ⟨⟨t * p ^ (n + 1), (hO _).mpr ?_⟩, Subtype.ext (by simp [← mul_assoc, ht])⟩
    calc ‖t * p ^ (n + 1)‖ ≤ ‖t‖ * ‖(p : A)‖ ^ (n + 1) :=
          (norm_mul_le _ _).trans_eq (congrArg _ (hA _ n.succ_pos))
      _ ≤ (‖t‖ + 1) * (‖t‖ + 1)⁻¹ := by
          gcongr
          · linarith
          · exact (pow_le_pow_of_le_one (norm_nonneg _) hpA.le n.le_succ).trans hn.le
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨x, hxu, hx, hxp⟩ := exists_dvd_natCast hO hA hpA hroot n hϖ1 hϖ.isUnit hdvd
  obtain ⟨y, hyu, hy, hyx⟩ := exists_pow_dvd_of_dvd_natCast hO hA hpA hroot hx hxu hxp
  obtain ⟨b, hbu, hb, hby⟩ := exists_pow_dvd_of_dvd_natCast hO hA hpA hroot hy hyu
    ((dvd_pow_self y (NeZero.ne p)).trans (hyx.trans hxp))
  obtain ⟨e, he⟩ : b ^ p * b ^ p ∣ (p : powerBoundedSubring A) := by
    rw [← pow_add, ← two_mul]
    refine (pow_dvd_pow b (Nat.mul_le_mul_right p (Fact.out : p.Prime).two_le)).trans ?_
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hby p).trans (hyx.trans hxp)
  rw [mul_assoc] at he
  refine .of_surjective b (.of_norm_lt_one hbu hb) ⟨_, he⟩ fun x ↦ ?_
  have hbx : ‖((b ^ p * x : powerBoundedSubring A) : A)‖ < 1 := by
    rw [← mul_pow_sub_one (NeZero.ne p), mul_assoc]
    exact (norm_mul_le _ _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) ((hO _).mp (b ^ (p - 1) * x).property)).trans_lt hb
  obtain ⟨z, -, -, hz, -⟩ := exists_add_one_pow_eq hO hA hpA hroot hbx
  exact exists_pow_dvd_sub_pow_of_add_one_pow_eq hbu he hz

end TauCeti.Perfectoid
