/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
-- The statements only need the public imports above.
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Integrally closed algebras and subrings

For a field `k` and a nontrivial commutative `k`-algebra `A`, being integrally closed in `A`
means every element of `A` algebraic over `k` is a constant. An algebraically closed field is
integrally closed in every domain algebra.

If `R` is integrally closed in `A`, divisibility in `R` can be tested on `n`-th powers and
cleared monic polynomial relations `(p.scaleRoots b).eval a = 0` by any element of `R` that
becomes a unit in `A`. This is the non-domain form of Mathlib's `IsIntegrallyClosed.pow_dvd_pow_iff`
and the rational root test. Likewise, an element of `R` is a square in `A` if and only if it is a
square in `R`, and if `A` is a perfect ring then so is `R`.

If `x ∈ R` is a nonzerodivisor and `R ⧸ (x)` is reduced, then `R` is integrally closed in its
localization `R[1/x]`, and hence in its localization at any submonoid of the powers of `x`. The
passage to smaller submonoids is a general descent: if `R` is integrally closed in `B` and every
element of `M` becomes a unit in `B`, then `R` is integrally closed in its localization at `M`. In
particular an integrally closed ring is integrally closed in its localization at any submonoid of
nonzerodivisors.

If a subring `S` of `B` is integrally closed in `B`, then its preimage under a ring homomorphism
`f : A →+* B` is integrally closed in `A`. Conversely, a surjective ring homomorphism carries an
integrally closed subring containing its kernel to an integrally closed subring. Combining the two
steps, if `T ≤ R₀ ≤ A` with `R₀` integrally closed and `f : R₀ →+* B` carries `T` into a subring
`S` integrally closed in `B`, an element of `A` integral over `T` lies in `R₀` and is sent into `S`.

## Main results

* `TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic`: the elementwise criterion for a field
  to be integrally closed in a nontrivial commutative algebra.
* `TauCeti.isIntegrallyClosedIn_of_isAlgClosed`: an algebraically closed field is integrally
  closed in every domain algebra.
* `IsIntegrallyClosedIn.pow_dvd_pow_iff`: for `a ∈ R` invertible in `A` and `n ≠ 0`,
  `a ^ n ∣ b ^ n ↔ a ∣ b` in `R`.
* `IsIntegrallyClosedIn.dvd_of_eval_scaleRoots_eq_zero`: for `b ∈ R` invertible in `A` and a
  monic `p : R[X]`, `(p.scaleRoots b).eval a = 0` implies `b ∣ a`.
* `IsIntegrallyClosedIn.exists_eq_mul_of_pow_eq_mul_pow`: for `ϖ ∈ R` invertible in `A` and
  `e ≠ 0`, an `e`-th root `b` of `u * ϖ ^ e` gives an `e`-th root `s` of `u` with `b = ϖ * s`.
* `IsIntegrallyClosedIn.exists_mul_dvd_sub_pow_of_add_one_pow_eq`: if `b ∈ R` is invertible in
  `A`, `b ^ p * d` divides the prime `p` and `(z + 1) ^ p = 1 + b ^ p * x`, then `x` is a `p`-th
  power modulo `b * d`.
* `IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_eq_algebraMap`: an element of `A` some nonzero
  power of which is the image of a unit of `R` is itself the image of a unit of `R`.
* `IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq`: an element of `A` which,
  together with some `y ∈ A`, has sum and product in the image of `R` is itself in that image.
* `IsIntegrallyClosedIn.exists_units_map_eq_of_zpow_eq`: the same for unit groups and integer
  exponents, i.e. `Rˣ` is saturated in `Aˣ`.
* `IsIntegrallyClosedIn.mem_range_of_forall_pow_mul_mem`: if `R` is Noetherian, an element of
  `A` whose powers are all multiplied by one nonzerodivisor into the image of `R` is itself in that
  image.
* `IsIntegrallyClosedIn.isSquare_algebraMap_iff`: an element of `R` is a square in `A` if and only
  if it is a square in `R`.
* `IsIntegrallyClosedIn.perfectRing`: a ring integrally closed in a perfect ring is perfect.
* `IsIntegrallyClosedIn.transcendental_of_notMem_span_one`: if a field is integrally closed in a
  commutative algebra, every element outside the line spanned by `1` is transcendental.
* `IsIntegrallyClosedIn.of_isLocalization`: if `R` is integrally closed in `B` and every element
  of `M` becomes a unit in `B`, then `R` is integrally closed in its localization at `M`.
* `IsIntegrallyClosedIn.of_isLocalization_away`: `R` is integrally closed in `R[1/x]` for a
  nonzerodivisor `x` with `R ⧸ (x)` reduced.
* `IsIntegrallyClosedIn.of_isLocalization_of_le_powers`: `R` is integrally closed in its
  localization at any submonoid of the powers of such an `x`.
* `IsIntegrallyClosedIn.of_isLocalization_away_of_radical_eq_span`: the same conclusion for
  `R[1/x]` when the radical of `(x)` has a nonzerodivisor generator.
* `IsIntegrallyClosedIn.of_isLocalization_of_le_nonZeroDivisors`: an integrally closed ring is
  integrally closed in its localization at any submonoid of nonzerodivisors.
* `Subring.isIntegrallyClosedIn_comap`: the preimage of an integrally closed subring is integrally
  closed.
* `Subring.mem_of_pow_mem_of_isIntegrallyClosedIn`: an integrally closed subring contains every
  element some positive power of which it contains.
* `Subring.mem_of_pow_sub_mem_of_isIntegrallyClosedIn`: it also contains every `a` with
  `a ^ n - a` in it for some `n ≠ 1`.
* `Subring.perfectRing_of_isIntegrallyClosedIn`: instance version of
  `IsIntegrallyClosedIn.perfectRing` for subrings.
* `Subring.isIntegrallyClosedIn_map_of_ker_le`: a surjective ring homomorphism carries an
  integrally closed subring containing its kernel to an integrally closed subring.
* `Subring.exists_map_mem_of_isIntegral`: for `T ≤ R₀` with `R₀` integrally closed in `A` and
  `f : R₀ →+* B` carrying `T` into a subring `S` integrally closed in `B`, an element of `A`
  integral over `T` lies in `R₀` and is sent into `S`.
* `Subring.integralClosure_adjoin_toSubring_le_iff`: for an `R`-algebra `A`, a subring `U`
  integrally closed in `A` and a set `s : Set A`, the integral closure of `Algebra.adjoin R s` in
  `A` lies in `U` if and only if `U` contains the image of `R` and `s`.
* `TauCeti.isIntegrallyClosed_iff_forall_dvd_of_eval_scaleRoots_eq_zero`: a commutative ring is
  integrally closed if and only if cleared monic equations with nonzerodivisor denominators force
  divisibility of the numerator.
* `TauCeti.IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd`: if `A` is integrally closed and
  `algebraMap R A` preserves nonzerodivisors and reflects divisibility by them, then `R` is
  integrally closed.
* `Function.LeftInverse.isIntegrallyClosed_of_nonZeroDivisors_le` and
  `Function.LeftInverse.isIntegrallyClosed`: if `A` is integrally closed and `algebraMap R A` has
  an `R`-linear left inverse and preserves nonzerodivisors (in particular when `A` has no zero
  divisors), then `R` is integrally closed.
* `IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero`: in an integrally closed ring without zero
  divisors, `(p.scaleRoots b).eval a = 0` for a monic `p` implies `b ∣ a` for every `b` (including
  `b = 0`).
-/

public section

namespace TauCeti

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A field `k` is integrally closed in a nontrivial commutative `k`-algebra `A` exactly when
every element of `A` algebraic over `k` lies in the image of `k`. -/
theorem isIntegrallyClosedIn_iff_forall_isAlgebraic [Nontrivial A] :
    IsIntegrallyClosedIn k A ↔ ∀ x : A, IsAlgebraic k x → ∃ c : k, algebraMap k A c = x := by
  constructor
  · intro h x hx
    exact (isIntegrallyClosedIn_iff.mp h).2 hx.isIntegral
  · intro h
    exact isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun hx ↦ h _ hx.isAlgebraic⟩

/-- An algebraically closed field is integrally closed in every domain algebra. -/
theorem isIntegrallyClosedIn_of_isAlgClosed [IsAlgClosed k] [IsDomain A] :
    IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {z} hz ↦
    minpoly.mem_range_of_degree_eq_one k z
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz))⟩

end TauCeti

namespace IsIntegrallyClosedIn

section Basic

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

/-- If `R` is integrally closed in `A` and `a ∈ R` is a unit in `A`, then for `n ≠ 0`,
`a ^ n` divides `b ^ n` in `R` exactly when `a` divides `b` in `R`. Compare
`IsIntegrallyClosed.pow_dvd_pow_iff`, which asks `R` to be a domain integrally closed in its
fraction field. -/
theorem pow_dvd_pow_iff {n : ℕ} (hn : n ≠ 0) {a b : R} (ha : IsUnit (algebraMap R A a)) :
    a ^ n ∣ b ^ n ↔ a ∣ b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ pow_dvd_pow_of_dvd h n⟩
  obtain ⟨u, hu⟩ := ha
  have hpow : (algebraMap R A b * ↑u⁻¹) ^ n = algebraMap R A c := by
    rw [mul_pow, ← map_pow, hc]
    simp [← hu, mul_right_comm, ← mul_pow]
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_ne_zero hn)
    (hpow ▸ isIntegral_algebraMap)
  refine ⟨d, IsIntegralClosure.algebraMap_injective R R A ?_⟩
  simp [hd, ← hu, mul_left_comm (u : A)]

open Polynomial in
/-- **Rational root test in an integrally closed extension.** If `R` is integrally closed in `A`,
`b ∈ R` becomes a unit in `A`, and `(p.scaleRoots b).eval a = 0` for a monic polynomial `p : R[X]`,
then `b` divides `a` in `R`. -/
theorem dvd_of_eval_scaleRoots_eq_zero {p : R[X]} (hp : p.Monic) {a b : R}
    (hb : IsUnit (algebraMap R A b)) (h : (p.scaleRoots b).eval a = 0) : b ∣ a := by
  obtain ⟨u, hu⟩ := hb
  have hab : algebraMap R A b * (algebraMap R A a * ↑u⁻¹) = algebraMap R A a := by
    rw [← hu, mul_left_comm, Units.mul_inv, mul_one]
  have hz : IsIntegral R (algebraMap R A a * ↑u⁻¹) := by
    refine ⟨p, hp, (u.isUnit.pow p.natDegree).mul_left_cancel ?_⟩
    rw [mul_zero, hu, ← scaleRoots_eval₂_mul, hab, eval₂_at_apply, h, map_zero]
  obtain ⟨c, hc⟩ := isIntegral_iff.mp hz
  refine ⟨c, IsIntegralClosure.algebraMap_injective R R A ?_⟩
  rw [map_mul, hc, hab]

/-- If `R` is integrally closed in `A` and `ϖ ∈ R` becomes a unit in `A`, then for `e ≠ 0`, an
`e`-th root `b` of `u * ϖ ^ e` factors as `b = ϖ * s` with `s ^ e = u`. -/
theorem exists_eq_mul_of_pow_eq_mul_pow {ϖ u b : R} (hϖ : IsUnit (algebraMap R A ϖ))
    {e : ℕ} (he : e ≠ 0) (hb : b ^ e = u * ϖ ^ e) : ∃ s : R, b = ϖ * s ∧ s ^ e = u := by
  obtain ⟨s, hs⟩ := (pow_dvd_pow_iff he hϖ).mp ⟨u, by rw [hb, mul_comm]⟩
  refine ⟨s, hs, IsIntegralClosure.algebraMap_injective R R A <| (hϖ.pow e).mul_left_cancel ?_⟩
  rw [← map_pow, ← map_mul, ← mul_pow, ← hs, hb, mul_comm, map_mul, map_pow]

/-- Let `R` be integrally closed in `A` and let `b ∈ R` be a unit in `A` such that `b ^ p * d`
divides the prime `p` in `R`. If `1 + b ^ p * x` has a `p`-th root `z + 1` in `R`, then `x` is a
`p`-th power modulo `b * d`. -/
theorem exists_mul_dvd_sub_pow_of_add_one_pow_eq {p : ℕ} (hp : p.Prime) {b d x z : R}
    (hb : IsUnit (algebraMap R A b)) (hbp : b ^ p * d ∣ (p : R))
    (hz : (z + 1) ^ p = 1 + b ^ p * x) : ∃ w, b * d ∣ x - w ^ p := by
  -- Modulo `p z` the equation reads `z ^ p = b ^ p x`, so `b` divides `z`, and `x ≡ (z / b) ^ p`.
  obtain ⟨e, he⟩ := hbp
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp z 1
  have hzr : z ^ p = b ^ p * (x - d * e * z * r) := by
    linear_combination hz - hr - z * r * he
  obtain ⟨w, rfl, hw⟩ :=
    exists_eq_mul_of_pow_eq_mul_pow hb hp.ne_zero (hzr.trans (mul_comm _ _))
  exact ⟨w, e * w * r, by rw [hw]; ring⟩

/-- If `R` is integrally closed in `A`, an element of `A` some nonzero power of which is the image
of a unit of `R` is itself the image of a unit of `R`. -/
theorem exists_algebraMap_eq_of_pow_eq_algebraMap {n : ℕ} (hn : n ≠ 0) {x : A} {w : Rˣ}
    (h : x ^ n = algebraMap R A w) : ∃ v : Rˣ, algebraMap R A v = x := by
  obtain ⟨a, rfl⟩ := exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_ne_zero hn)
    (h ▸ isIntegral_algebraMap)
  have ha : a ^ n = w := IsIntegralClosure.algebraMap_injective R R A (by rw [map_pow, h])
  exact ⟨((isUnit_pow_iff hn).mp (ha ▸ w.isUnit)).unit, rfl⟩

open Polynomial in
/-- If `R` is integrally closed in `A` and `x, y ∈ A` have sum and product in the image of `R`,
then `x` is itself the image of an element of `R`. -/
theorem exists_algebraMap_eq_of_add_eq_of_mul_eq {x y : A} {s p : R}
    (hs : x + y = algebraMap R A s) (hp : x * y = algebraMap R A p) :
    ∃ r : R, algebraMap R A r = x := by
  refine isIntegral_iff.mp ⟨X ^ 2 - C s * X + C p, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, ← hs, ← hp]
  ring

/-- Let `R` be a Noetherian ring integrally closed in `A`. An element `x` of `A` is in the image of
`R` as soon as one nonzerodivisor `y` of `A` multiplies all powers of `x` into the image of `R`. -/
theorem mem_range_of_forall_pow_mul_mem [IsNoetherianRing R] {x y : A} (hy : y ∈ nonZeroDivisors A)
    (h : ∀ n : ℕ, x ^ n * y ∈ (algebraMap R A).range) : x ∈ (algebraMap R A).range := by
  -- Multiplication by `y` embeds `R[x]` into the image of `R`, which is a Noetherian module.
  have hle : (Algebra.adjoin R {x}).toSubmodule ≤
      (LinearMap.range (Algebra.linearMap R A)).comap (LinearMap.mulRight R y) := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simpa using h n
  have : IsNoetherian R (Algebra.adjoin R {x}).toSubmodule :=
    isNoetherian_of_injective ((LinearMap.mulRight R y).restrict
      (q := LinearMap.range (Algebra.linearMap R A)) hle) fun a b hab ↦ Subtype.ext <|
        (mul_cancel_right_mem_nonZeroDivisors hy).1 <| by simpa using congrArg Subtype.val hab
  exact isIntegral_iff.1 <|
    isIntegral_of_submodule_noetherian _ this x (Algebra.self_mem_adjoin_singleton R x)

/-- If `R` is integrally closed in `A`, a unit of `A` some nonzero integer power of which comes from
`Rˣ` itself comes from `Rˣ`: the image of `Rˣ` in `Aˣ` is saturated. This is the unit-group,
integer-exponent form of `exists_algebraMap_eq_of_pow_eq_algebraMap`. -/
theorem exists_units_map_eq_of_zpow_eq {n : ℤ} (hn : n ≠ 0) {y : Aˣ} {w : Rˣ}
    (h : y ^ n = Units.map (algebraMap R A : R →* A) w) :
    ∃ v : Rˣ, Units.map (algebraMap R A : R →* A) v = y := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    obtain ⟨v, hv⟩ := exists_algebraMap_eq_of_pow_eq_algebraMap hm (w := w)
      (x := (y : A)) (by simpa using congr(($h : A)))
    exact ⟨v, Units.ext (by simpa using hv)⟩
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    obtain ⟨v, hv⟩ := exists_algebraMap_eq_of_pow_eq_algebraMap hm (w := w⁻¹)
      (x := (y : A)) (by simpa using congr(((($h)⁻¹ : Aˣ) : A)))
    exact ⟨v, Units.ext (by simpa using hv)⟩

/-- If `R` is integrally closed in `A`, an element of `R` is a square in `A` if and only if it is a
square in `R`. For instance, a non-square of a field `k` stays a non-square in every `k`-algebra
in which `k` is algebraically closed, such as the function field of a geometrically integral
`k`-scheme. -/
@[simp]
theorem isSquare_algebraMap_iff {x : R} :
    IsSquare (algebraMap R A x) ↔ IsSquare x := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h.map (algebraMap R A)⟩
  obtain ⟨y, rfl⟩ := exists_algebraMap_eq_of_isIntegral_pow (R := R) (x := r)
    two_pos (by rw [sq, ← hr]; exact isIntegral_algebraMap)
  rw [← map_mul, (IsIntegralClosure.algebraMap_injective R R A).eq_iff] at hr
  exact ⟨y, hr⟩

variable (R A) in
/-- **A ring integrally closed in a perfect ring is perfect.** For instance the ring of integers of
a valuation on a perfect ring is perfect, by `Valuation.Integers.isIntegrallyClosedIn`. -/
theorem perfectRing (p : ℕ) [PerfectRing A p] : PerfectRing R p := by
  have hA := PerfectRing.bijective_frobenius (R := A) (p := p)
  have hinj := IsIntegralClosure.algebraMap_injective R R A
  refine ⟨⟨fun x y hxy ↦ hinj (hA.injective
      (by simpa [map_pow] using congrArg (algebraMap R A) hxy)),
    fun x ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := hA.surjective (algebraMap R A x)
  dsimp only at hy
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨1, hinj (by simpa using hy)⟩
  · obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_isIntegral_pow hp (hy ▸ isIntegral_algebraMap)
    exact ⟨r, hinj (by rw [map_pow, hr, hy])⟩

end Basic

/-- If a field `K` is integrally closed in a commutative algebra `B`, an element of `B` outside the
line `K ∙ 1` is transcendental over `K`. -/
theorem transcendental_of_notMem_span_one {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (hex : IsIntegrallyClosedIn K B) {u : B} (hu : u ∉ Submodule.span K {(1 : B)}) :
    Transcendental K u := fun halg ↦ by
  obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
  exact hu (hc ▸ Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩)

section Localization

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If `R` is integrally closed in `B` and every element of a submonoid `M` of `R` becomes a unit
in `B`, then `R` is integrally closed in its localization at `M`. -/
theorem of_isLocalization {B : Type*} [CommRing B] [Algebra R B] [IsIntegrallyClosedIn R B]
    {M : Submonoid R} [IsLocalization M A] (hM : ∀ m ∈ M, IsUnit (algebraMap R B m)) :
    IsIntegrallyClosedIn R A := by
  have hf (m : M) : IsUnit (Algebra.ofId R B m) := by
    rw [Algebra.ofId_apply]
    exact hM m m.property
  refine (IsLocalization.liftAlgHom (M := M) (S := A) hf).isIntegrallyClosedIn ?_ ‹_›
  rw [IsLocalization.coe_liftAlgHom]
  refine IsLocalization.lift_injective_of_injective _ fun x y hxy ↦
    IsIntegralClosure.algebraMap_injective R R B ?_
  simpa [Algebra.ofId_apply] using hxy

/-- **A ring is integrally closed in its localization at a nonzerodivisor with reduced quotient.**
If `x ∈ R` is a nonzerodivisor and `R ⧸ (x)` is reduced, then `R` is integrally closed in its
localization away from `x`. -/
theorem of_isLocalization_away {x : R} (hx : x ∈ nonZeroDivisors R)
    [IsReduced (R ⧸ Ideal.span {x})] [IsLocalization.Away x A] : IsIntegrallyClosedIn R A := by
  have hM₀ : Submonoid.powers x ≤ nonZeroDivisors R := Submonoid.powers_le.mpr hx
  have hinj : Function.Injective (algebraMap R A) := IsLocalization.injective A hM₀
  have hxA : algebraMap R A x ∈ nonZeroDivisors A :=
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers x) A (Submonoid.mem_map_of_mem _ hx)
  -- `x` divides `a` whenever `a / x` is integral over `R`, since `(x)` is a radical ideal
  have hdvd {w : A} (hw : IsIntegral R w) {a : R} (ha : algebraMap R A x * w = algebraMap R A a) :
      x ∣ a := by
    obtain ⟨p, hp, hpw⟩ := hw
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    refine IsNilpotent.eq_zero ⟨p.natDegree, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact Polynomial.dvd_pow_natDegree_of_eval₂_eq_zero hinj hp x a w hpw ha
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {z} hz ↦ ?_⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x z
  -- induction on the exponent of the denominator `x ^ n` of `z`
  induction n generalizing a with
  | zero => exact ⟨a, by simpa using ha.symm⟩
  | succ n ih =>
    obtain ⟨c, rfl⟩ := hdvd (hz.mul (isIntegral_algebraMap (x := x ^ n)))
      (by rw [← ha]; simp only [map_pow, pow_succ]; ring)
    refine ih c ?_
    rw [← mul_cancel_left_mem_nonZeroDivisors hxA, ← map_mul, ← ha]
    simp only [pow_succ]
    ring

/-- If `x ∈ R` is a nonzerodivisor and `R ⧸ (x)` is reduced, then `R` is integrally closed in its
localization `A` at any submonoid `M` of the powers of `x`, such as the powers of `x ^ e`. -/
theorem of_isLocalization_of_le_powers {x : R} (hx : x ∈ nonZeroDivisors R)
    [IsReduced (R ⧸ Ideal.span {x})] (M : Submonoid R) (hM : M ≤ Submonoid.powers x)
    [IsLocalization M A] : IsIntegrallyClosedIn R A := by
  have := of_isLocalization_away (A := Localization.Away x) hx
  exact of_isLocalization (B := Localization.Away x) fun m hm ↦ by
    obtain ⟨n, rfl⟩ := hM hm
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).pow n

/-- If the reduced divisor of `x` is generated by a nonzerodivisor `g`, then `R` is
integrally closed in its localization away from `x`. The multiplicity of `x` along the
components of this divisor need not be constant. -/
theorem of_isLocalization_away_of_radical_eq_span {x g : R} [IsLocalization.Away x A]
    (hg : g ∈ nonZeroDivisors R) (h : (Ideal.span {x}).radical = Ideal.span {g}) :
    IsIntegrallyClosedIn R A := by
  have hxg : g ∣ x := Ideal.mem_span_singleton.mp <|
    h ▸ Ideal.le_radical (Ideal.mem_span_singleton_self x)
  obtain ⟨n, hn⟩ := (h ▸ Ideal.mem_span_singleton_self g : g ∈ (Ideal.span {x}).radical)
  have : IsLocalization.Away g A :=
    IsLocalization.Away.of_dvd_pow_of_dvd_pow (m := 1) (by simpa using hxg)
      (Ideal.mem_span_singleton.mp hn)
  have : IsReduced (R ⧸ Ideal.span {g}) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (h ▸ Ideal.radical_isRadical _)
  exact of_isLocalization_away hg

/-- **An integrally closed ring is integrally closed in its localizations.** If `R` is integrally
closed and `M` consists of nonzerodivisors, then `R` is integrally closed in its localization at
`M`. -/
theorem of_isLocalization_of_le_nonZeroDivisors [IsIntegrallyClosed R]
    {M : Submonoid R} (hM : M ≤ nonZeroDivisors R) [IsLocalization M A] :
    IsIntegrallyClosedIn R A :=
  of_isLocalization (B := FractionRing R) fun m hm ↦
    IsLocalization.map_units (FractionRing R) ⟨m, hM hm⟩

end Localization

end IsIntegrallyClosedIn

namespace Subring

variable {A B : Type*} [CommRing A] [CommRing B]

/-- **The preimage of an integrally closed subring is integrally closed**: if `S` is integrally
closed in `B`, then `S.comap f` is integrally closed in `A` for every ring homomorphism
`f : A →+* B`. -/
instance isIntegrallyClosedIn_comap (f : A →+* B) (S : Subring B) [IsIntegrallyClosedIn S B] :
    IsIntegrallyClosedIn (S.comap f) A := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ Subring.mem_comap.mpr <|
    Subring.isIntegrallyClosedIn_iff.mp inferInstance <|
      (RingHom.IsIntegralElem.map hx f).of_range_le ?_
  rw [← RingHom.map_range, Algebra.algebraMap_ofSubring, Algebra.algebraMap_ofSubring,
    Subring.range_subtype, Subring.range_subtype]
  exact Subring.map_le_iff_le_comap.mpr le_rfl

/-- A subring `S` integrally closed in `A` contains every element `a` some positive power of which
lies in `S`. -/
theorem mem_of_pow_mem_of_isIntegrallyClosedIn {C : Type*} [SetLike C A] [SubringClass C A]
    {S : C} [IsIntegrallyClosedIn S A] {a : A} {n : ℕ} (hn : 0 < n) (ha : a ^ n ∈ S) : a ∈ S := by
  have hpow : IsIntegral S (a ^ n) := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      isIntegral_algebraMap (R := S) (A := A) (x := ⟨a ^ n, ha⟩)
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance (hpow.of_pow hn)

/-- A subring `S` integrally closed in `A` contains every element `a` with `a ^ n - a ∈ S` for
some `n ≠ 1`. For instance the integers of a valuation contain the roots of the Artin–Schreier
equations `z ^ p - z = c` with `c` an integer. -/
theorem mem_of_pow_sub_mem_of_isIntegrallyClosedIn {C : Type*} [SetLike C A] [SubringClass C A]
    {S : C} [IsIntegrallyClosedIn S A] {a : A} {n : ℕ} (hn : n ≠ 1) (ha : a ^ n - a ∈ S) :
    a ∈ S := by
  rcases Nat.lt_or_gt_of_ne hn with hn | hn
  · rw [Nat.lt_one_iff.mp hn, pow_zero] at ha
    simpa using sub_mem (one_mem S) ha
  · exact Subring.isIntegrallyClosedIn_iff.mp inferInstance
      ⟨Polynomial.X ^ n - Polynomial.X - Polynomial.C ⟨a ^ n - a, ha⟩,
        Polynomial.monic_X_pow_sub_X_sub_C _ hn, by simp [Algebra.algebraMap_ofSubsemiring_apply]⟩

/-- **A subring integrally closed in a perfect ring is perfect.** -/
instance perfectRing_of_isIntegrallyClosedIn (S : Subring A) [IsIntegrallyClosedIn S A] (p : ℕ)
    [PerfectRing A p] : PerfectRing S p :=
  IsIntegrallyClosedIn.perfectRing S A p

/-- A surjective ring homomorphism carries an integrally closed subring to an integrally closed
subring if its kernel is contained in that subring. -/
theorem isIntegrallyClosedIn_map_of_ker_le (S : Subring A) [IsIntegrallyClosedIn S A]
    (f : A →+* B) (hf : Function.Surjective f) (hker : (RingHom.ker f : Set A) ⊆ S) :
    IsIntegrallyClosedIn (S.map f) B := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun b hb ↦ ?_
  obtain ⟨a, rfl⟩ := hf b
  -- `S` and `S.map f` have the same image in `B`, so `f a` is a root of a monic polynomial
  -- with coefficients in `S`.
  obtain ⟨p, hp, hpa⟩ : (f.comp (algebraMap S A)).IsIntegralElem (f a) := by
    refine RingHom.IsIntegralElem.of_range_le hb ?_
    rw [← RingHom.map_range, Algebra.algebraMap_ofSubring, Algebra.algebraMap_ofSubring,
      Subring.range_subtype, Subring.range_subtype]
  have heval : f (Polynomial.aeval a p) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hpa]
  have hmem : Polynomial.aeval a p ∈ S := hker (RingHom.mem_ker.mpr heval)
  by_cases hdeg : p.natDegree = 0
  · have hone : (1 : B) = 0 := by
      simpa [Polynomial.eq_one_of_monic_natDegree_zero hp hdeg] using heval
    have hfa : f a = 0 := by rw [← mul_one (f a), hone, mul_zero]
    exact Subring.mem_map.mpr ⟨a, hker (RingHom.mem_ker.mpr hfa), rfl⟩
  · have hint : IsIntegral S (Polynomial.aeval a p) := by
      simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
        isIntegral_algebraMap (R := S) (A := A) (x := ⟨_, hmem⟩)
    exact Subring.mem_map.mpr
      ⟨a, Subring.isIntegrallyClosedIn_iff.mp inferInstance (hint.of_aeval_monic hp hdeg), rfl⟩

/-- Let `T ≤ R₀` be subrings of `A` with `R₀` integrally closed in `A`, and let `f : R₀ →+* B`
carry `T` into a subring `S` integrally closed in `B`. Then an element of `A` integral over `T`
lies in `R₀`, and `f` sends it into `S`. -/
theorem exists_map_mem_of_isIntegral {T R₀ : Subring A} (hT : T ≤ R₀) [IsIntegrallyClosedIn R₀ A]
    {S : Subring B} [IsIntegrallyClosedIn S B] (f : R₀ →+* B)
    (hf : ∀ a : R₀, (a : A) ∈ T → f a ∈ S) {x : A} (hx : IsIntegral T x) :
    ∃ hx₀ : x ∈ R₀, f ⟨x, hx₀⟩ ∈ S := by
  -- `x` is integral over `R₀`, and `f x` is integral over the image of `T`, which lies in `S`.
  have hT' : (algebraMap R₀ A).comp (Subring.inclusion hT) = algebraMap T A := by
    ext t
    simp only [RingHom.comp_apply, Algebra.algebraMap_ofSubsemiring_apply, Subring.coe_inclusion]
  have hx' : ((algebraMap R₀ A).comp (Subring.inclusion hT)).IsIntegralElem x := by
    rw [hT']
    exact hx
  have hx₀ : x ∈ R₀ := Subring.isIntegrallyClosedIn_iff.mp inferInstance hx'.of_comp
  have hy : (Subring.inclusion hT).IsIntegralElem ⟨x, hx₀⟩ :=
    .of_map (FaithfulSMul.algebraMap_injective R₀ A)
      (by rwa [Algebra.algebraMap_ofSubsemiring_apply])
  refine ⟨hx₀, Subring.isIntegrallyClosedIn_iff.mp inferInstance ((hy.map f).of_range_le ?_)⟩
  rw [Algebra.algebraMap_ofSubring, Subring.range_subtype]
  rintro _ ⟨t, rfl⟩
  rw [RingHom.comp_apply]
  exact hf _ (by rw [Subring.coe_inclusion]; exact t.property)

/-- Universal property of the integral closure of `Algebra.adjoin R s` in an `R`-algebra `A`: when a
subring `U` is integrally closed in `A`, `(integralClosure (Algebra.adjoin R s) A).toSubring ≤ U`
holds if and only if `U` contains the image of `R` and the set `s`. -/
theorem integralClosure_adjoin_toSubring_le_iff {R : Type*} [CommRing R] [Algebra R A]
    {U : Subring A} {s : Set A} [IsIntegrallyClosedIn U A] :
    (integralClosure (Algebra.adjoin R s) A).toSubring ≤ U ↔
      (∀ r, algebraMap R A r ∈ U) ∧ s ⊆ U := by
  have hadj : (integralClosure (Algebra.adjoin R s) A).toSubring ≤ U ↔
      (Algebra.adjoin R s).toSubring ≤ U := by
    rw [Subring.integralClosure_le_iff]
    simp only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, Subtype.forall,
      IsMemLE.le_iff_mem_imp_mem, Subalgebra.mem_toSubring]
  rw [hadj, Algebra.adjoin_eq_ring_closure, Subring.closure_le, Set.union_subset_iff,
    Set.range_subset_iff]
  simp only [SetLike.mem_coe]

end Subring

namespace TauCeti

open Polynomial in
/-- A commutative ring is integrally closed if and only if, for each monic polynomial and each
nonzerodivisor denominator, the cleared equation forces divisibility of the numerator. -/
theorem isIntegrallyClosed_iff_forall_dvd_of_eval_scaleRoots_eq_zero {R : Type*} [CommRing R] :
    IsIntegrallyClosed R ↔ ∀ {p : R[X]}, p.Monic → ∀ {a b : R}, b ∈ nonZeroDivisors R →
      (p.scaleRoots b).eval a = 0 → b ∣ a := by
  refine ⟨fun _ _ hp _ _ hb h ↦ IsIntegrallyClosedIn.dvd_of_eval_scaleRoots_eq_zero
    (A := FractionRing R) hp (IsLocalization.map_units (FractionRing R) ⟨_, hb⟩) h, fun hd ↦ ?_⟩
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {z} ⟨p, hp, hz⟩ ↦ ?_
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) z
  have h : (p.scaleRoots b.val).eval a = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
    exact scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero (by rwa [aeval_def])
  obtain ⟨c, rfl⟩ := hd hp b.property h
  exact ⟨c, (IsLocalization.mk'_mul_cancel_left c b).symm⟩

/-- **Descent of integral closedness along a divisibility-reflecting algebra.** If `A` is integrally
closed, `algebraMap R A` carries nonzerodivisors of `R` to nonzerodivisors of `A`, and a
nonzerodivisor of `R` divides an element of `R` whenever it does so in `A`, then `R` is integrally
closed. -/
theorem IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsIntegrallyClosed A]
    (hnzd : nonZeroDivisors R ≤ (nonZeroDivisors A).comap (algebraMap R A))
    (hdvd : ∀ {a b : R}, b ∈ nonZeroDivisors R → algebraMap R A b ∣ algebraMap R A a → b ∣ a) :
    IsIntegrallyClosed R := by
  refine isIntegrallyClosed_iff_forall_dvd_of_eval_scaleRoots_eq_zero.mpr
    fun {p} hp {a b} hb h ↦ hdvd hb ?_
  nontriviality A
  refine isIntegrallyClosed_iff_forall_dvd_of_eval_scaleRoots_eq_zero.mp ‹_›
    (hp.map (algebraMap R A)) (Submonoid.mem_comap.mp (hnzd hb)) ?_
  rw [← Polynomial.map_eval_scaleRoots _ (hp.natDegree_map (algebraMap R A)), h, map_zero]

end TauCeti

/-- **A linear retract of an integrally closed ring along a nonzerodivisor-preserving structure map
is integrally closed.** If `algebraMap R A` has an `R`-linear left inverse `π : A →ₗ[R] R` and
carries nonzerodivisors of `R` to nonzerodivisors of `A`, and `A` is integrally closed, then `R` is
integrally closed. -/
theorem Function.LeftInverse.isIntegrallyClosed_of_nonZeroDivisors_le {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [IsIntegrallyClosed A] {π : A →ₗ[R] R}
    (h : Function.LeftInverse π (algebraMap R A))
    (hnzd : nonZeroDivisors R ≤ (nonZeroDivisors A).comap (algebraMap R A)) :
    IsIntegrallyClosed R :=
  TauCeti.IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd hnzd fun {a b} _ ⟨y, hy⟩ ↦
    ⟨π y, by rw [← h a, hy, ← Algebra.smul_def, map_smul, smul_eq_mul]⟩

/-- **A linear retract of an integrally closed ring without zero divisors is integrally closed.** If
`algebraMap R A` has an `R`-linear left inverse and `A` is integrally closed without zero divisors,
then `R` is integrally closed. -/
theorem Function.LeftInverse.isIntegrallyClosed {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [NoZeroDivisors A] [IsIntegrallyClosed A] {π : A →ₗ[R] R}
    (h : Function.LeftInverse π (algebraMap R A)) : IsIntegrallyClosed R :=
  h.isIntegrallyClosed_of_nonZeroDivisors_le
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ h.injective)

open Polynomial in
/-- **Rational root test in an integrally closed ring without zero divisors.** If `a / b` is a root
of a monic polynomial `p`, in the denominator-free form `(p.scaleRoots b)(a) = 0`, then `b` divides
`a`. For `b = 0` the equation reads `a ^ n = 0`, so `a = 0`. -/
theorem IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero {R : Type*} [CommRing R]
    [NoZeroDivisors R] [IsIntegrallyClosed R] {p : R[X]} (hp : p.Monic) {a b : R}
    (h : (p.scaleRoots b).eval a = 0) : b ∣ a := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  · exact IsIntegrallyClosedIn.dvd_of_eval_scaleRoots_eq_zero (A := FractionRing R) hp
      (IsLocalization.map_units (FractionRing R) ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩) h
