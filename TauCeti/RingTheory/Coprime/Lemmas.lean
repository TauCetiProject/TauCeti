/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Coprimality of the products `a b (a + b)` and `a² + a b + b²`, and of prime powers

For coprime elements `a` and `b` of a commutative ring, the products `a b (a + b)` and
`a² + a b + b²` are coprime: the product `a b` and the sum `a + b` are coprime, and
`a² + a b + b²` is `(a + b)² - a b`.

Up to the factors `16`, these products are the square root of the discriminant and the `c₄` of
the Frey–Hellegouarch curve `y² = x (x - a) (x + b)`, whose discriminant is `16 (a b (a + b))²` and
whose `c₄` is `16 (a² + a b + b²)`. So the coprimality says that away from `2` the Frey curve of a
coprime pair has good or multiplicative reduction everywhere.

Multiplying a coprime pair by a common factor `y` preserves this: a common divisor of `y * a` and
`y * b`, for `a` and `b` coprime, divides `y`, as `y` is a combination of `y * a` and `y * b`.
This is how a gcd decomposition `(g * e, g * s)` with `e` and `s` coprime determines `g` up to
units. In the same way, a (possibly non-unital) ring homomorphism killing `P * a` and `P * b`
kills `P`, as `P` is a combination of `P * a` and `P * b`. For `f = Polynomial.aeval x` this says
that `P(x) = 0` when `(P * a)(x) = 0` and `(P * b)(x) = 0`, with `x` in any `R`-algebra.

Coprimality passes to a positive `q` whose prime factors all divide `N`: since `q ∣ N ^ q`, an
element coprime to `N` is coprime to `q`. It also passes to generated submonoids: if every element
of `A` is coprime to every element of `B`, so is every finite product of elements of `A` to every
finite product of elements of `B`.

Powers of distinct rational primes are pairwise coprime in any commutative ring, so divisibilities
`p ^ e p ∣ z` at finitely many distinct primes combine to `∏ p ∈ P, p ^ e p ∣ z`. Mathlib's
`Finset.prod_primes_dvd` gives only the squarefree product `∏ p ∈ P, p`. In particular a positive
integer `n` divides `z` in any commutative ring as soon as each prime power `p ^ v_p(n)` does.

Coprimality can be checked on a cover whose first Čech cohomology vanishes: two coefficients for a
Bézout identity are unique up to a multiple of `(y, -x)`, so the obstruction to gluing local
identities `a x + b y = 1` is a class in this cohomology group.

An element `a` acts bijectively on every module each of whose elements is killed by some element
coprime to `a`, for instance on a module all of whose elements are killed by powers of a fixed `b`
coprime to `a`: if `u * a + v * b = 1`, then `u` inverts the action of `a` on the elements killed by
`b`.

An element coprime to its image under a monoid-with-zero homomorphism to itself, such as a ring
endomorphism, is nonzero, and so is that image, in any nontrivial commutative semiring.

## Main results

* `IsCoprime.ne_zero_and_map_ne_zero`: if `b` is coprime to `e b`, both are nonzero.

* `IsCoprime.dvd_of_dvd_mul_right_of_dvd_mul_right`: if `x` divides `y * a` and `y * b` with `a`
  and `b` coprime, then `x` divides `y`.
* `IsCoprime.map_eq_zero_of_map_mul_eq_zero`: a non-unital ring homomorphism killing `P * a` and
  `P * b` with `a` and `b` coprime kills `P`.
* `IsCoprime.of_primeFactors_subset`: if every prime factor of `q > 0` divides `N`, an element
  coprime to `N` is coprime to `q`.
* `IsCoprime.of_mem_closure`: if every element of `A` is coprime to every element of `B`, the
  submonoids they generate are elementwise coprime.
* `TauCeti.bijective_smul_of_forall_exists_isCoprime_smul_eq_zero`: if every element of a
  module is killed by an element coprime to `a`, then `a` acts bijectively on the module.
* `IsCoprime.mul_mul_add_sq_add_mul_add_sq`: if `a` and `b` are coprime, so are `a b (a + b)` and
  `a² + a b + b²`.
* `IsCoprime.mul_add_mul_of_isUnit`: an invertible linear change `(a x + b y, c x + d y)` of a
  coprime pair is coprime.
* `IsCoprime.of_map_of_forall_exists_sub_eq`: coprimality descends along the equalizer of two ring
  homomorphisms whose difference is surjective.
* `Finset.prod_primes_pow_dvd`: prime powers dividing `z` combine to their product.
* `TauCeti.natCast_pow_multiplicity_dvd`: `p ^ v_p(n)` divides `n` in any semiring.
* `TauCeti.natCast_dvd_iff_forall_pow_multiplicity_dvd`: `n ∣ z` iff `p ^ v_p(n) ∣ z` for each
  prime factor `p` of `n ≠ 0`.
-/

public section

/-- If `x` divides both `y * a` and `y * b` with `a` and `b` coprime, then `x` divides `y`. -/
theorem IsCoprime.dvd_of_dvd_mul_right_of_dvd_mul_right {R : Type*} [CommSemiring R]
    {x y a b : R} (h : IsCoprime a b) (ha : x ∣ y * a) (hb : x ∣ y * b) : x ∣ y := by
  obtain ⟨u, v, huv⟩ := h
  calc x ∣ u * (y * a) + v * (y * b) := dvd_add (ha.mul_left u) (hb.mul_left v)
    _ = y * (u * a + v * b) := by ring
    _ = y := by rw [huv, mul_one]

-- Adapted from [TauCeti PR #47877](https://github.com/TauCetiProject/TauCeti/pull/47877) by
-- @weiwensangsang, itself adapted from `New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime` in
-- `grh/src/Lib/GaloisRep/Main/AllRanks.lean` of [grh-lean](https://github.com/lsernau/grh-lean),
-- commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
/-- A (possibly non-unital) ring homomorphism killing `P * a` and `P * b` with `a`, `b` coprime
kills `P`. -/
theorem IsCoprime.map_eq_zero_of_map_mul_eq_zero {F A B : Type*} [CommSemiring A]
    [NonUnitalNonAssocSemiring B] [FunLike F A B] [NonUnitalRingHomClass F A B] {P a b : A}
    (hab : IsCoprime a b) (f : F) (ha : f (P * a) = 0) (hb : f (P * b) = 0) : f P = 0 := by
  obtain ⟨u, v, huv⟩ := hab
  have hP : P = u * (P * a) + v * (P * b) :=
    calc P = P * (u * a + v * b) := by rw [huv, mul_one]
      _ = u * (P * a) + v * (P * b) := by ring
  rw [hP, map_add, map_mul f u, map_mul f v, ha, hb, mul_zero, mul_zero, add_zero]

/-- **Coprimality passes to a number whose prime factors divide `N`**: if every prime factor of
`q > 0` divides `N`, an element coprime to `N` is coprime to `q`, since `q ∣ N ^ q`. -/
theorem IsCoprime.of_primeFactors_subset {R : Type*} [CommSemiring R] {a : R} {N q : ℕ}
    (h : IsCoprime a (N : R)) (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    IsCoprime a (q : R) := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : q = 1 := (Nat.primeFactors_eq_empty.mp
      (Finset.subset_empty.mp (by simpa using hqN))).resolve_left hq.ne'
    simpa using isCoprime_one_right (x := a)
  · have hdvd : ((q : ℕ) : R) ∣ ((N ^ q : ℕ) : R) :=
      Nat.cast_dvd_cast ((Nat.dvd_pow_self_iff hq.ne' hN).mpr hqN)
    rw [Nat.cast_pow] at hdvd
    exact h.pow_right.of_isCoprime_of_dvd_right hdvd

/-- If every element of `A` is coprime to every element of `B`, then every element of the
submonoid generated by `A` is coprime to every element of the submonoid generated by `B`. -/
theorem IsCoprime.of_mem_closure {R : Type*} [CommSemiring R] {A B : Set R} {x y : R}
    (h : ∀ a ∈ A, ∀ b ∈ B, IsCoprime a b) (hx : x ∈ Submonoid.closure A)
    (hy : y ∈ Submonoid.closure B) : IsCoprime x y := by
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
    induction hy using Submonoid.closure_induction with
    | mem b hb => exact h a ha b hb
    | one => exact isCoprime_one_right
    | mul _ _ _ _ hb hb' => exact hb.mul_right hb'
  | one => exact isCoprime_one_left
  | mul _ _ _ _ ha ha' => exact ha.mul_left ha'

variable {R : Type*} [CommRing R] {a b : R}

/-- For coprime elements `a` and `b` of a commutative ring, the products `a b (a + b)` and
`a² + a b + b²` are coprime. -/
theorem IsCoprime.mul_mul_add_sq_add_mul_add_sq (h : IsCoprime a b) :
    IsCoprime (a * b * (a + b)) (a ^ 2 + a * b + b ^ 2) := by
  have hab : IsCoprime (a * b) (a + b) :=
    .mul_left (by simpa using h.mul_add_left_right 1) (by simpa using h.symm.add_mul_left_right 1)
  -- `a² + a b + b² = (a + b)² - a b`
  rw [show a ^ 2 + a * b + b ^ 2 = (a + b) ^ 2 + a * b * -1 by ring]
  exact .mul_left (hab.pow_right.add_mul_left_right _)
    (by simpa [sq, IsCoprime.neg_right_iff] using hab.symm)

/-- **An invertible linear change of a coprime pair is coprime**: if `x` and `y` are coprime and
`a d - b c` is a unit, then `a x + b y` and `c x + d y` are coprime. -/
theorem IsCoprime.mul_add_mul_of_isUnit {x y c d : R} (h : IsCoprime x y)
    (hdet : IsUnit (a * d - b * c)) : IsCoprime (a * x + b * y) (c * x + d * y) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨e, he⟩ := hdet.exists_left_inv
  -- `x` and `y` are the combinations `e (d X - b Y)` and `e (a Y - c X)` of `X = a x + b y` and
  -- `Y = c x + d y`
  exact ⟨e * (u * d - v * c), e * (v * a - u * b), by
    linear_combination (e * (a * d - b * c)) * huv + he⟩

/-- **Coprimality descends along an equalizer without first cohomology.** Let `g : R → P` be the
equalizer of two ring homomorphisms `d₀, d₁ : P → C` whose difference is surjective. If the images
of `x` and `y` in `P` are coprime, then so are `x` and `y`. For instance, `P` can be the product of
the rings of functions on the members of a cover, and `C` that of the overlaps. -/
theorem IsCoprime.of_map_of_forall_exists_sub_eq {R P C : Type*} [CommSemiring R] [CommRing P]
    [CommRing C] {g : R →+* P} (hg : Function.Injective g) {d₀ d₁ : P →+* C}
    (h : d₀.comp g = d₁.comp g)
    (hP : ∀ p, d₀ p = d₁ p → ∃ z, g z = p) (hC : ∀ w, ∃ p, d₀ p - d₁ p = w) {x y : R}
    (hxy : IsCoprime (g x) (g y)) : IsCoprime x y := by
  obtain ⟨a, b, hab⟩ := hxy
  have hx := RingHom.congr_fun h x
  have hy := RingHom.congr_fun h y
  have h₀ := congrArg d₀ hab
  have h₁ := congrArg d₁ hab
  simp only [RingHom.comp_apply, map_add, map_mul, map_one] at hx hy h₀ h₁
  rw [hx, hy] at h₀
  -- The two images of the coefficients `(a, b)` differ by a multiple of `(y, -x)`. Modify `a` and
  -- `b` by such a multiple so that the images agree.
  obtain ⟨p, hp⟩ := hC (d₀ a * d₁ b - d₁ a * d₀ b)
  obtain ⟨a', ha'⟩ := hP (a - p * g y) (by
    simp only [map_sub, map_mul, hy]
    linear_combination d₁ a * h₀ - d₀ a * h₁ - d₁ (g y) * hp)
  obtain ⟨b', hb'⟩ := hP (b + p * g x) (by
    simp only [map_add, map_mul, hx]
    linear_combination d₁ b * h₀ - d₀ b * h₁ + d₁ (g x) * hp)
  refine ⟨a', b', hg ?_⟩
  rw [map_add, map_mul, map_mul, ha', hb', map_one, ← hab]
  ring

/-- If `(p : R) ^ e p` divides `z` for each prime `p` in a finite set `P`, then so does the product
`∏ p ∈ P, (p : R) ^ e p`: distinct primes give pairwise coprime prime powers. -/
theorem Finset.prod_primes_pow_dvd {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) {z : R} (h : ∀ p ∈ P, (p : R) ^ e p ∣ z) :
    ∏ p ∈ P, (p : R) ^ e p ∣ z :=
  Finset.prod_dvd_of_coprime (fun p hp q hq hpq =>
    (((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq).cast).pow) h

namespace TauCeti

/-- If every element of a module `M` is killed by some element coprime to `a`, then `a` acts
bijectively on `M`. -/
theorem bijective_smul_of_forall_exists_isCoprime_smul_eq_zero {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {a : R} (h : ∀ x : M, ∃ b, IsCoprime a b ∧ b • x = 0) :
    Function.Bijective fun x : M ↦ a • x := by
  have key {b : R} (hab : IsCoprime a b) : ∃ u : R, ∀ x : M, b • x = 0 → u • a • x = x := by
    obtain ⟨u, v, huv⟩ := hab
    refine ⟨u, fun x hx ↦ ?_⟩
    calc u • a • x = (u * a + v * b) • x := by simp [add_smul, mul_smul, hx]
      _ = x := by rw [huv, one_smul]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨b, hb, hbx⟩ := h x
    obtain ⟨c, hc, hcy⟩ := h y
    obtain ⟨u, hu⟩ := key (hb.mul_right hc)
    beta_reduce at hxy
    rw [← hu x (by rw [mul_comm, mul_smul, hbx, smul_zero]), hxy,
      hu y (by rw [mul_smul, hcy, smul_zero])]
  · obtain ⟨b, hb, hbx⟩ := h x
    obtain ⟨u, hu⟩ := key hb
    exact ⟨u • x, by beta_reduce; rw [smul_comm, hu x hbx]⟩

/-- The `p`-part `p ^ v_p(n)` of a natural number `n` divides `n` in any semiring. -/
theorem natCast_pow_multiplicity_dvd {R : Type*} [Semiring R] (p n : ℕ) :
    (p : R) ^ multiplicity p n ∣ (n : R) := by
  exact_mod_cast Nat.cast_dvd_cast (α := R) (pow_multiplicity_dvd p n)

/-- In a commutative ring, a positive integer `n` divides `z` if and only if `p ^ v_p(n)` divides
`z` for each prime factor `p` of `n`. -/
theorem natCast_dvd_iff_forall_pow_multiplicity_dvd {n : ℕ} (hn : n ≠ 0) {z : R} :
    (n : R) ∣ z ↔ ∀ p ∈ n.primeFactors, (p : R) ^ multiplicity p n ∣ z := by
  refine ⟨fun h p _ ↦ ?_, fun h ↦ ?_⟩
  · exact (natCast_pow_multiplicity_dvd p n).trans h
  · rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    exact Finset.prod_primes_pow_dvd (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _ fun p hp ↦ by
      simpa [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)] using h p hp

/-- In a nontrivial commutative semiring, an element coprime to its image under a
monoid-with-zero homomorphism to itself, and that image, are both nonzero. From Tau Ceti PR #50771
by sqrt-of-2. -/
theorem _root_.IsCoprime.ne_zero_and_map_ne_zero {R F : Type*} [CommSemiring R] [Nontrivial R]
    [FunLike F R R] [MonoidWithZeroHomClass F R R] {e : F} {b : R} (hb : IsCoprime b (e b)) :
    b ≠ 0 ∧ e b ≠ 0 := by
  have he : e b ≠ 0 := by
    intro h
    have hu : IsUnit b := isCoprime_zero_right.mp (h ▸ hb)
    exact (hu.map e).ne_zero h
  exact ⟨fun h ↦ he (h.symm ▸ map_zero e), he⟩

end TauCeti
