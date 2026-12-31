/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Defs
import TauCeti.Data.Nat.Choose.Dvd

/-!
# The general Leibniz rule for Leibniz endomorphisms

A linear endomorphism `f` of a (not necessarily associative or commutative) algebra `A` satisfies
the Leibniz rule when `f (x * y) = f x * y + x * f y`. Its powers then satisfy the general Leibniz
rule `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y`. If moreover a prime `p` kills `A`,
every binomial coefficient `p choose i` with `0 < i < p` vanishes on `A`, so `f ^ p` again
satisfies the Leibniz rule.

Both statements hold for any product `B : M → N → P` and endomorphisms of `P`, `M` and `N`
related by the Leibniz rule, such as tensor products and Lie brackets; for the second, `p` has to
kill `P`.

The statements use only linearity and the Leibniz rule. They are stated once here and specialise
to Mathlib's `Derivation` of a commutative algebra and to the derivations of noncommutative
algebras in `TauCeti.derivationLieAlgebra`, such as those of an exterior algebra.

## Main results

* `Module.End.pow_apply_of_leibniz`: the general Leibniz rule for endomorphisms `f`, `g`, `h` with
  `f (B x y) = B (g x) y + B x (h y)`, where `B : M → N → P` is any function.
* `Module.End.pow_apply_of_leibniz_of_nsmul_eq_zero`: if moreover `p` is prime and `p` kills `P`,
  then `fᵖ (B x y) = B (gᵖ x) y + B x (hᵖ y)`.
* `Module.End.pow_prime_pow_apply_of_leibniz_of_nsmul_eq_zero`: iterated `p ^ k`-th power version
  for a general product `B : M → N → P`.
* `Module.End.pow_apply_mul_of_leibniz`: the general Leibniz rule
  `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y` for a Leibniz endomorphism `f`.
* `Module.End.pow_apply_mul_mem_of_leibniz`: the elements all of whose iterates under a Leibniz
  endomorphism lie in a left ideal are closed under left multiplication.
* `Module.End.pow_leibniz_of_nsmul_eq_zero`: if `p` is prime and `p` kills `A`, the `p`-th power
  of a Leibniz endomorphism satisfies the Leibniz rule.
* `Module.End.pow_prime_pow_leibniz_of_nsmul_eq_zero`: the iterated `p ^ k`-th power version for
  multiplication.
-/

public section

namespace Module.End

open Finset in
/-- **The general Leibniz rule** for a product `B : M → N → P`. If linear endomorphisms `f`, `g`
and `h` of `P`, `M` and `N` satisfy `f (B x y) = B (g x) y + B x (h y)`, then
`fⁿ (B x y) = ∑_{i + j = n} (n choose i) • B (gⁱ x) (hʲ y)`. No linearity of `B` is required. The
proof is adapted from Mathlib's `LieDerivation.iterate_apply_lie`. -/
theorem pow_apply_of_leibniz {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] {f : Module.End R P}
    {g : Module.End R M} {h : Module.End R N} {B : M → N → P}
    (hB : ∀ x y, f (B x y) = B (g x) y + B x (h y)) (n : ℕ) (x : M) (y : N) :
    (f ^ n) (B x y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • B ((g ^ ij.1) x) ((h ^ ij.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := P) (fun i j ↦ B ((g ^ i) x) ((h ^ j) y)) n]
    simp only [pow_succ', _root_.mul_apply_eq_comp, ih, map_sum, map_nsmul, hB, nsmul_add,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- **The `p`-th power of Leibniz endomorphisms for a product `B : M → N → P` in characteristic
`p`.** If `p` is prime, `p • z = 0` for every `z : P`, and `f (B x y) = B (g x) y + B x (h y)`, then
`fᵖ (B x y) = B (gᵖ x) y + B x (hᵖ y)`: in the general Leibniz rule `pow_apply_of_leibniz` every
binomial coefficient `p choose i` with `0 < i < p` is divisible by `p`. No linearity of `B` is
required. -/
theorem pow_apply_of_leibniz_of_nsmul_eq_zero {R M N P : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {f : Module.End R P} {g : Module.End R M} {h : Module.End R N} {B : M → N → P}
    (hB : ∀ x y, f (B x y) = B (g x) y + B x (h y)) {p : ℕ} [hp : Fact p.Prime]
    (hP : ∀ z : P, p • z = 0) (x : M) (y : N) :
    (f ^ p) (B x y) = B ((g ^ p) x) y + B x ((h ^ p) y) := by
  rw [pow_apply_of_leibniz hB, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ p.choose i • B ((g ^ i) x) ((h ^ j) y)),
    hp.out.sum_range_choose_nsmul_eq_add (f := fun i ↦ B ((g ^ i) x) ((h ^ (p - i)) y))
      fun _ ↦ hP _]
  simp [add_comm]

/-- **Iterated `p`-th powers of Leibniz endomorphisms for a product `B : M → N → P` in
characteristic `p`.** If `p` is prime, `p • z = 0` for every `z : P`, and
`f (B x y) = B (g x) y + B x (h y)`, then `f ^ (p ^ k)` satisfies the Leibniz rule along
`g ^ (p ^ k)` and `h ^ (p ^ k)` for every `k : ℕ`. No linearity of `B` is required. -/
theorem pow_prime_pow_apply_of_leibniz_of_nsmul_eq_zero {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {f : Module.End R P} {g : Module.End R M} {h : Module.End R N} {B : M → N → P}
    (hB : ∀ x y, f (B x y) = B (g x) y + B x (h y)) {p : ℕ} [Fact p.Prime]
    (hP : ∀ z : P, p • z = 0) (k : ℕ) (x : M) (y : N) :
    (f ^ (p ^ k)) (B x y) = B ((g ^ (p ^ k)) x) y + B x ((h ^ (p ^ k)) y) := by
  induction k generalizing x y with
  | zero => simpa using hB x y
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul]
    exact pow_apply_of_leibniz_of_nsmul_eq_zero ih hP x y

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

open Finset in
/-- **The general Leibniz rule** for powers of a linear endomorphism `f` satisfying the Leibniz
rule: `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y`. Neither associativity nor
commutativity of multiplication is required. -/
theorem pow_apply_mul_of_leibniz {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) (n : ℕ) (x y : A) :
    (f ^ n) (x * y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((f ^ ij.1) x * (f ^ ij.2) y) :=
  pow_apply_of_leibniz (B := (· * ·)) hf n x y

/-- For an endomorphism `f` satisfying the Leibniz rule and a left ideal `I`, the elements `y` with
`fⁿ y ∈ I` for all `n` are closed under left multiplication by arbitrary elements. -/
theorem pow_apply_mul_mem_of_leibniz {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]
    {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) {I : Submodule A A} {y : A}
    (hy : ∀ n, (f ^ n) y ∈ I) (x : A) (n : ℕ) : (f ^ n) (x * y) ∈ I := by
  rw [pow_apply_mul_of_leibniz hf]
  exact sum_mem fun ij _ ↦ nsmul_mem (I.smul_mem _ (hy ij.2)) _

/-- **The `p`-th power of a Leibniz endomorphism in characteristic `p`.** If `p` is prime and
`p • x = 0` for every `x : A`, then the `p`-th power of a linear endomorphism satisfying the
Leibniz rule satisfies it again: in the general Leibniz rule `pow_apply_mul_of_leibniz` every
binomial coefficient `p choose i` with `0 < i < p` is divisible by `p`. Neither associativity nor
commutativity of multiplication is required. -/
theorem pow_leibniz_of_nsmul_eq_zero {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) {p : ℕ} [Fact p.Prime]
    (hA : ∀ x : A, p • x = 0) (x y : A) :
    (f ^ p) (x * y) = (f ^ p) x * y + x * (f ^ p) y :=
  pow_apply_of_leibniz_of_nsmul_eq_zero (B := (· * ·)) hf hA x y

/-- **Iterated `p`-th powers of a Leibniz endomorphism in characteristic `p`.** If `p` is prime
and `p • x = 0` for every `x : A`, then `f ^ (p ^ k)` satisfies the Leibniz rule for every
`k : ℕ`. Neither associativity nor commutativity of multiplication is required. -/
theorem pow_prime_pow_leibniz_of_nsmul_eq_zero {R A : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) {p : ℕ} [Fact p.Prime]
    (hA : ∀ x : A, p • x = 0) (k : ℕ) (x y : A) :
    (f ^ (p ^ k)) (x * y) = (f ^ (p ^ k)) x * y + x * (f ^ (p ^ k)) y :=
  pow_prime_pow_apply_of_leibniz_of_nsmul_eq_zero (B := (· * ·)) hf hA k x y

end Module.End
