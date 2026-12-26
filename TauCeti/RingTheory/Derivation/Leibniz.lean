/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Dvd

/-!
# The general Leibniz rule for Leibniz endomorphisms

A linear endomorphism `f` of a (not necessarily associative or commutative) algebra `A` satisfies
the Leibniz rule when `f (x * y) = f x * y + x * f y`. Its powers then satisfy the general Leibniz
rule `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y`. If moreover a prime `p` kills `A`,
every binomial coefficient `p choose i` with `0 < i < p` vanishes on `A`, so `f ^ p` again
satisfies the Leibniz rule.

Both statements use only linearity and the Leibniz rule, and hold more generally for a
biadditive map `B` in place of the multiplication: if `f (B x y) = B (g x) y + B x (h y)`, then
`fⁿ (B x y) = ∑_{i + j = n} (n choose i) • B (gⁱ x) (hʲ y)`. They are stated once here and
specialise to Mathlib's `Derivation` of a commutative algebra, to the derivations of
noncommutative algebras in `TauCeti.derivationLieAlgebra`, such as those of an exterior algebra,
and, with `B` the pure tensor map, to covariant derivatives on a tensor product of modules.

## Main results

* `Module.End.pow_apply_bilinear_of_leibniz`: the general Leibniz rule
  `fⁿ (B x y) = ∑_{i + j = n} (n choose i) • B (gⁱ x) (hʲ y)` for a biadditive map `B`.
* `Module.End.pow_apply_bilinear_of_leibniz_of_nsmul_eq_zero`: if `p` is prime and `p` kills the
  target of `B`, then `f ^ p (B x y) = B (g ^ p x) y + B x (h ^ p y)`.
* `Module.End.pow_apply_mul_of_leibniz`: the general Leibniz rule
  `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y` for a Leibniz endomorphism `f`.
* `Module.End.pow_leibniz_of_nsmul_eq_zero`: if `p` is prime and `p` kills `A`, the `p`-th power
  of a Leibniz endomorphism satisfies the Leibniz rule.
-/

public section

namespace Module.End

open Finset

section Bilinear

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]

/-- **The general Leibniz rule for a biadditive map.** If linear endomorphisms `f`, `g`, `h`
satisfy `f (B x y) = B (g x) y + B x (h y)` for a biadditive map `B`, then
`fⁿ (B x y) = ∑_{i + j = n} (n choose i) • B (gⁱ x) (hʲ y)`. Examples of `B` are the
multiplication of a (not necessarily associative) algebra and the pure tensor map
`(m, n) ↦ m ⊗ n`. The proof is adapted from Mathlib's `LieDerivation.iterate_apply_lie`. -/
theorem pow_apply_bilinear_of_leibniz (B : M →+ N →+ P) {f : Module.End R P}
    {g : Module.End R M} {h : Module.End R N} (hf : ∀ x y, f (B x y) = B (g x) y + B x (h y))
    (n : ℕ) (x : M) (y : N) :
    (f ^ n) (B x y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • B ((g ^ ij.1) x) ((h ^ ij.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := P) (fun i j ↦ B ((g ^ i) x) ((h ^ j) y)) n]
    simp only [pow_succ', _root_.mul_apply_eq_comp, ih, map_sum, map_nsmul, hf, nsmul_add,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- **The `p`-th power of a Leibniz endomorphism for a biadditive map in characteristic `p`.** If
`p` is prime, `p • z = 0` for every `z : P`, and `f (B x y) = B (g x) y + B x (h y)`, then
`f ^ p (B x y) = B (g ^ p x) y + B x (h ^ p y)`: in the general Leibniz rule
`pow_apply_bilinear_of_leibniz` every binomial coefficient `p choose i` with `0 < i < p` is
divisible by `p`. -/
theorem pow_apply_bilinear_of_leibniz_of_nsmul_eq_zero (B : M →+ N →+ P) {f : Module.End R P}
    {g : Module.End R M} {h : Module.End R N} (hf : ∀ x y, f (B x y) = B (g x) y + B x (h y))
    {p : ℕ} [hp : Fact p.Prime] (hP : ∀ z : P, p • z = 0) (x : M) (y : N) :
    (f ^ p) (B x y) = B ((g ^ p) x) y + B x ((h ^ p) y) := by
  rw [pow_apply_bilinear_of_leibniz B hf,
    Finset.sum_eq_add (0, p) (p, 0) (by simp [hp.out.ne_zero])]
  · simp [add_comm]
  · rintro ⟨i, j⟩ hij ⟨h0, hp'⟩
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by rintro rfl; simp_all
    have hi' : i < p := by
      refine lt_of_le_of_ne (by omega) ?_
      rintro rfl
      exact hp' (by simp_all)
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out hi hi'
    rw [hc, mul_comm, mul_nsmul, hP]
  · simp
  · simp

end Bilinear

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- **The general Leibniz rule** for powers of a linear endomorphism `f` satisfying the Leibniz
rule: `fⁿ (x * y) = ∑_{i + j = n} (n choose i) • fⁱ x * fʲ y`. Neither associativity nor
commutativity of multiplication is required. This is `pow_apply_bilinear_of_leibniz` for the
multiplication of `A`. -/
theorem pow_apply_mul_of_leibniz {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) (n : ℕ) (x y : A) :
    (f ^ n) (x * y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((f ^ ij.1) x * (f ^ ij.2) y) :=
  pow_apply_bilinear_of_leibniz (AddMonoidHom.mul (R := A)) hf n x y

/-- **The `p`-th power of a Leibniz endomorphism in characteristic `p`.** If `p` is prime and
`p • x = 0` for every `x : A`, then the `p`-th power of a linear endomorphism satisfying the
Leibniz rule satisfies it again: in the general Leibniz rule `pow_apply_mul_of_leibniz` every
binomial coefficient `p choose i` with `0 < i < p` is divisible by `p`. Neither associativity nor
commutativity of multiplication is required. -/
theorem pow_leibniz_of_nsmul_eq_zero {f : Module.End R A}
    (hf : ∀ x y : A, f (x * y) = f x * y + x * f y) {p : ℕ} [Fact p.Prime]
    (hA : ∀ x : A, p • x = 0) (x y : A) :
    (f ^ p) (x * y) = (f ^ p) x * y + x * (f ^ p) y :=
  pow_apply_bilinear_of_leibniz_of_nsmul_eq_zero (AddMonoidHom.mul (R := A)) hf hA x y

end Module.End
