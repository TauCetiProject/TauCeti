/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Ghost

import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Ramified ghost components and the ramified Dwork criterion

Let `O` be a commutative ring, `π ∈ O` and `q` a natural number. In the main application `O` is
the ring of integers of a nonarchimedean local field, `π` is a uniformizer and `q` is the
cardinality of the residue field. For an `O`-algebra `A`, the `n`-th ramified ghost component of a
sequence `x : ℕ → A` is

`w_n(x) = ∑_{i ≤ n} π ^ i * x_i ^ (q ^ (n - i))`.

These are the ghost components of the ramified Witt vectors `W_O(A)` of Fargues and Fontaine, and
for `π = q = p` they are the ghost components of Mathlib's `p`-typical Witt vectors. They are the
evaluations of the ramified Witt polynomials `ramifiedWittPolynomial π q n`, and they are natural in
the `O`-algebra `A`.

The ramified Dwork criterion describes the ghost image. Suppose `π ∣ q` in `A` and `σ` is an
`O`-algebra endomorphism of `A` lifting `a ↦ a ^ q` modulo `π`. Then a sequence `y` is the sequence
of ghost components of some `x` exactly when `y (n + 1) ≡ σ (y n)` modulo `π ^ (n + 1)` for every
`n`. No completeness of `A` is needed, and neither is torsion-freeness. When `π` is moreover a
nonzerodivisor of `A`, the ghost map is injective, so each such `y` has exactly one preimage.
Torsion-freeness cannot be dropped from injectivity: if `π` maps to `0`, as in the residue field,
then `w_n(x) = x_0 ^ (q ^ n)` forgets every coordinate but the first.

The ramified ghost components are the `Q`-twisted ghost components `TauCeti.twistedGhost` for
`Q = X ^ q` (`TauCeti.twistedGhost_X_pow`), and the congruence, injectivity and Dwork results here
are the case `Q = X ^ q` of those in `TauCeti.RingTheory.WittVector.Ramified.Twisted.Ghost`.

## Main definitions

* `TauCeti.ramifiedGhost π q n x`: the ramified ghost component `w_n(x)`.
* `TauCeti.ramifiedWittPolynomial π q n`: the polynomial `∑_{i ≤ n} π ^ i X_i ^ (q ^ (n - i))`.

## Main results

* `TauCeti.ramifiedGhost_succ`: `w_{n+1}(x) = w_n(x ^ q) + π ^ (n + 1) x_{n+1}`.
* `TauCeti.twistedGhost_X_pow`: they are the twisted ghost components for `Q = X ^ q`.
* `TauCeti.map_ramifiedGhost`: ghost components commute with `O`-algebra maps.
* `TauCeti.aeval_ramifiedWittPolynomial`: `w_n` is the evaluation of the ramified Witt polynomial.
* `TauCeti.ramifiedGhost_injective`: the ghost map is injective when `π` is a nonzerodivisor.
* `TauCeti.not_injective_ramifiedGhost_of_algebraMap_eq_zero`: it is not injective when `π` maps
  to `0` in a nontrivial algebra.
* `TauCeti.dvd_sub_of_forall_le_pow_succ_dvd_ramifiedGhost_sub`: if `π ∣ q` and `π` is a
  nonzerodivisor, ghost components congruent modulo `π ^ (k + 1)` for `k ≤ n` force the
  coordinates up to `n` to be congruent modulo `π`.
* `TauCeti.exists_ramifiedGhost_eq_iff`: the ramified Dwork criterion for the ghost image.
* `TauCeti.exists_ramifiedGhost_natCard_residueField_eq_iff`: the criterion over a local ring
  whose maximal ideal lies in `(π)`, with `q = Nat.card` of the residue field. This is zero when
  the residue field is infinite.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1 and Lemme 1.2.1.
-/

public section

namespace TauCeti

open Finset MvPolynomial

section Ghost

variable {O : Type*} [CommRing O] {A B : Type*} [CommRing A] [Algebra O A] [CommRing B]
  [Algebra O B]

/-- The `n`-th ramified ghost component `w_n(x) = ∑_{i ≤ n} π ^ i * x_i ^ (q ^ (n - i))` of a
sequence `x` in an `O`-algebra `A`. -/
def ramifiedGhost (π : O) (q n : ℕ) (x : ℕ → A) : A :=
  ∑ i ∈ range (n + 1), algebraMap O A π ^ i * x i ^ q ^ (n - i)

variable {π : O} {q : ℕ}

theorem ramifiedGhost_def (n : ℕ) (x : ℕ → A) :
    ramifiedGhost π q n x = ∑ i ∈ range (n + 1), algebraMap O A π ^ i * x i ^ q ^ (n - i) :=
  (rfl)

@[simp]
theorem ramifiedGhost_zero (x : ℕ → A) : ramifiedGhost π q 0 x = x 0 := by
  simp [ramifiedGhost_def]

/-- The ghost recursion `w_{n+1}(x) = w_n(x ^ q) + π ^ (n + 1) x_{n+1}`. -/
theorem ramifiedGhost_succ (n : ℕ) (x : ℕ → A) :
    ramifiedGhost π q (n + 1) x =
      ramifiedGhost π q n (fun i ↦ x i ^ q) + algebraMap O A π ^ (n + 1) * x (n + 1) := by
  rw [ramifiedGhost_def, sum_range_succ, ramifiedGhost_def, Nat.sub_self, pow_zero, pow_one]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← pow_mul, ← pow_succ', Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hi))]

@[simp]
theorem ramifiedGhost_one (x : ℕ → A) :
    ramifiedGhost π q 1 x = x 0 ^ q + algebraMap O A π * x 1 := by
  simp [ramifiedGhost_succ]

/-- The ghost component `w_n(x)` only depends on the coordinates `x_0, …, x_n`. -/
theorem ramifiedGhost_congr {n : ℕ} {x y : ℕ → A} (h : ∀ i ≤ n, x i = y i) :
    ramifiedGhost π q n x = ramifiedGhost π q n y :=
  sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- Ramified ghost components are natural in the coefficient algebra. -/
@[simp]
theorem map_ramifiedGhost (f : A →ₐ[O] B) (n : ℕ) (x : ℕ → A) :
    f (ramifiedGhost π q n x) = ramifiedGhost π q n (fun i ↦ f (x i)) := by
  simp [ramifiedGhost_def]

/-- For `Q = X ^ q` the twisted ghost components are the ramified ghost components. -/
@[simp]
theorem twistedGhost_X_pow (q n : ℕ) (x : ℕ → A) :
    twistedGhost π (Polynomial.X ^ q) n x = ramifiedGhost π q n x := by
  have h : (fun a : A ↦ Polynomial.aeval a (Polynomial.X ^ q : Polynomial O)) = (· ^ q) :=
    funext fun a ↦ by simp
  simp only [twistedGhost_def, ramifiedGhost_def, h, pow_iterate]

/-- If `π` maps to `0` in `A`, the ghost components only see the first coordinate:
`w_n(x) = x_0 ^ (q ^ n)`. -/
theorem ramifiedGhost_of_algebraMap_eq_zero (hπ : algebraMap O A π = 0) (n : ℕ) (x : ℕ → A) :
    ramifiedGhost π q n x = x 0 ^ q ^ n := by
  simp [ramifiedGhost_def, sum_range_succ', hπ]

end Ghost

section Polynomial

variable {O : Type*} [CommRing O]

/-- The ramified Witt polynomial `∑_{i ≤ n} π ^ i X_i ^ (q ^ (n - i))` over `O`; its evaluation at
a sequence is the ramified ghost component `ramifiedGhost π q n`. -/
noncomputable def ramifiedWittPolynomial (π : O) (q n : ℕ) : MvPolynomial ℕ O :=
  ∑ i ∈ range (n + 1), C (π ^ i) * X i ^ q ^ (n - i)

theorem ramifiedWittPolynomial_def (π : O) (q n : ℕ) :
    ramifiedWittPolynomial π q n = ∑ i ∈ range (n + 1), C (π ^ i) * X i ^ q ^ (n - i) :=
  (rfl)

@[simp]
theorem aeval_ramifiedWittPolynomial {A : Type*} [CommRing A] [Algebra O A] (π : O) (q n : ℕ)
    (x : ℕ → A) : aeval x (ramifiedWittPolynomial π q n) = ramifiedGhost π q n x := by
  simp [ramifiedWittPolynomial, ramifiedGhost_def]

/-- The ramified ghost components of the variables are the ramified Witt polynomials. -/
@[simp]
theorem ramifiedGhost_X (π : O) (q n : ℕ) :
    ramifiedGhost π q n X = ramifiedWittPolynomial π q n := by
  rw [← aeval_ramifiedWittPolynomial, aeval_X_left_apply]

end Polynomial

section Dwork

variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] {π : O} {q : ℕ}

/-- `X ^ q` reduces to `X ^ q` modulo `π`, so the twisted results apply to `Q = X ^ q`. -/
private theorem map_X_pow_eq_X_pow :
    (Polynomial.X ^ q : Polynomial O).map (Ideal.Quotient.mk (Ideal.span {π})) =
      Polynomial.X ^ q := by
  simp

/-- If `π` is a nonzerodivisor of `A`, the ghost components `w_0, …, w_n` of a sequence determine
its coordinates `x_0, …, x_n`. -/
theorem eq_of_forall_le_ramifiedGhost_eq (hπ : algebraMap O A π ∈ nonZeroDivisors A) {n : ℕ}
    {x y : ℕ → A} (h : ∀ k ≤ n, ramifiedGhost π q k x = ramifiedGhost π q k y) :
    ∀ k ≤ n, x k = y k :=
  eq_of_forall_le_twistedGhost_eq (Q := Polynomial.X ^ q) hπ
    (by simpa only [twistedGhost_X_pow] using h)

/-- If `π` is a nonzerodivisor of `A`, a sequence is determined by its ramified ghost
components. -/
theorem ramifiedGhost_injective (hπ : algebraMap O A π ∈ nonZeroDivisors A) :
    Function.Injective fun (x : ℕ → A) n ↦ ramifiedGhost π q n x := by
  simpa only [twistedGhost_X_pow] using twistedGhost_injective (Q := Polynomial.X ^ q) hπ

/-- If `π` maps to `0` in a nontrivial `O`-algebra, the ghost map is not injective: the
sequences `(0, 0, 0, …)` and `(0, 1, 0, …)` have the same ghost components. -/
theorem not_injective_ramifiedGhost_of_algebraMap_eq_zero [Nontrivial A]
    (hπ : algebraMap O A π = 0) :
    ¬ Function.Injective fun (x : ℕ → A) n ↦ ramifiedGhost π q n x := fun h ↦ by
  have := congrFun (@h 0 (Pi.single 1 1) (funext fun n ↦ by
    simp [ramifiedGhost_of_algebraMap_eq_zero hπ])) 1
  simp at this

/-- If `π ∣ q` and `x_i ≡ y_i` modulo `π` for every `i ≤ n`, then `w_n(x) ≡ w_n(y)` modulo
`π ^ (n + 1)`. -/
theorem pow_succ_dvd_ramifiedGhost_sub_ramifiedGhost (hq : algebraMap O A π ∣ (q : A)) {n : ℕ}
    {x y : ℕ → A} (h : ∀ i ≤ n, algebraMap O A π ∣ x i - y i) :
    algebraMap O A π ^ (n + 1) ∣ ramifiedGhost π q n x - ramifiedGhost π q n y := by
  simpa only [twistedGhost_X_pow] using
    pow_succ_dvd_twistedGhost_sub_twistedGhost hq map_X_pow_eq_X_pow h

/-- Conversely, if `π ∣ q`, `π` is a nonzerodivisor of `A`, and `w_k(x) ≡ w_k(y)` modulo
`π ^ (k + 1)` for every `k ≤ n`, then `x_k ≡ y_k` modulo `π` for every `k ≤ n`. -/
theorem dvd_sub_of_forall_le_pow_succ_dvd_ramifiedGhost_sub (hq : algebraMap O A π ∣ (q : A))
    (hπ : algebraMap O A π ∈ nonZeroDivisors A) {n : ℕ} {x y : ℕ → A}
    (h : ∀ k ≤ n, algebraMap O A π ^ (k + 1) ∣ ramifiedGhost π q k x - ramifiedGhost π q k y) :
    ∀ k ≤ n, algebraMap O A π ∣ x k - y k := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    have ih := ih fun k hk ↦ h k (hk.trans m.le_succ)
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · exact ih k (Nat.lt_succ_iff.1 hk)
    -- The terms of `w_{m+1}` before the last one agree modulo `π ^ (m + 2)`: they are those of
    -- `w_{m+1}` at the sequences with last coordinate replaced by `0`.
    set π' := algebraMap O A π
    have hlow : π' ^ (m + 2) ∣ ramifiedGhost π q m (fun i ↦ x i ^ q) -
        ramifiedGhost π q m (fun i ↦ y i ^ q) := by
      have key := pow_succ_dvd_ramifiedGhost_sub_ramifiedGhost (n := m + 1) hq
        (x := Function.update x (m + 1) 0) (y := Function.update y (m + 1) 0) fun i hi ↦ by
          rcases hi.lt_or_eq with hi | rfl
          · have hi' : i ≠ m + 1 := hi.ne
            simpa [Function.update_of_ne hi'] using ih i (Nat.lt_succ_iff.1 hi)
          · simp
      have hcongr (z : ℕ → A) : ramifiedGhost π q m (fun i ↦ Function.update z (m + 1) 0 i ^ q) =
          ramifiedGhost π q m (fun i ↦ z i ^ q) :=
        ramifiedGhost_congr fun i hi ↦ by
          rw [Function.update_of_ne (by omega)]
      simpa [ramifiedGhost_succ, hcongr] using key
    have hfull := h (m + 1) le_rfl
    rw [ramifiedGhost_succ, ramifiedGhost_succ] at hfull
    have hlast : π' ^ (m + 1) * π' ∣ π' ^ (m + 1) * (x (m + 1) - y (m + 1)) := by
      rw [← pow_succ, mul_sub]
      convert dvd_sub hfull hlow using 1
      ring
    obtain ⟨c, hc⟩ := hlast
    exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors (pow_mem hπ (m + 1))).1
      (hc.trans (mul_assoc _ _ _))⟩

/-- If `π ∣ q` and `σ` lifts `a ↦ a ^ q` modulo `π`, then every sequence of ghost components
satisfies Dwork's congruence `w_{n+1}(x) ≡ σ (w_n(x))` modulo `π ^ (n + 1)`. -/
theorem pow_succ_dvd_ramifiedGhost_succ_sub (hq : algebraMap O A π ∣ (q : A)) (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (n : ℕ) (x : ℕ → A) :
    algebraMap O A π ^ (n + 1) ∣ ramifiedGhost π q (n + 1) x - σ (ramifiedGhost π q n x) := by
  simpa only [twistedGhost_X_pow] using
    pow_succ_dvd_twistedGhost_succ_sub hq map_X_pow_eq_X_pow σ hσ n x

/-- **The ramified Dwork criterion.** Suppose `π ∣ q` in `A` and `σ` is an `O`-algebra
endomorphism of `A` lifting `a ↦ a ^ q` modulo `π`. A sequence `y` is the sequence of ramified
ghost components of some `x` if and only if `y (n + 1) ≡ σ (y n)` modulo `π ^ (n + 1)` for every
`n`. Neither completeness nor `π`-torsion-freeness of `A` is needed; the latter gives uniqueness of
`x`, by `ramifiedGhost_injective`. This is the case `Q = X ^ q` of the twisted Dwork criterion
`exists_twistedGhost_eq_iff`. -/
theorem exists_ramifiedGhost_eq_iff (hq : algebraMap O A π ∣ (q : A)) (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (y : ℕ → A) :
    (∃ x : ℕ → A, ∀ n, ramifiedGhost π q n x = y n) ↔
      ∀ n, algebraMap O A π ^ (n + 1) ∣ y (n + 1) - σ (y n) := by
  simpa only [twistedGhost_X_pow] using
    exists_twistedGhost_eq_iff hq map_X_pow_eq_X_pow σ hσ y

/-- The ramified Dwork criterion over a local ring `O` whose maximal ideal is contained in `(π)`
(for instance a discrete valuation ring with uniformizer `π`), with `q = Nat.card` of the residue
field. If the residue field is infinite, this specializes the criterion to `q = 0`. -/
theorem exists_ramifiedGhost_natCard_residueField_eq_iff [IsLocalRing O]
    (hπ : IsLocalRing.maximalIdeal O ≤ Ideal.span {π})
    (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ Nat.card (IsLocalRing.ResidueField O))
    (y : ℕ → A) :
    (∃ x : ℕ → A, ∀ n, ramifiedGhost π (Nat.card (IsLocalRing.ResidueField O)) n x = y n) ↔
      ∀ n, algebraMap O A π ^ (n + 1) ∣ y (n + 1) - σ (y n) := by
  exact exists_ramifiedGhost_eq_iff
    (by simpa using map_dvd (algebraMap O A) (dvd_natCard_residueField hπ)) σ hσ y

end Dwork

end TauCeti
