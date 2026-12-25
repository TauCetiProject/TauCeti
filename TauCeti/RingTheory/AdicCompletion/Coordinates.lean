/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Precompleteness from coordinates

Some rings, for example rings of Witt vectors, have their elements described by a sequence of
coordinates in another ring `R`, although subtraction is not coordinatewise. This file gives a
criterion for such a ring to be `I`-adically precomplete when `R` is `ϖ`-adically precomplete:
divisibility of coordinates by powers of `ϖ` must be compatible with differences and must be
cofinal with the powers of `I`.

## Main results

* `IsPrecomplete.of_dvd_coeff`: the criterion.

## References

* J. Jiang, `Mathlib.RingTheory.WittVector.Complete` in Mathlib: the coordinatewise diagonal
  construction for the `p`-adic case.
-/

public section

/-- Let `coeff` give the coordinates in `R` of the elements of `S`, and let `mk` construct an
element from arbitrary coordinates. Suppose that `ϖ ^ m` divides the first `n` coordinates of
`x - y` exactly when it divides the differences of those of `x` and `y`, that the first `m`
coordinates of an element of `I ^ (m + n)` are divisible by `ϖ ^ n`, and that for each `n` there
is an `M` such that `x ∈ I ^ n` whenever `ϖ ^ M` divides the first `n` coordinates of `x`. If `R`
is `ϖ`-adically precomplete, then `S` is `I`-adically precomplete. -/
theorem IsPrecomplete.of_dvd_coeff {R S : Type*} [CommRing R] [CommRing S] {I : Ideal S} (ϖ : R)
    [IsPrecomplete (Ideal.span {ϖ}) R] (coeff : S → ℕ → R) (mk : (ℕ → R) → S)
    (coeff_mk : ∀ a i, coeff (mk a) i = a i)
    (dvd_coeff_sub_iff : ∀ x y m n,
      (∀ i < n, ϖ ^ m ∣ coeff (x - y) i) ↔ ∀ i < n, ϖ ^ m ∣ coeff x i - coeff y i)
    (dvd_coeff_of_mem : ∀ x m n, x ∈ I ^ (m + n) → ∀ i < m, ϖ ^ n ∣ coeff x i)
    (mem_of_dvd_coeff : ∀ n, ∃ M, ∀ x, (∀ i < n, ϖ ^ M ∣ coeff x i) → x ∈ I ^ n) :
    IsPrecomplete I S where
  prec' f hf := by
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hf ⊢
    -- The coordinates of `f (k + k)` and `f (l + l)` below `k` agree modulo `ϖ ^ k`.
    have key {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < k) :
        ϖ ^ k ∣ coeff (f (k + k)) i - coeff (f (l + l)) i :=
      (dvd_coeff_sub_iff _ _ k k).1 (dvd_coeff_of_mem _ k k (hf (by omega))) i hi
    -- Hence the `i`-th coordinate of `f (2 * (k + i + 1))` is `ϖ`-adically Cauchy in `k`.
    choose L hL using fun i ↦ IsPrecomplete.prec ‹IsPrecomplete (Ideal.span {ϖ}) R›
      (f := fun k ↦ coeff (f (k + i + 1 + (k + i + 1))) i) fun {k l} hkl ↦ by
        simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hL
    -- The limit is computed coordinatewise from the `ϖ`-adic limits `L i` in `R`.
    refine ⟨mk L, fun n ↦ ?_⟩
    obtain ⟨M, hM⟩ := mem_of_dvd_coeff n
    -- Compare `f n` with `f N` for `N` large, and `f N` with the limit coordinatewise.
    set N := M + n + (M + n)
    rw [← sub_add_sub_cancel _ (f N)]
    refine add_mem (hf (by omega)) (hM _ ((dvd_coeff_sub_iff _ _ M n).2 fun j hj ↦ ?_))
    rw [coeff_mk, ← sub_add_sub_cancel _ (coeff (f (M + j + 1 + (M + j + 1))) j)]
    refine dvd_add ?_ (hL j M)
    rw [dvd_sub_comm]
    exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))
