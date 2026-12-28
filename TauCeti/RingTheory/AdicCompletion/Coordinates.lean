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
criterion for such a ring to be `I`-adically precomplete when `R` is `J`-adically precomplete:
membership of coordinates in powers of `J` must be compatible with differences and must be
cofinal with the powers of `I`.

## Main results

* `IsPrecomplete.of_coeff_mem_pow`: the criterion.

## References

* J. Jiang, `Mathlib.RingTheory.WittVector.Complete` in Mathlib: the coordinatewise diagonal
  construction for the `p`-adic case.
-/

public section

/-- Let `coeff` give the coordinates in `R` of the elements of `S`, and let `mk` construct an
element from arbitrary coordinates. Suppose that the first `n` coordinates of `x - y` lie in
`J ^ m` exactly when the differences of those of `x` and `y` do, that the first `m` coordinates of
an element of `I ^ (m + n)` lie in `J ^ n`, and that for each `n` there is an `M` such that
`x ∈ I ^ n` whenever the first `n` coordinates of `x` lie in `J ^ M`. If `R` is `J`-adically
precomplete, then `S` is `I`-adically precomplete. -/
theorem IsPrecomplete.of_coeff_mem_pow {R S : Type*} [CommRing R] [CommRing S] {I : Ideal S}
    (J : Ideal R) [IsPrecomplete J R] (coeff : S → ℕ → R) (mk : (ℕ → R) → S)
    (coeff_mk : ∀ a i, coeff (mk a) i = a i)
    (coeff_sub_mem_iff : ∀ x y m n,
      (∀ i < n, coeff (x - y) i ∈ J ^ m) ↔ ∀ i < n, coeff x i - coeff y i ∈ J ^ m)
    (coeff_mem_of_mem : ∀ x m n, x ∈ I ^ (m + n) → ∀ i < m, coeff x i ∈ J ^ n)
    (mem_of_coeff_mem : ∀ n, ∃ M, ∀ x, (∀ i < n, coeff x i ∈ J ^ M) → x ∈ I ^ n) :
    IsPrecomplete I S where
  prec' f hf := by
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hf ⊢
    -- The coordinates of `f (k + k)` and `f (l + l)` below `k` agree modulo `J ^ k`.
    have key {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < k) :
        coeff (f (k + k)) i - coeff (f (l + l)) i ∈ J ^ k :=
      (coeff_sub_mem_iff _ _ k k).1 (coeff_mem_of_mem _ k k (hf (by omega))) i hi
    -- Hence the `i`-th coordinate of `f (2 * (k + i + 1))` is `J`-adically Cauchy in `k`.
    choose L hL using fun i ↦ IsPrecomplete.prec ‹IsPrecomplete J R›
      (f := fun k ↦ coeff (f (k + i + 1 + (k + i + 1))) i) fun {k l} hkl ↦ by
        simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
        exact Ideal.pow_le_pow_right (by omega) (key (by omega) (by omega))
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hL
    -- The limit is computed coordinatewise from the `J`-adic limits `L i` in `R`.
    refine ⟨mk L, fun n ↦ ?_⟩
    obtain ⟨M, hM⟩ := mem_of_coeff_mem n
    -- Compare `f n` with `f N` for `N` large, and `f N` with the limit coordinatewise.
    set N := M + n + (M + n)
    rw [← sub_add_sub_cancel _ (f N)]
    refine add_mem (hf (by omega)) (hM _ ((coeff_sub_mem_iff _ _ M n).2 fun j hj ↦ ?_))
    rw [coeff_mk, ← sub_add_sub_cancel _ (coeff (f (M + j + 1 + (M + j + 1))) j)]
    refine add_mem ?_ (hL j M)
    rw [sub_mem_comm_iff]
    exact Ideal.pow_le_pow_right (by omega) (key (by omega) (by omega))
