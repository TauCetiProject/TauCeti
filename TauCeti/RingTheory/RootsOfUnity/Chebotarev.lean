/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import TauCeti.LinearAlgebra.Matrix.Determinant.ShiftPow
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Polynomial.Cyclotomic.Specialization

/-!
# Chebotarëv's theorem on roots of unity

This file proves Chebotarëv's theorem on roots of unity: for a prime `p`, a root `ζ` of
`Polynomial.cyclotomic (p ^ (r + 1)) A` in a characteristic-zero commutative ring `A`, and exponent
families `a, b : ι → ℕ` on a finite index type `ι` that are injective modulo `p`, the square matrix
`(ζ ^ (a i * b j))` has nonzero determinant (`Polynomial.IsRoot.det_pow_mul_ne_zero_of_cyclotomic`).

The proof uses the classical `(X - 1)`-expansion argument. Identifying `ι` with `Fin n`
(`n = Fintype.card ι`) and setting `f(X) = det (X ^ (a i * b j))` over `ℤ`, the coefficients of
`f(X + 1)` below degree `n * (n - 1) / 2` vanish (`TauCeti.coeff_det_X_add_one_pow_mul_eq_zero`),
and the coefficient at degree `n * (n - 1) / 2` multiplied by `∏ k : Fin n, k!` equals
`V(a) * V(b)` (`TauCeti.coeff_det_X_add_one_pow_mul_mul_prod_factorial`), where `V(a)` and `V(b)`
are the integer Vandermonde determinants of `fun i ↦ (a i : ℤ)` and `fun j ↦ (b j : ℤ)`. If
`f(ζ) = 0`, dividing out `(X - 1) ^ (n * (n - 1) / 2)` and specializing at `1` modulo `p`
(`Polynomial.natCast_dvd_coeff_comp_X_add_one_of_cyclotomic_of_forall_lt_eq_zero_of_aeval_eq_zero`)
shows `p` divides `V(a) * V(b)`, contradicting injectivity of `a` and `b` modulo `p`
(`Nat.Prime.not_natCast_dvd_det_vandermonde_of_injective`).

## Main results

* `Polynomial.IsRoot.det_pow_mul_ne_zero_of_cyclotomic`: Chebotarëv's theorem for a root of
  `Polynomial.cyclotomic (p ^ (r + 1)) A` in any characteristic-zero commutative ring.

## References

* N. G. Chebotarëv (1926), as presented in P. Stevenhagen and H. W. Lenstra, Jr., *Chebotarëv and
  his density theorem*, Math. Intelligencer 18 (1996), no. 2, pp. 26–37 (noting adaptations by
  Danilevskii 1937, Reshetnyak 1955, and Newman 1976).
-/

public section

open Polynomial
open scoped Matrix

/-- **Chebotarëv's theorem on roots of unity.** Let `ζ` be a root of the `p ^ (r + 1)`-th
cyclotomic polynomial in a characteristic-zero commutative ring `A` for a prime `p`, and let
`a, b : ι → ℕ` on a finite index type `ι` be injective modulo `p`. Then the square matrix
`(ζ ^ (a i * b j))` has nonzero determinant. -/
theorem Polynomial.IsRoot.det_pow_mul_ne_zero_of_cyclotomic {A ι : Type*} [CommRing A]
    [CharZero A] [Fintype ι] [DecidableEq ι] {p r : ℕ} {ζ : A}
    (hζ : (Polynomial.cyclotomic (p ^ (r + 1)) A).IsRoot ζ) (hp : p.Prime)
    {a b : ι → ℕ} (ha : Function.Injective fun i ↦ (a i : ZMod p))
    (hb : Function.Injective fun j ↦ (b j : ZMod p)) :
    (Matrix.of fun i j ↦ ζ ^ (a i * b j)).det ≠ 0 := by
  let e := Fintype.equivFin ι
  rw [← Matrix.det_reindex_self e]
  let α : Fin (Fintype.card ι) → ℕ := a ∘ e.symm
  let β : Fin (Fintype.card ι) → ℕ := b ∘ e.symm
  have hreidx : Matrix.reindex e e (Matrix.of fun i j ↦ ζ ^ (a i * b j)) =
      Matrix.of fun i j ↦ ζ ^ (α i * β j) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, α, β]
  rw [hreidx]
  let f : ℤ[X] := (Matrix.of fun i j ↦ (X : ℤ[X]) ^ (α i * β j)).det
  have hf_eval : aeval ζ f = (Matrix.of fun i j ↦ ζ ^ (α i * β j)).det := by
    dsimp only [f]
    rw [AlgHom.map_det]
    congr 1; ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, aeval_X]
  intro hzero
  rw [← hf_eval] at hzero
  have hf_comp : f.comp (X + 1) =
      (Matrix.of fun i j ↦ (X + 1 : ℤ[X]) ^ (α i * β j)).det :=
    TauCeti.det_pow_mul_comp_X_add_one α β
  have hp_dvd : (p : ℤ) ∣ (f.comp (X + 1)).coeff (Fintype.card ι * (Fintype.card ι - 1) / 2) :=
    f.natCast_dvd_coeff_comp_X_add_one_of_cyclotomic_of_forall_lt_eq_zero_of_aeval_eq_zero
      hp hζ _ (fun m hm ↦ by
        rw [hf_comp]
        exact TauCeti.coeff_det_X_add_one_pow_mul_eq_zero α β (by simpa using hm)) hzero
  rw [hf_comp] at hp_dvd
  have hvan_dvd := dvd_mul_of_dvd_left hp_dvd
    (∏ k : Fin (Fintype.card ι), ((k : ℕ).factorial : ℤ))
  rw [TauCeti.coeff_det_X_add_one_pow_mul_mul_prod_factorial (R := ℤ) α β] at hvan_dvd
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hvan_dvd with h1 | h2
  · exact hp.not_natCast_dvd_det_vandermonde_of_injective
      (fun _ _ h ↦ e.symm.injective (ha (by simpa only [Int.cast_natCast, α,
        Function.comp_apply] using h))) h1
  · exact hp.not_natCast_dvd_det_vandermonde_of_injective
      (fun _ _ h ↦ e.symm.injective (hb (by simpa only [Int.cast_natCast, β,
        Function.comp_apply] using h))) h2
