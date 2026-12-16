/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Polynomials of bounded degree as points of projective space

A polynomial `p` of degree at most `n` is determined by its coefficient vector
`(p.coeff 0, …, p.coeff n) : Fin (n + 1) → R`, which is nonzero when `p` is
(`Polynomial.coeff_fin_ne_zero`). Over a division ring this vector spans a point of
`ℙⁿ = ℙ K (Fin (n + 1) → K)`, and two such polynomials span the same point exactly when they differ
by a nonzero scalar; the nontrivial direction is `Polynomial.exists_eq_C_mul_of_mk_eq`.

## Main declarations

* `Polynomial.coeff_fin_ne_zero`: the coefficient vector of a nonzero polynomial of degree at most
  `n` is nonzero.
* `Polynomial.exists_eq_C_mul_of_mk_eq`: two polynomials of degree at most `n` whose coefficient
  vectors span the same point of `ℙⁿ` differ by a nonzero scalar.
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Polynomial

/-- The coefficient vector `(p.coeff 0, …, p.coeff n)` of a nonzero polynomial of degree at most
`n` is nonzero: it contains the leading coefficient. -/
theorem coeff_fin_ne_zero {R : Type*} [Semiring R] {n : ℕ} {p : R[X]} (hp : p ≠ 0)
    (hn : p.natDegree ≤ n) :
    (fun k : Fin (n + 1) => p.coeff k) ≠ 0 := by
  intro h
  have := congrFun h ⟨p.natDegree, Nat.lt_succ_of_le hn⟩
  exact hp (leadingCoeff_eq_zero.1 this)

/-- Two polynomials of degree at most `n` whose coefficient vectors span the same point of `ℙⁿ`
differ by a nonzero scalar. -/
theorem exists_eq_C_mul_of_mk_eq {K : Type*} [DivisionRing K] {n : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hp₀ : (fun k : Fin (n + 1) => p.coeff k) ≠ 0)
    (hq₀ : (fun k : Fin (n + 1) => q.coeff k) ≠ 0)
    (h : Projectivization.mk K (fun k : Fin (n + 1) => p.coeff k) hp₀ =
      Projectivization.mk K (fun k : Fin (n + 1) => q.coeff k) hq₀) :
    ∃ c : K, c ≠ 0 ∧ p = C c * q := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ _ hp₀ hq₀).1 h
  refine ⟨a, a.ne_zero, ?_⟩
  ext k
  rw [coeff_C_mul]
  by_cases hk : k ≤ n
  · simpa [Units.smul_def] using (congrFun ha ⟨k, Nat.lt_succ_of_le hk⟩).symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero]

end Polynomial
