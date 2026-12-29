/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Examples.Additive
public import TauCeti.RingTheory.ExponentialMap.LocalSlice

/-!
# Local slices: examples and counterexamples

Two examples show what the hypotheses in `TauCeti.RingTheory.ExponentialMap.LocalSlice` do.

* The condition of the slice theorem is sufficient but not necessary. In characteristic `p` the map
  `y ↦ y + t + c t^p` on `R[y]` has the local slice `y` with leading coefficient `c`. If `c ≠ 0` is
  not a unit, for instance `c = x ^ 2` in `R = 𝔽_p[x]`, there is no slice
  (`TauCeti.ExponentialMap.not_monic_ofXAddCMulXPow`), but `R[y]` is a polynomial ring in `y` over
  the invariants (`TauCeti.ExponentialMap.bijective_aeval_X`).
* A local slice whose leading coefficient is a zero divisor can be algebraic over the invariants.
  For `e ^ 2 = 0` and `e ≠ 0`, the variable `x` is a local slice of `x ↦ x + e x t`, and it
  satisfies the relation `e • x = e x` with invariant coefficients `e` and `e x`
  (`TauCeti.ExponentialMap.not_transcendental_X_ofSqEqZero`).

## Main results

* `TauCeti.ExponentialMap.minDegree_ofXAddCMulXPow`: the minimal degree of `y ↦ y + t + c t^p` is
  `p`.
* `TauCeti.ExponentialMap.isLocalSlice_X_ofSqEqZero`,
  `TauCeti.ExponentialMap.not_transcendental_X_ofSqEqZero`: for `e ^ 2 = 0` and `e ≠ 0`, the local
  slice `x` of `x ↦ x + e x t` is algebraic over the invariants.

## References

* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §4.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

namespace ExponentialMap

variable {R : Type*} [CommRing R]

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- In characteristic `p`, the minimal degree of `y ↦ y + t + c t^p` is `p`, for `c ≠ 0`. -/
theorem minDegree_ofXAddCMulXPow (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) {c : R} (hc : c ≠ 0) :
    (ofXAddCMulXPow p hp c).minDegree = p := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have : Nontrivial R := ⟨c, 0, hc⟩
  have hdeg : (C (C c) * X ^ p : R[X][Y]).natDegree = p :=
    natDegree_C_mul_X_pow p _ (C_ne_zero.2 hc)
  rw [minDegree_eq_natDegree_X, natDegree_def, ofXAddCMulXPow_X,
    natDegree_add_eq_right_of_natDegree_lt, hdeg]
  rw [hdeg, add_comm, natDegree_X_add_C]
  exact hp1

end NoZeroDivisors

section SqEqZero

variable {e : R} (he : e ^ 2 = 0) (he0 : e ≠ 0)

include he0

/-- For `e ^ 2 = 0` and `e ≠ 0`, the variable is a local slice of `x ↦ x + e x t`, of degree one and
with the zero divisor `e x` as leading coefficient. -/
theorem isLocalSlice_X_ofSqEqZero : (ofSqEqZero e he).IsLocalSlice X := by
  refine isLocalSlice_of_natDegree_eq_one ?_
  have h : C e * X ≠ (0 : R[X]) := fun h ↦ he0 (by simpa using congrArg (fun q ↦ q.coeff 1) h)
  rw [natDegree_def, ofSqEqZero_X, natDegree_C_add, natDegree_C_mul_X _ h]

/-- **A local slice can be algebraic over the invariants if its leading coefficient is a zero
divisor**: for `e ^ 2 = 0` and `e ≠ 0`, the elements `e` and `e x` are invariant under
`x ↦ x + e x t`, so `x` is a root of the polynomial `e T - e x`. -/
theorem not_transcendental_X_ofSqEqZero :
    ¬Transcendental (ofSqEqZero e he).invariants (X : R[X]) := by
  let a : (ofSqEqZero e he).invariants := algebraMap R _ e
  have hb : C e * X ∈ (ofSqEqZero e he).invariants := mem_invariants_iff.2 <| by
    have he' : (C (C e) : R[X][Y]) * C (C e) = 0 := by
      rw [← C_mul, ← C_mul, ← sq, he, C_0, C_0]
    have hC : ofSqEqZero e he (C e) = C (C e) := by
      rw [← Polynomial.algebraMap_eq, AlgHomClass.commutes, Polynomial.algebraMap_apply,
        Polynomial.algebraMap_eq]
    rw [map_mul, ofSqEqZero_X, hC, C_mul]
    linear_combination (C X * Y : R[X][Y]) * he'
  intro h
  have ha' : algebraMap _ R[X] a = C e := by
    rw [← IsScalarTower.algebraMap_apply, Polynomial.algebraMap_eq]
  have h0 := transcendental_iff.1 h (C a * X - C ⟨_, hb⟩) <| by
    rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C, ha', Subalgebra.algebraMap_def,
      Algebra.algebraMap_self_apply, sub_self]
  have ha : a = 0 := by simpa using congrArg (fun q ↦ q.coeff 1) h0
  exact he0 (C_injective (by simpa [a] using congrArg Subtype.val ha))

end SqEqZero

end ExponentialMap

end TauCeti
