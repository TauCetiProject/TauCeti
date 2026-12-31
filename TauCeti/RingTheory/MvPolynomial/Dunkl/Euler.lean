/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dunkl.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The polynomial Dunkl Euler operator

The degree-preserving operator `∑ i, X i * Dᵢ` differs from the ordinary Euler operator by
a sum of reflection differences. This makes its quadratic form for the Dunkl pairing
amenable to induction on degree. We count ordered pairs and double the identity so that
it holds even when two is not invertible.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The type-A Dunkl Euler operator with multiplicity `k`. -/
noncomputable def dunklEuler (k : R) : Module.End R (MvPolynomial σ R) :=
  ∑ i, (LinearMap.mulLeft R (X i)).comp (dunkl k i)

theorem dunklEuler_apply (k : R) (p : MvPolynomial σ R) :
    dunklEuler k p = ∑ i, X i * dunkl k i p := by
  simp [dunklEuler, LinearMap.sum_apply]

/-- The Dunkl Euler operator commutes with relabelling the coordinates. -/
theorem rename_dunklEuler {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ)
    (p : MvPolynomial σ R) :
    rename e (dunklEuler k p) = dunklEuler k (rename e p) := by
  simp only [dunklEuler_apply, map_sum, map_mul, rename_X, rename_dunkl]
  exact e.sum_comp (fun i ↦ X i * dunkl k i (rename e p))

/-- The Dunkl Euler operator preserves each homogeneous submodule. -/
theorem dunklEuler_isHomogeneous (k : R) {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) : (dunklEuler k p).IsHomogeneous n := by
  rw [dunklEuler_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  cases n with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hp),
      dunkl_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  | succ n => simpa [add_comm] using (isHomogeneous_X R i).mul (dunkl_isHomogeneous k i hp)

/-- Euler's identity with the type-A reflection correction on a homogeneous polynomial. -/
theorem two_smul_dunklEuler (k : R) {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    (2 : ℕ) • dunklEuler k p =
      (2 : ℕ) • (n • p) + k • ∑ i, ∑ j, (p - rename (Equiv.swap i j) p) := by
  let a (i j : σ) := X i * (if h : i = j then 0 else demazure R h p)
  have pair (i j : σ) : a i j + a j i = p - rename (Equiv.swap i j) p := by
    by_cases h : i = j
    · subst j
      simp [a]
    dsimp only [a]
    rw [dite_eq_right h, dite_eq_right (Ne.symm h), demazure_reverse h]
    simp only [LinearMap.neg_apply, mul_neg, ← sub_eq_add_neg, ← sub_mul,
      X_sub_X_mul_demazure]
  have hs : (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a i j) =
      ∑ i, ∑ j, (p - rename (Equiv.swap i j) p) := by
    simp_rw [← pair, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ a j i)]
  have he : dunklEuler k p = n • p + k • ∑ i, ∑ j, a i j := by
    simp only [dunklEuler_apply, dunkl_apply, mul_add, mul_smul_comm, Finset.mul_sum,
      Finset.sum_add_distrib, hp.sum_X_mul_pderiv, ← Finset.smul_sum, a]
  rw [he, smul_add, two_smul ℕ (k • _), ← smul_add, hs]

end TauCeti
