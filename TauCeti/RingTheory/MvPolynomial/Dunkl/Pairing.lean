/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dunkl.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Dunkl pairing on polynomials

For a multiplicity `k` in a commutative ring `R`, the Dunkl pairing of two polynomials is
`[p, q]_k = (p(D) q)(0)`: evaluate `p` at the commuting Dunkl operators `D = (dunkl k i)ᵢ`,
apply the resulting operator to `q`, and take the constant coefficient. At `k = 0` it is the
Fischer pairing `[p, q] = (p(∂) q)(0)`, which the library calls `MvPolynomial.jetPairing`.

Multiplication by `X j` is adjoint to the Dunkl operator `dunkl k j`, by construction on the left
and by an induction on the left argument on the right. Together with the permutation invariance
this gives the symmetry of the pairing, for every commutative ring `R` and every multiplicity `k`,
without any positivity or integration. Homogeneous polynomials of different degrees are
orthogonal.

## Main definitions

* `TauCeti.dunklPairing k`: the Dunkl pairing `[p, q]_k = (p(D) q)(0)`, as a bilinear form.

## Main results

* `TauCeti.dunklPairing_X_mul_left`, `TauCeti.dunklPairing_X_mul_right`: multiplication by `X j`
  is adjoint to `dunkl k j`, on either side.
* `TauCeti.dunklPairing_mul_left`, `TauCeti.dunklPairing_mul_right`: multiplication by any
  polynomial `r` is adjoint to `r(D)`, on either side.
* `TauCeti.eq_dunklPairing_iff`: the pairing is the unique bilinear form normalized at `1` for
  which multiplication by each `X i` on the left is adjoint to `dunkl k i`.
* `TauCeti.dunklPairing_rename_rename`: the pairing is invariant under renaming the variables.
* `TauCeti.dunklPairing_comm`, `TauCeti.isSymm_dunklPairing`: the pairing is symmetric.
* `TauCeti.dunklPairing_eq_zero_of_isHomogeneous`: homogeneous polynomials of different degrees
  are orthogonal.
* `TauCeti.dunklPairing_eq_sum_homogeneousComponent`: the pairing is the sum of the pairings of
  the homogeneous components of the same degree.
* `TauCeti.dunklPairing_zero`: at multiplicity zero the Dunkl pairing is the jet pairing.

## References

* C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227, §1, for the pairing and its symmetry.
* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002),
  Definition 2.17 and Proposition 2.19.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The Dunkl pairing `[p, q]_k = (p(D) q)(0)`: evaluate `p` at the Dunkl operators of
multiplicity `k`, apply the resulting operator to `q`, and take the constant coefficient. -/
noncomputable def dunklPairing (k : R) : LinearMap.BilinForm R (MvPolynomial σ R) :=
  LinearMap.mk₂ R (fun p q ↦ constantCoeff (aevalDunkl k p q))
    (fun p p' q ↦ by simp) (fun c p q ↦ by simp)
    (fun p q q' ↦ by simp) (fun c p q ↦ by simp)

/-- Evaluation of the Dunkl pairing. -/
theorem dunklPairing_apply (k : R) (p q : MvPolynomial σ R) :
    dunklPairing k p q = constantCoeff (aevalDunkl k p q) :=
  LinearMap.mk₂_apply ..

/-- Multiplication by `X j` on the left argument is adjoint to `dunkl k j` on the right. -/
theorem dunklPairing_X_mul_left (k : R) (j : σ) (p q : MvPolynomial σ R) :
    dunklPairing k (X j * p) q = dunklPairing k p (dunkl k j q) := by
  rw [dunklPairing_apply, dunklPairing_apply, mul_comm, map_mul, aevalDunkl_X, mul_apply_eq_comp]

/-- Multiplication in the first slot acts by the polynomial calculus in the second. -/
theorem dunklPairing_mul_left (k : R) (p r q : MvPolynomial σ R) :
    dunklPairing k (p * r) q = dunklPairing k p (aevalDunkl k r q) := by
  rw [dunklPairing_apply, dunklPairing_apply, map_mul, mul_apply_eq_comp]

/-- Pairing a constant on the left multiplies the constant term on the right. -/
@[simp]
theorem dunklPairing_C_left (k r : R) (q : MvPolynomial σ R) :
    dunklPairing k (C r) q = r * constantCoeff q := by
  simp [dunklPairing_apply]

/-- Pairing with a constant on the right multiplies the constant term on the left. -/
@[simp]
theorem dunklPairing_C_right (k r : R) (p : MvPolynomial σ R) :
    dunklPairing k p (C r) = constantCoeff p * r := by
  simp [dunklPairing_apply]

/-- Pairing `1` on the left gives the constant term on the right. -/
@[simp]
theorem dunklPairing_one_left (k : R) (q : MvPolynomial σ R) :
    dunklPairing k 1 q = constantCoeff q := by
  simpa using dunklPairing_C_left k 1 q

/-- Pairing with `1` on the right gives the constant term on the left. -/
@[simp]
theorem dunklPairing_one_right (k : R) (p : MvPolynomial σ R) :
    dunklPairing k p 1 = constantCoeff p := by
  simp [dunklPairing_apply]

/-- Normalization at `1` and coordinate adjointness characterize the Dunkl pairing. -/
theorem eq_dunklPairing_iff (k : R) (B : LinearMap.BilinForm R (MvPolynomial σ R)) :
    B = dunklPairing k ↔ (∀ q, B 1 q = constantCoeff q) ∧
      ∀ p i q, B (p * X i) q = B p (dunkl k i q) := by
  constructor
  · rintro rfl
    exact ⟨dunklPairing_one_left k, fun p i q ↦ by rw [dunklPairing_mul_left, aevalDunkl_X]⟩
  rintro ⟨h1, hX⟩
  refine LinearMap.ext₂ fun p q ↦ ?_
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    rw [← mul_one (C r), ← smul_eq_C_mul, LinearMap.map_smul₂, h1]
    simp
  | add p r hp hr => simp only [LinearMap.map_add₂, hp, hr]
  | mul_X p i hp => rw [hX, hp, dunklPairing_mul_left, aevalDunkl_X]

/-- Renaming the variables along an equivalence preserves the Dunkl pairing. -/
@[simp]
theorem dunklPairing_rename_rename {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ)
    (p q : MvPolynomial σ R) :
    dunklPairing k (rename e p) (rename e q) = dunklPairing k p q := by
  rw [dunklPairing_apply, dunklPairing_apply, ← rename_aevalDunkl, constantCoeff_rename]

/-- Renaming the variables along an equivalence can be moved to the other argument as renaming
along its inverse. -/
theorem dunklPairing_rename_left {τ : Type*} [Fintype τ] [DecidableEq τ] (k : R) (e : σ ≃ τ)
    (p : MvPolynomial σ R) (q : MvPolynomial τ R) :
    dunklPairing k (rename e p) q = dunklPairing k p (rename e.symm q) := by
  rw [← dunklPairing_rename_rename k e p (rename e.symm q), rename_rename, Equiv.self_comp_symm,
    rename_id_apply]

/-- Multiplication by `X j` on the right argument is adjoint to `dunkl k j` on the left. -/
theorem dunklPairing_X_mul_right (k : R) (j : σ) (p q : MvPolynomial σ R) :
    dunklPairing k p (X j * q) = dunklPairing k (dunkl k j p) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp =>
    rw [mul_comm, dunklPairing_X_mul_left]
    rcases eq_or_ne i j with rfl | hij
    · simp only [dunkl_X_self_mul, map_add, map_smul, map_sum, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, dunklPairing_X_mul_left, hp,
        dunklPairing_rename_left, Equiv.symm_swap]
    · simp only [dunkl_X_mul_of_ne k hij.symm, dunkl_X_mul_of_ne k hij, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, dunklPairing_X_mul_left, hp,
        dunklPairing_rename_left, Equiv.symm_swap, Equiv.swap_comm j i]

/-- **Symmetry of the Dunkl pairing**: `[p, q]_k = [q, p]_k`, for every multiplicity `k`. -/
theorem dunklPairing_comm (k : R) (p q : MvPolynomial σ R) :
    dunklPairing k p q = dunklPairing k q p := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [mul_comm]
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => rw [mul_comm, dunklPairing_X_mul_left, hp, dunklPairing_X_mul_right]

/-- The Dunkl pairing is a symmetric bilinear form. -/
theorem isSymm_dunklPairing (k : R) : (dunklPairing (σ := σ) k).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (dunklPairing_comm k)

/-- Multiplication by any polynomial `r` in the second slot is adjoint to `r(D)` in the first
slot. -/
theorem dunklPairing_mul_right (k : R) (p q r : MvPolynomial σ R) :
    dunklPairing k p (q * r) = dunklPairing k (aevalDunkl k r p) q := by
  rw [dunklPairing_comm, dunklPairing_mul_left, dunklPairing_comm]

/-- Homogeneous polynomials of different degrees are orthogonal for the Dunkl pairing. -/
theorem dunklPairing_eq_zero_of_isHomogeneous (k : R) {m n : ℕ} {p q : MvPolynomial σ R}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) (h : m ≠ n) :
    dunklPairing k p q = 0 := by
  -- If `m < n` then `p(D) q` is homogeneous of positive degree, so its constant term vanishes.
  have key : ∀ {m n : ℕ} {p q : MvPolynomial σ R}, p.IsHomogeneous m → q.IsHomogeneous n →
      m < n → dunklPairing k p q = 0 := by
    intro m n p q hp hq h
    rw [dunklPairing_apply, constantCoeff_eq]
    exact (aevalDunkl_isHomogeneous k hp hq).coeff_eq_zero (by simp; omega)
  rcases h.lt_or_gt with h | h
  · exact key hp hq h
  · rw [dunklPairing_comm]
    exact key hq hp h

/-- The Dunkl pairing is the sum of the pairings of the homogeneous components of the same degree,
`[p, q]_k = ∑ₘ [pₘ, qₘ]_k`, by the orthogonality of different degrees. -/
theorem dunklPairing_eq_sum_homogeneousComponent (k : R) (p q : MvPolynomial σ R) :
    dunklPairing k p q = ∑ m ∈ Finset.range (p.totalDegree + 1),
      dunklPairing k (homogeneousComponent m p) (homogeneousComponent m q) := by
  conv_lhs => rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
  rw [map_sum (dunklPairing k), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) fun ha ↦ ?_
  · exact dunklPairing_eq_zero_of_isHomogeneous k (homogeneousComponent_isHomogeneous _ p)
      (homogeneousComponent_isHomogeneous _ q) (Ne.symm hba)
  · rw [Finset.mem_range, not_lt] at ha
    rw [homogeneousComponent_eq_zero a q (by omega), map_zero]

/-- At multiplicity zero the Dunkl pairing is the Fischer pairing `(p(∂) q)(0)`, that is, the jet
pairing of `p` with `q` viewed as a power series. -/
theorem dunklPairing_zero (p q : MvPolynomial σ R) :
    dunklPairing 0 p q = jetPairing p (q : MvPowerSeries σ R) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_eq]
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp =>
    rw [mul_comm, dunklPairing_X_mul_left, hp, dunkl_zero, Derivation.coeFn_coe, mul_comm,
      jetPairing_mul_X, MvPowerSeries.pderiv_coe]

end TauCeti
