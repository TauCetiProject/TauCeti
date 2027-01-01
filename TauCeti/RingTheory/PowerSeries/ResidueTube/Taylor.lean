/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.ResidueTube.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Mul

/-!
Polynomial first-order expansion with an explicit second-order remainder.
The identities follow by induction on multivariate polynomials.
-/

@[expose] public section

namespace PowerSeries.ResidueTube

open scoped BigOperators Matrix

section AlgebraicTaylor

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]

/-- The directional derivative obtained by pairing the evaluated gradient with a vector. -/
noncomputable def directionalEval (f : R →+* S) (x b : σ → S)
    (p : MvPolynomial σ R) : S :=
  ∑ i, MvPolynomial.eval₂ f x (MvPolynomial.pderiv i p) * b i

theorem directionalEval_C (f : R →+* S) (x b : σ → S) (c : R) :
    directionalEval f x b (MvPolynomial.C c) = 0 := by
  simp [directionalEval]

theorem directionalEval_add (f : R →+* S) (x b : σ → S)
    (p q : MvPolynomial σ R) :
    directionalEval f x b (p + q) =
      directionalEval f x b p + directionalEval f x b q := by
  simp [directionalEval, add_mul, Finset.sum_add_distrib]

theorem directionalEval_mul_X (f : R →+* S) (x b : σ → S)
    (p : MvPolynomial σ R) (j : σ) :
    directionalEval f x b (p * MvPolynomial.X j) =
      directionalEval f x b p * x j + MvPolynomial.eval₂ f x p * b j := by
  classical
  simp only [directionalEval, MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

/-- Universal Taylor expansion modulo the square of an arbitrary scalar.
The remainder is an actual element of the target ring. -/
theorem polynomial_taylor_remainder (f : R →+* S) (x b : σ → S)
    (ε : S) (p : MvPolynomial σ R) :
    ∃ r : S, MvPolynomial.eval₂ f (fun i => x i + ε * b i) p =
      MvPolynomial.eval₂ f x p + ε * directionalEval f x b p + ε ^ 2 * r := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨0, by simp [directionalEval_C]⟩
  | add p q hp hq =>
      rcases hp with ⟨rp, hp⟩
      rcases hq with ⟨rq, hq⟩
      refine ⟨rp + rq, ?_⟩
      rw [MvPolynomial.eval₂_add, hp, hq, directionalEval_add,
        MvPolynomial.eval₂_add]
      ring
  | mul_X p j hp =>
      rcases hp with ⟨r, hr⟩
      refine ⟨r * x j + directionalEval f x b p * b j + ε * r * b j, ?_⟩
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hr,
        directionalEval_mul_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      ring

/-- Exact first-order formula in a square-zero direction. -/
theorem polynomial_taylor_square_zero (f : R →+* S) (x b : σ → S)
    (ε : S) (hε : ε ^ 2 = 0) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ f (fun i => x i + ε * b i) p =
      MvPolynomial.eval₂ f x p + ε * directionalEval f x b p := by
  obtain ⟨r, h⟩ := polynomial_taylor_remainder f x b ε p
  simpa [hε] using h

end AlgebraicTaylor

section DualNumbers

variable {k σ : Type*} [CommSemiring k] [Fintype σ]

omit [Fintype σ] in
/-- Polynomial evaluation commutes with the inclusion into dual numbers. -/
theorem eval₂_inl (a : σ → k) (p : MvPolynomial σ k) :
    MvPolynomial.eval₂ (TrivSqZeroExt.inlHom k k)
      (fun i => TrivSqZeroExt.inl (a i)) p =
      TrivSqZeroExt.inl (MvPolynomial.eval a p) := by
  simpa only [RingHom.comp_id, Function.comp_def, MvPolynomial.eval₂_id,
    TrivSqZeroExt.inlHom_apply] using
    (MvPolynomial.eval₂_comp_left (TrivSqZeroExt.inlHom k k)
      (RingHom.id k) a p).symm

/-- The linear coefficient of actual polynomial evaluation on dual numbers. -/
theorem polynomial_dual_snd (a b : σ → k) (p : MvPolynomial σ k) :
    (MvPolynomial.eval₂ (TrivSqZeroExt.inlHom k k)
      (fun i => TrivSqZeroExt.inl (a i) +
        (DualNumber.eps : DualNumber k) * TrivSqZeroExt.inl (b i)) p).snd =
      ∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i p) * b i := by
  have hε : (DualNumber.eps : DualNumber k)^2 = 0 := by
    simp [pow_two]
  rw [polynomial_taylor_square_zero _ _ _ _ hε, eval₂_inl]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_mul,
    DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, one_mul, zero_add]
  unfold directionalEval
  rw [TrivSqZeroExt.fst_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TrivSqZeroExt.fst_mul, eval₂_inl]
  simp

/-- The Jacobian of an actual polynomial map at a residue point. -/
noncomputable def jacobianAt {d e : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k) :
    Matrix (Fin e) (Fin d) k :=
  fun i j => MvPolynomial.eval a (MvPolynomial.pderiv j (F i))

/-- Dual-number evaluation recovers the entire Jacobian applied to a vector. -/
theorem polynomialMap_dual_snd {d e : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a b : Fin d → k) :
    (fun i => (MvPolynomial.eval₂ (TrivSqZeroExt.inlHom k k)
      (fun j => TrivSqZeroExt.inl (a j) +
        (DualNumber.eps : DualNumber k) * TrivSqZeroExt.inl (b j)) (F i)).snd) =
      (jacobianAt F a) *ᵥ b := by
  funext i
  exact polynomial_dual_snd a b (F i)

/-- Any independently proved dual-number first-order identity identifies the
actual Jacobian matrix, by testing the standard basis vectors. -/
theorem jacobianAt_eq_of_dual_snd {d e : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (J : Matrix (Fin e) (Fin d) k)
    (h : ∀ b : Fin d → k,
      (fun i => (MvPolynomial.eval₂ (TrivSqZeroExt.inlHom k k)
        (fun j => TrivSqZeroExt.inl (a j) +
          (DualNumber.eps : DualNumber k) * TrivSqZeroExt.inl (b j)) (F i)).snd) =
        J *ᵥ b) : jacobianAt F a = J := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← polynomialMap_dual_snd F a (Pi.single j 1)]
  exact h _

end DualNumbers

end PowerSeries.ResidueTube
