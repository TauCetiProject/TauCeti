/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.ResidueTube.Taylor
public import TauCeti.RingTheory.PowerSeries.ResidueTube.Basic

/-!
The first-order Taylor identity, applied to actual power-series evaluations,
gives the affine new-digit law at every depth in a fixed residue tube.
-/

@[expose] public section

namespace PowerSeries.ResidueTube

open scoped BigOperators Matrix

variable {k : Type*} [CommSemiring k]

/-- Taking the constant coefficient of polynomial evaluation is residue-field
polynomial evaluation. -/
theorem constantCoeff_eval₂ {σ : Type*} (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    PowerSeries.constantCoeff (R := k) (MvPolynomial.eval₂ (PowerSeries.C (R := k)) x p) =
      MvPolynomial.eval (fun i => PowerSeries.constantCoeff (R := k) (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p j hp => simp [MvPolynomial.eval₂_mul, hp]

/-- Changing a series by a multiple of `t^n` leaves all preceding digits fixed. -/
theorem equalMod_add_X_pow (n : ℕ) (x b : PowerSeries k) :
    EqualMod k n (x + PowerSeries.X ^ n * b) x := by
  intro j hj
  simp [PowerSeries.coeff_X_pow_mul', show ¬ n ≤ j by omega]

/-- The newly added digit is an affine function whose linear part is the
Jacobian at the residue point. This is derived from actual polynomial
Taylor expansion, including the vanishing of the second-order remainder. -/
theorem polynomial_new_digit {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ k) (x : σ → PowerSeries k) (b : σ → k)
    (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff (R := k) n
      (MvPolynomial.eval₂ (PowerSeries.C (R := k))
        (fun i => x i + PowerSeries.X ^ n * PowerSeries.C (R := k) (b i)) p) =
      PowerSeries.coeff (R := k) n (MvPolynomial.eval₂ (PowerSeries.C (R := k)) x p) +
        ∑ i, MvPolynomial.eval (fun j => PowerSeries.constantCoeff (R := k) (x j))
          (MvPolynomial.pderiv i p) * b i := by
  obtain ⟨r, hr⟩ := polynomial_taylor_remainder (PowerSeries.C (R := k)) x
    (fun i => PowerSeries.C (R := k) (b i)) (PowerSeries.X ^ n) p
  rw [hr, map_add, map_add]
  have hfirst : PowerSeries.coeff (R := k) n
      (PowerSeries.X ^ n * directionalEval (PowerSeries.C (R := k)) x
        (fun i => PowerSeries.C (R := k) (b i)) p) =
      PowerSeries.constantCoeff (R := k)
        (directionalEval (PowerSeries.C (R := k)) x (fun i => PowerSeries.C (R := k) (b i)) p) := by
    simpa using PowerSeries.coeff_X_pow_mul
      (directionalEval (PowerSeries.C (R := k)) x (fun i => PowerSeries.C (R := k) (b i)) p) n 0
  have hsecond : PowerSeries.coeff (R := k) n ((PowerSeries.X ^ n)^2 * r) = 0 := by
    rw [← pow_mul, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ n * 2 ≤ n by omega]
  rw [hfirst, hsecond, add_zero]
  simp [directionalEval, constantCoeff_eval₂]

/-- Appending a digit appends precisely its monomial to the finite lift. -/
theorem liftDigits_snoc {n : ℕ} (x : Fin n → k) (b : k) :
    liftDigits k (Fin.snoc x b) =
      liftDigits k x + PowerSeries.monomial (R := k) n b := by
  classical
  unfold liftDigits
  rw [Fin.sum_univ_castSucc]
  simp

/-- A monomial written in the form used by the Taylor expansion. -/
theorem monomial_eq_X_pow_mul_C (n : ℕ) (b : k) :
    PowerSeries.monomial (R := k) n b = PowerSeries.X ^ n * PowerSeries.C (R := k) b := by
  ext j
  rw [mul_comm, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]

/-- The actual polynomial representative of a residue tube, with `n` free
coefficients after its prescribed constant coefficient. -/
noncomputable def tubeLift {d n : ℕ} (a : Fin d → k)
    (x : TruncatedInput k d n) : Fin d → PowerSeries k :=
  fun i => PowerSeries.C (R := k) (a i) + PowerSeries.X * liftDigits k (x i)

@[simp] theorem constantCoeff_tubeLift {d n : ℕ} (a : Fin d → k)
    (x : TruncatedInput k d n) (i : Fin d) :
    PowerSeries.constantCoeff (R := k) (tubeLift a x i) = a i := by
  simp [tubeLift]

/-- The map on the `n` free output digits induced by literal polynomial
substitution on a fixed residue tube. Its output is centered at `F(a)`. -/
noncomputable def tubePolynomialMap {d e : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k) (n : ℕ)
    (x : TruncatedInput k d n) : TruncatedInput k e n :=
  fun i j => PowerSeries.coeff (R := k) (j.val + 1)
    (MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) (F i))

/-- Appending one free digit changes the tube representative in degree `n+1`. -/
theorem tubeLift_snoc {d n : ℕ} (a : Fin d → k)
    (x : TruncatedInput k d n) (b : Fin d → k) (i : Fin d) :
    tubeLift a (fun j => Fin.snoc (x j) (b j)) i =
      tubeLift a x i + PowerSeries.X ^ (n+1) * PowerSeries.C (R := k) (b i) := by
  simp only [tubeLift, liftDigits_snoc, monomial_eq_X_pow_mul_C]
  rw [pow_succ]
  ring

/-- The affine translation of the new output digit, determined by the prefix. -/
noncomputable def tubeDigitOffset {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (x : TruncatedInput k d n) : Fin e → k :=
  fun i => PowerSeries.coeff (R := k) (n+1)
    (MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) (F i))

/-- Exact affine new-digit law for the actual polynomial tube map. -/
theorem tubePolynomialMap_snoc_last {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (x : TruncatedInput k d n) (b : Fin d → k) :
    (fun i => tubePolynomialMap F a (n+1)
      (fun j => Fin.snoc (x j) (b j)) i (Fin.last n)) =
      (jacobianAt F a) *ᵥ b + tubeDigitOffset F a x := by
  funext i
  simp only [tubePolynomialMap, Fin.val_last]
  rw [show tubeLift a (fun j => Fin.snoc (x j) (b j)) =
    (fun j => tubeLift a x j + PowerSeries.X ^ (n+1) * PowerSeries.C (R := k) (b j))
    from funext (tubeLift_snoc a x b)]
  rw [polynomial_new_digit _ _ _ _ (Nat.succ_pos n)]
  simp only [constantCoeff_tubeLift, Pi.add_apply, Matrix.mulVec, dotProduct,
    jacobianAt, tubeDigitOffset]
  exact add_comm _ _

/-- Earlier output digits are unchanged when a new input digit is appended. -/
theorem tubePolynomialMap_snoc_prefix {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (x : TruncatedInput k d n) (b : Fin d → k) :
    (fun i j => tubePolynomialMap F a (n+1)
      (fun r => Fin.snoc (x r) (b r)) i j.castSucc) =
      tubePolynomialMap F a n x := by
  funext i j
  unfold tubePolynomialMap
  have h : ∀ r, EqualMod k (n+1)
      (tubeLift a (fun r => Fin.snoc (x r) (b r)) r) (tubeLift a x r) := by
    intro r
    rw [tubeLift_snoc]
    exact equalMod_add_X_pow (n+1) _ _
  exact eval₂_equalMod k (F i) h (j.val+1) (by omega)

/-- Reattaching the known output residue to the computed output digits gives
exactly the actual polynomial value modulo `t^(n+1)`. -/
theorem tubePolynomialMap_reconstruct {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (x : TruncatedInput k d n) (i : Fin e) :
    EqualMod k (n+1)
      (tubeLift (fun j => MvPolynomial.eval a (F j)) (tubePolynomialMap F a n x) i)
      (MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) (F i)) := by
  intro j hj
  cases j with
  | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eval₂]
  | succ j =>
      have hjn : j < n := by omega
      simp only [tubeLift, map_add, PowerSeries.coeff_succ_C,
        PowerSeries.coeff_succ_X_mul, zero_add]
      rw [coeff_liftDigits k _ (⟨j, hjn⟩ : Fin n)]
      rfl

/-- Literal congruence vanishing on a residue tube with `n` free digits. -/
def TubeVanishesMod {d : ℕ} (p : MvPolynomial (Fin d) k) (a : Fin d → k)
    (n : ℕ) (x : TruncatedInput k d n) : Prop :=
  ∀ j < n+1, PowerSeries.coeff (R := k) j
    (MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) p) = 0

/-- Applying a polynomial to the reconstructed output digits gives exactly
its value on the actual polynomial output at the required precision. -/
theorem tubeVanishesMod_polynomialMap_iff {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (p : MvPolynomial (Fin e) k) (x : TruncatedInput k d n) :
    TubeVanishesMod p (fun i => MvPolynomial.eval a (F i)) n
      (tubePolynomialMap F a n x) ↔
      ∀ j < n+1, PowerSeries.coeff (R := k) j
        (MvPolynomial.eval₂ (PowerSeries.C (R := k))
          (fun i => MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) (F i)) p) = 0 := by
  have h := eval₂_equalMod k p (tubePolynomialMap_reconstruct F a x)
  unfold TubeVanishesMod
  constructor
  · intro hz j hj
    rw [← h j hj]
    exact hz j hj
  · intro hz j hj
    rw [h j hj]
    exact hz j hj

end PowerSeries.ResidueTube
