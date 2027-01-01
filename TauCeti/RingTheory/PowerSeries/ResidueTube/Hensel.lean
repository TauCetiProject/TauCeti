/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.ResidueTube.Digits
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial Hensel bijections on every finite residue tube

The equivalence in this file acts by the literal coefficients of polynomial
substitution. Its proof uses the polynomial Taylor remainder and affine
new-digit law proved in the preceding files, followed by triangular lifting.
No orbit classification, parametrization, local normal-form statement, or
proposed zeta recurrence is used here.
-/

@[expose] public section

namespace PowerSeries.ResidueTube

open scoped BigOperators Matrix

variable {k : Type*} [CommRing k]

/-- The actual new-digit affine equivalences supplied by a polynomial map
whose Jacobian is invertible at its residue point. -/
noncomputable def polynomialDigitFibres {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) : DigitFibres k d :=
  fun _ x => ((jacobianAt F a).toLinearEquiv' hJ.invertible).toEquiv.trans
    (Equiv.addRight (tubeDigitOffset F a x))

/-- A polynomial with unit Jacobian induces a bijection on the `n` free
digits of a fixed residue tube. The following theorem identifies its action
with literal polynomial evaluation. -/
noncomputable def tubePolynomialEquiv {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) (n : ℕ) :
    TruncatedInput k d n ≃ TruncatedInput k d n :=
  digitChange k d (polynomialDigitFibres F a hJ) n

/-- The split form of the actual polynomial map is triangular. -/
theorem splitLast_tubePolynomialMap_snoc {d e n : ℕ}
    (F : Fin e → MvPolynomial (Fin d) k) (a : Fin d → k)
    (x : TruncatedInput k d n) (b : Fin d → k) :
    splitLastInput k e n
      (tubePolynomialMap F a (n+1) (fun j => Fin.snoc (x j) (b j))) =
      (tubePolynomialMap F a n x, (jacobianAt F a) *ᵥ b + tubeDigitOffset F a x) := by
  apply Prod.ext
  · exact tubePolynomialMap_snoc_prefix F a x b
  · exact tubePolynomialMap_snoc_last F a x b

/-- The all-depth Hensel equivalence is the actual polynomial coefficient
map, not an abstract change of variables postulated to have the right count. -/
@[simp] theorem tubePolynomialEquiv_apply {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) (n : ℕ) (x : TruncatedInput k d n) :
    tubePolynomialEquiv F a hJ n x = tubePolynomialMap F a n x := by
  induction n with
  | zero =>
      funext i j
      exact Fin.elim0 j
  | succ n ih =>
      obtain ⟨⟨y, b⟩, rfl⟩ := (splitLastInput k d n).symm.surjective x
      apply (splitLastInput k d n).injective
      change splitLastInput k d n
        (digitChange k d (polynomialDigitFibres F a hJ) (n+1)
          ((splitLastInput k d n).symm (y, b))) = _
      simp only [digitChange, Equiv.trans_apply, Equiv.apply_symm_apply]
      change _ = splitLastInput k d n
        (tubePolynomialMap F a (n+1) (fun j => Fin.snoc (y j) (b j)))
      rw [splitLast_tubePolynomialMap_snoc]
      apply Prod.ext
      · exact ih y
      · rfl

/-- Invertible Jacobian at the residue point gives literal polynomial
bijections at every depth, including the zero-depth singleton. -/
theorem tubePolynomialMap_bijective {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) (n : ℕ) :
    Function.Bijective (tubePolynomialMap F a n) := by
  have h : (tubePolynomialEquiv F a hJ n : TruncatedInput k d n → _) =
      tubePolynomialMap F a n := funext (tubePolynomialEquiv_apply F a hJ n)
  rw [← h]
  exact (tubePolynomialEquiv F a hJ n).bijective

/-- A determinant-unit version for applications with certified determinants. -/
theorem tubePolynomialMap_bijective_of_isUnit_det {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a).det) (n : ℕ) :
    Function.Bijective (tubePolynomialMap F a n) :=
  tubePolynomialMap_bijective F a
    ((Matrix.isUnit_iff_isUnit_det _).mpr hJ) n

/-- Every predicate has exactly the same finite count after applying the
actual polynomial coordinate map on a residue tube. -/
theorem tubePolynomial_count_preimage {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) (n : ℕ)
    (P : TruncatedInput k d n → Prop) :
    Nat.card {x : TruncatedInput k d n // P (tubePolynomialMap F a n x)} =
      Nat.card {y : TruncatedInput k d n // P y} := by
  let e := tubePolynomialEquiv F a hJ n
  exact Nat.card_congr (e.subtypeEquiv fun x => by simp only [e, tubePolynomialEquiv_apply])

/-- Count preservation stated directly for a polynomial in the actual full
polynomial output modulo `t^(n+1)`. -/
theorem tubePolynomial_count_vanishing {d : ℕ}
    (F : Fin d → MvPolynomial (Fin d) k) (a : Fin d → k)
    (hJ : IsUnit (jacobianAt F a)) (n : ℕ)
    (p : MvPolynomial (Fin d) k) :
    Nat.card {x : TruncatedInput k d n //
      ∀ j < n+1, PowerSeries.coeff (R := k) j
        (MvPolynomial.eval₂ (PowerSeries.C (R := k))
          (fun i => MvPolynomial.eval₂ (PowerSeries.C (R := k)) (tubeLift a x) (F i)) p) = 0} =
      Nat.card {y : TruncatedInput k d n //
        TubeVanishesMod p (fun i => MvPolynomial.eval a (F i)) n y} := by
  calc
    _ = Nat.card {x : TruncatedInput k d n //
        TubeVanishesMod p (fun i => MvPolynomial.eval a (F i)) n
          (tubePolynomialMap F a n x)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x =>
        (tubeVanishesMod_polynomialMap_iff F a p x).symm)
    _ = _ := tubePolynomial_count_preimage F a hJ n _

end PowerSeries.ResidueTube
