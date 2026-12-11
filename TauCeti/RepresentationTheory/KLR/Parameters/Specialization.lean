/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fin.VecNotation

/-!
# Specialization and monicity of parameter products

The scalar in the composite of the cyclotomic resolution maps of Kang–Kashiwara
Theorem 4.15 has a general monic cyclotomic polynomial prefix times a product of
parameter polynomials. Tau Ceti specializes that prefix to a power of the extra
variable. Each indexed parameter factor pairs distinct colours; both colours may
vary with the index. After arbitrary specialization of the coefficient ring and
strand dots, the product has unit leading coefficient. Normalizing by the inverse
leading units makes a monic prefix times this product monic.

Over a nontrivial target ring, the natural degree of the bare product is the sum
of the first-variable degrees `edgeDegree A i j`. Mathlib's prefix rules then give
the degree and leading coefficient for a monic prefix, including the cyclotomic
power case. These statements include disconnected colours and empty products,
and require neither a domain nor homogeneous parameters. The substituted dot
values can be variables in a multivariate polynomial ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

namespace TauCeti.KLR.Parameters

open MvPolynomial

variable {I k S : Type*} [CommRing k] [CommRing S]
  {A : SymmetrizableDatum I} (P : Parameters A k)

private theorem coeff_eval₂_Q_of_edgeDegree_le {i j : I} (h : i ≠ j)
    (f : k →+* S) (v : S) {m : ℕ} (hm : edgeDegree A i j ≤ m) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).coeff m =
      if m = edgeDegree A i j then f (P.t i j h) else 0 := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero P h hz, (edgeDegree_eq_zero_iff A h).mpr hz,
      Polynomial.coeff_C]
  have hn : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero (fun he => hz ((edgeDegree_eq_zero_iff A h).mp he))
  have hpm (p : Fin (edgeDegree A i j)) : m ≠ (p : ℕ) := by omega
  rw [Q_of_cartan_ne_zero P h hz]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
  simp [-map_pow, ← Polynomial.C_pow, mul_assoc,
    Polynomial.coeff_C, (lt_of_lt_of_le hn hm).ne', hpm]

/-- Specializing the second variable does not increase the first-variable degree of `Q`. -/
theorem natDegree_eval₂_Q_le (i j : I) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).natDegree ≤
      edgeDegree A i j := by
  by_cases h : i = j
  · subst j
    simp
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  simp [P.coeff_eval₂_Q_of_edgeDegree_le h f v hm.le, hm.ne']

/-- For distinct colours, the highest possible coefficient of `Q(X,v)` is the prescribed
leading unit,
independently of the specialization of the second variable. -/
@[simp]
theorem coeff_eval₂_Q_edgeDegree {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).coeff
      (edgeDegree A i j) = f (P.t i j h) := by
  simp [P.coeff_eval₂_Q_of_edgeDegree_le h f v le_rfl]

/-- Over a nontrivial target ring, `Q(X,v)` has natural degree `edgeDegree A i j`. -/
@[simp]
theorem natDegree_eval₂_Q [Nontrivial S] (i j : I) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).natDegree =
      edgeDegree A i j := by
  by_cases h : i = j
  · subst j
    simp [edgeDegree_def]
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (P.natDegree_eval₂_Q_le i j f v)
    (by rw [P.coeff_eval₂_Q_edgeDegree h f v]; exact ((P.t i j h).isUnit.map f).ne_zero)

/-- For distinct colours, the leading coefficient of `Q(X,v)` is its prescribed unit. -/
@[simp]
theorem leadingCoeff_eval₂_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).leadingCoeff =
      f (P.t i j h) := by
  nontriviality S
  rw [Polynomial.leadingCoeff, P.natDegree_eval₂_Q i j f v, P.coeff_eval₂_Q_edgeDegree h f v]

/-- For distinct colours, the leading coefficient of `Q(X,v)` is a unit after
arbitrary specialization. -/
theorem isUnit_leadingCoeff_eval₂_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    IsUnit (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v]
      (P.Q i j)).leadingCoeff := by
  rw [P.leadingCoeff_eval₂_Q h f v]
  exact (P.t i j h).isUnit.map f

/-- For distinct colours, specializing the second variable and normalizing makes `Q` monic.
This includes disconnected colours, where the result is the constant polynomial one. -/
theorem monic_normalized_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (Polynomial.C (f ((P.t i j h)⁻¹ : kˣ)) *
      eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).Monic := by
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [P.leadingCoeff_eval₂_Q h f v, ← map_mul]
  simp

/-- For distinct colours, `Q(X,v)` is regular after arbitrary specialization of the coefficient
ring and second
variable, because its leading coefficient is a unit. -/
theorem isRegular_eval₂_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    IsRegular (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)) :=
  (P.monic_normalized_Q h f v).isRegular.of_mul_right

end TauCeti.KLR.Parameters

namespace TauCeti.KLR.Parameters

open Polynomial

variable {I k S σ : Type*} [CommRing k] [CommRing S]
  {A : SymmetrizableDatum I} (P : Parameters A k)
  (s : Finset σ) (a b : σ → I) (hne : ∀ r ∈ s, a r ≠ b r)
  (f : k →+* S) (v : σ → S)

include hne

/-- Dividing a finite parameter product with a monic prefix by its leading units makes
it monic when every indexed factor pairs distinct colours, even after specialization. -/
theorem monic_normalized_mul_prod_eval₂_Q {p : S[X]} (hp : p.Monic) :
    (C (∏ r ∈ s.attach, f ((P.t (a r) (b r) (hne r r.property))⁻¹ : kˣ)) *
      (p * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))).Monic := by
  classical
  have h := hp.mul (monic_prod_of_monic s.attach
    (fun r => C (f ((P.t (a r) (b r) (hne r r.property))⁻¹ : kˣ)) *
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))
    (fun r _ => P.monic_normalized_Q (hne r r.property) f (v r)))
  simp only [Finset.prod_mul_distrib, ← map_prod] at h
  rw [Finset.prod_attach s (fun r =>
    MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r)))] at h
  simpa only [← map_prod, mul_left_comm] using h

/-- Multiplication by a finite product whose indexed colour pairs are distinct preserves
regularity of any regular prefix, including over rings with zero divisors. -/
theorem isRegular_mul_prod_eval₂_Q {p : S[X]} (hp : IsRegular p) :
    IsRegular (p * ∏ r ∈ s,
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))) :=
  hp.mul (IsRegular.prod (fun r hr => P.isRegular_eval₂_Q (hne r hr) f (v r)))

private theorem prod_leadingCoeff_eval₂_Q_ne_zero [Nontrivial S] :
    (∏ r ∈ s, (MvPolynomial.eval₂ (C.comp f) ![X, C (v r)]
      (P.Q (a r) (b r))).leadingCoeff) ≠ 0 := by
  classical
  apply IsUnit.ne_zero
  exact IsUnit.prod_iff.mpr fun r hr =>
    P.isUnit_leadingCoeff_eval₂_Q (hne r hr) f (v r)

/-- A finite parameter product whose indexed colour pairs are distinct has leading coefficient
equal to the product of the prescribed leading units. -/
@[simp]
theorem leadingCoeff_prod_eval₂_Q :
    (∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff =
      ∏ r ∈ s.attach, f (P.t (a r) (b r) (hne r r.property)) := by
  classical
  nontriviality S
  rw [leadingCoeff_prod' _ _ (P.prod_leadingCoeff_eval₂_Q_ne_zero s a b hne f v)]
  rw [← Finset.prod_attach s (fun r =>
    (MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).leadingCoeff)]
  exact Finset.prod_congr rfl fun r _ => P.leadingCoeff_eval₂_Q (hne r r.property) f (v r)

/-- A finite parameter product whose indexed colour pairs are distinct has unit leading
coefficient after arbitrary specialization. -/
theorem isUnit_leadingCoeff_prod_eval₂_Q :
    IsUnit (∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)]
      (P.Q (a r) (b r))).leadingCoeff := by
  classical
  rw [P.leadingCoeff_prod_eval₂_Q s a b hne f v]
  exact IsUnit.prod_iff.mpr fun r _ => (P.t (a r) (b r) (hne r r.property)).isUnit.map f

/-- A monic prefix preserves unit leading coefficient for a finite parameter product
whose indexed colour pairs are distinct. -/
theorem isUnit_leadingCoeff_mul_prod_eval₂_Q {p : S[X]} (hp : p.Monic) :
    IsUnit (p * ∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)]
      (P.Q (a r) (b r))).leadingCoeff := by
  rw [leadingCoeff_monic_mul hp]
  exact P.isUnit_leadingCoeff_prod_eval₂_Q s a b hne f v

/-- Over a nontrivial target ring, the natural degree of a finite parameter product is
the sum of the first-variable degrees of its factors, provided every indexed colour pair
is distinct. -/
@[simp]
theorem natDegree_prod_eval₂_Q [Nontrivial S] :
    (∏ r ∈ s, MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q (a r) (b r))).natDegree =
      ∑ r ∈ s, edgeDegree A (a r) (b r) := by
  rw [natDegree_prod' _ _ (P.prod_leadingCoeff_eval₂_Q_ne_zero s a b hne f v)]
  simp only [P.natDegree_eval₂_Q]

end TauCeti.KLR.Parameters
