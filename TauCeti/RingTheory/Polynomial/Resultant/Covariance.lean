/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.BigOperators.Fin

/-!
# Covariance of the binary-form discriminant

For a product of linear forms, the fixed-degree discriminant is the product of the squared
two-by-two determinants of the coefficient rows. Each determinant acquires a factor of
`det M` under homogeneous substitution by `M`. Specialization of universal coefficients
gives the covariance law over any commutative ring, including for singular matrices and
when either the original or substituted form has roots at infinity. The pair-determinant
formula starts from the existing `Polynomial.discr_prod_X_sub_C`; the specialization argument
starts from `TauCeti.universalPoly`.

## References

* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser (1994), Chapter 12, §1.
-/

public section

open Finset Matrix

namespace Polynomial

variable {R : Type*} [CommRing R]

private theorem formDiscr_homogSubst_of_factorization (M : Matrix (Fin 2) (Fin 2) R)
    {n : ℕ} (s : R) (a b : Fin n → R) (p : R[X])
    (hp : p.homogenize n =
      MvPolynomial.C s * ∏ i, (MvPolynomial.C (a i) * MvPolynomial.X 0 +
        MvPolynomial.C (b i) * MvPolynomial.X 1))
    (hdeg : p.natDegree ≤ n) :
    (p.homogSubst n M).formDiscr n = M.det ^ (n * (n - 1)) * p.formDiscr n := by
  let a' (i : Fin n) := a i * M 0 0 + b i * M 1 0
  let b' (i : Fin n) := a i * M 0 1 + b i * M 1 1
  have hbase : p = C s * ∏ i, (C (a i) * X + C (b i)) := by
    simpa [hdeg] using congrArg (MvPolynomial.aeval ![(X : R[X]), 1]) hp
  have hsub : p.homogSubst n M = C s * ∏ i, (C (a' i) * X + C (b' i)) := by
    rw [homogSubst_eq_aeval, hp]
    simp only [map_mul, map_prod, MvPolynomial.aeval_C, C_eq_algebraMap, map_add,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [a', b', ← C_eq_algebraMap, map_add, map_mul]
    ring
  have hpair (i j : Fin n) :
      a' i * b' j - b' i * a' j = M.det * (a i * b j - b i * a j) := by
    simpa [a', b', Matrix.mul_fin_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, mul_comm] using
      Matrix.det_mul !![a i, b i; a j, b j] M
  have hweight : (∏ i : Fin n, ∏ _j ∈ Ioi i, M.det ^ 2) = M.det ^ (n * (n - 1)) := by
    simp only [pow_two]
    rw [Fin.prod_prod_Ioi_mul]
    simp [← pow_mul]
  have h1 := formDiscr_prod_linear a' b'
  have h2 := formDiscr_prod_linear a b
  rw [Fintype.card_fin] at h1 h2
  rw [hsub, formDiscr_C_mul, h1]
  conv_rhs => rw [hbase, formDiscr_C_mul, h2]
  simp only [hpair, mul_pow, prod_mul_distrib, hweight]
  ring

private theorem formDiscr_homogSubst_of_splits {K : Type*} [Field K]
    {n : ℕ} (p : K[X]) (hdeg : p.natDegree = n) (hs : p.Splits)
    (M : Matrix (Fin 2) (Fin 2) K) :
    (p.homogSubst n M).formDiscr n = M.det ^ (n * (n - 1)) * p.formDiscr n := by
  classical
  have hroots := hs.natDegree_eq_card_roots.symm
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits
    (R := K) (L := K) (f := p) (ι := Fin n) (by simpa using hdeg)).2 (by simpa using hs)
  have hr' : p.roots = (univ : Finset (Fin n)).val.map r := by
    simpa using isRootEnumeration_iff.mp hr
  apply formDiscr_homogSubst_of_factorization M p.leadingCoeff (fun _ ↦ 1) (-r) p ?_ hdeg.le
  rw [homogenize_eq_C_mul_X_pow_mul_prod hdeg.le hroots, hdeg, Nat.sub_self, pow_zero, mul_one,
    hr', Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  simp [sub_eq_add_neg]

open TauCeti in
private theorem formDiscr_homogSubst_universal (n : ℕ) :
    let U := MvPolynomial (Fin 2 × Fin 2) (MvPolynomial (Fin (n + 1)) ℤ)
    let p : U[X] := (universalPoly n).map MvPolynomial.C
    let M : Matrix (Fin 2) (Fin 2) U := fun i j ↦ MvPolynomial.X (i, j)
    (p.homogSubst n M).formDiscr n = M.det ^ (n * (n - 1)) * p.formDiscr n := by
  intro U p M
  let F := FractionRing U
  let K := AlgebraicClosure F
  let ι : U →+* K := (algebraMap F K).comp (algebraMap U F)
  have hι : Function.Injective ι :=
    (algebraMap F K).injective.comp (IsFractionRing.injective U F)
  have hdeg : (p.map ι).natDegree = n := by
    rw [natDegree_map_eq_of_injective hι]
    exact (natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) _).trans
      (natDegree_universalPoly n)
  apply hι
  simpa only [← formDiscr_map, map_homogSubst, map_mul, map_pow, RingHom.map_det,
    RingHom.mapMatrix_apply] using
    formDiscr_homogSubst_of_splits _ hdeg (IsAlgClosed.splits _) (M.map ι)

open TauCeti in
/-- Homogeneous substitution multiplies the fixed-degree binary discriminant by the
`n * (n - 1)` power of the determinant. The formula holds for every matrix over a commutative
ring, even if the substitution changes the affine degree. Only the first `n + 1` coefficients
of the input polynomial enter either side. -/
theorem formDiscr_homogSubst (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst n M).formDiscr n = M.det ^ (n * (n - 1)) * p.formDiscr n := by
  let U := MvPolynomial (Fin 2 × Fin 2) (MvPolynomial (Fin (n + 1)) ℤ)
  let A : Matrix (Fin 2) (Fin 2) U := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let g : MvPolynomial (Fin (n + 1)) ℤ →+* R :=
    (MvPolynomial.aeval (fun i : Fin (n + 1) ↦ p.coeff i)).toRingHom
  let φ : U →+* R := MvPolynomial.eval₂Hom g (Function.uncurry M)
  let P : U[X] := (universalPoly n).map MvPolynomial.C
  have hcoeff (i : ℕ) (hi : i ≤ n) : (P.map φ).coeff i = p.coeff i := by
    simp only [P, Polynomial.map_map]
    rw [MvPolynomial.eval₂Hom_comp_C]
    exact coeff_map_universalPoly p hi
  have hsub : (P.map φ).homogSubst n M = p.homogSubst n M := homogSubst_congr hcoeff M
  have hM : A.map φ = M := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, φ]
    simpa only [Function.uncurry] using
      MvPolynomial.eval₂Hom_X' g (Function.uncurry M) (i, j)
  have h : φ ((P.homogSubst n A).formDiscr n) =
      φ (A.det ^ (n * (n - 1)) * P.formDiscr n) :=
    congrArg φ (formDiscr_homogSubst_universal n)
  simpa only [← formDiscr_map, map_homogSubst, hsub, formDiscr_congr hcoeff, map_mul, map_pow,
    RingHom.map_det, RingHom.mapMatrix_apply, hM] using h

open TauCeti in
/-- **Invariance under inversion.** Reflecting at the formal degree preserves the binary-form
discriminant, with no condition on the affine degree. This is covariance for the swap matrix. -/
@[simp]
theorem formDiscr_reflect (n : ℕ) (G : R[X]) : (G.reflect n).formDiscr n = G.formDiscr n := by
  let q := (universalPoly n).map
    (MvPolynomial.aeval fun i : Fin (n + 1) ↦ G.coeff i).toRingHom
  have hcoeff (i : ℕ) (hi : i ≤ n) : q.coeff i = G.coeff i := coeff_map_universalPoly G hi
  have hdeg : q.natDegree ≤ n := by
    exact natDegree_map_le.trans (natDegree_universalPoly n).le
  have hsub : q.homogSubst n !![0, 1; 1, 0] = q.reflect n := by
    rw [homogSubst_eq_aeval]
    simpa [aeval_homogenize_X_one _ (natDegree_reflect_le.trans (max_le le_rfl hdeg))] using
      (aeval_homogenize_reflect q n (X : R[X]) 1).symm
  calc
    (G.reflect n).formDiscr n = (q.reflect n).formDiscr n := by
      apply formDiscr_congr
      intro i hi
      rw [coeff_reflect, coeff_reflect, revAt_le hi]
      exact (hcoeff (n - i) (Nat.sub_le _ _)).symm
    _ = q.formDiscr n := by
      have h := formDiscr_homogSubst q n !![0, 1; 1, 0]
      rw [hsub] at h
      simpa [Matrix.det_fin_two, (Nat.even_mul_pred_self n).neg_one_pow] using h
    _ = G.formDiscr n := formDiscr_congr hcoeff

end Polynomial
