/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.Quotient.Truncated
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.RingTheory.MvPolynomial.FrobeniusTopCoefficient
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The determinant transfer in positive characteristic

Let `R` be a commutative ring and let `q` be a natural number. This file constructs a linear map
from the polynomials in the entries of an `n × n` matrix to square matrices over `R`. If `R` has
prime characteristic `p` and `q = p ^ r`, it turns the weight `det ^ (q - 1)` of a polynomial under
left multiplication into a similarity of matrices.

The matrix of a polynomial `F` describes the following operator on the polynomials modulo the `q`-th
powers of the matrix entries: multiply by `F`, move each column one step to the right, and take the
coefficient of the top monomial in the last column. The last step supplies the determinant weight,
by `MvPolynomial.coeff_linearSubst_eq_det_pow_mul`. For `0 < q` the operator of `det ^ (q - 1)`
fixes the monomial whose exponents are `q - 1` strictly above the diagonal and `0` elsewhere.

These properties are the linear-algebra input for the geometric reductivity of the general linear
group in characteristic `p`.

## Main definitions

* `MvPolynomial.detTransfer`: the linear map.

## Main results

* `MvPolynomial.detTransfer_apply`: the entries as coefficients.
* `MvPolynomial.det_one_sub_detTransfer_det_pow`: for `0 < q`, the determinant of `1 - M` is zero,
  where `M` is the value at `det ^ (q - 1)`.
* `Matrix.GeneralLinearGroup.exists_detTransfer_mul_eq`: equivariance under left multiplication in
  prime characteristic `p`, for `q = p ^ r`.
* `MvPolynomial.detTransfer_map`: compatibility with homomorphisms of semirings.

## References

* E. Formanek and C. Procesi, *Mumford's conjecture for the general linear group*, Advances in
  Mathematics 19 (1976).
-/

public section

open Matrix Kronecker TauCeti.MvPolynomial

namespace MvPolynomial

section Transfer

variable {n : ℕ} {R : Type*}

section Semiring

variable [CommSemiring R] (q : ℕ)

/-- Move each column of the generic matrix one step to the right. The last column becomes a column
of new variables. -/
private noncomputable def shift :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  aeval fun a ↦ if h : a.2.val + 1 < n then C (X (a.1, ⟨a.2.val + 1, h⟩)) else X a.1

/-- The value of `shift` on a variable. -/
private theorem shift_X (a : Fin n × Fin n) :
    shift (X a : MvPolynomial (Fin n × Fin n) R) =
      if h : a.2.val + 1 < n then C (X (a.1, ⟨a.2.val + 1, h⟩)) else X a.1 :=
  aeval_X _ _

private theorem shift_C (x : R) : shift (C x : MvPolynomial (Fin n × Fin n) R) = C (C x) :=
  algHom_C _ _

private theorem shift_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (Fin n × Fin n) R) : shift (map f P) = map (map f) (shift P) := by
  have hf : (algebraMap S (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) S))).comp f =
      (map (map f)).comp
        (algebraMap R (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R))) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_apply, algebraMap_eq, map_C]
  rw [shift, shift, map_aeval_eq_aeval_map f (map (map f)) hf]
  congr 2
  refine _root_.funext fun a ↦ ?_
  split_ifs <;> simp

/-- Multiply by `F`, shift the columns, and take the top coefficient in the last column. -/
private noncomputable def transfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      MvPolynomial (Fin n × Fin n) R →ₗ[R] MvPolynomial (Fin n × Fin n) R :=
  (LinearMap.mul R _).compr₂
    ((lcoeff (MvPolynomial (Fin n × Fin n) R)
      (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1)).restrictScalars R ∘ₗ shift.toLinearMap)

/-- The value of `transfer` on two polynomials. -/
private theorem transfer_apply (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer q F P = (shift (F * P)).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) :=
  (rfl)

/-- **The determinant transfer**: a linear map from the polynomials in the entries of an `n × n`
matrix to the square matrices on the monomials with all exponents less than `q`. For `0 < q` and its
value `M` at the determinant power `det ^ (q - 1)`, the determinant of `1 - M` is zero. In prime
characteristic `p` and for `q = p ^ r` it is equivariant up to the weight `det ^ (q - 1)`. -/
noncomputable def detTransfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      Matrix (Fin n × Fin n → Fin q) (Fin n × Fin n → Fin q) R :=
  truncatedMatrix ∘ₗ transfer q

/-- `detTransfer q F` is the matrix of `transfer q F`. -/
private theorem detTransfer_eq (F : MvPolynomial (Fin n × Fin n) R) :
    detTransfer q F = truncatedMatrix (transfer q F) :=
  (rfl)

/-- The entry of `detTransfer q F` at `a` and `b`: multiply `F` by the monomial with exponents `b`,
replace the variables of each column by those of the next column, and those of the last column
by new variables, and take the coefficient of the monomial in the new variables with all exponents
`q - 1`. The entry is the coefficient of this polynomial at the exponents `a`. -/
theorem detTransfer_apply (F : MvPolynomial (Fin n × Fin n) R) (a b : Fin n × Fin n → Fin q) :
    detTransfer q F a b =
      ((aeval (fun c : Fin n × Fin n ↦
          if h : c.2.val + 1 < n then C (X (c.1, ⟨c.2.val + 1, h⟩)) else X c.1)
        (F * monomial (truncatedExponent _ q b) 1) :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1)).coeff (truncatedExponent _ q a) := by
  rw [detTransfer_eq, truncatedMatrix_apply, transfer_apply, shift]

/-- The determinant transfer commutes with homomorphisms of semirings. -/
theorem detTransfer_map {S : Type*} [CommSemiring S] (F : MvPolynomial (Fin n × Fin n) R)
    (f : R →+* S) : detTransfer q (map f F) = (detTransfer q F).map f := by
  ext a b
  simp only [Matrix.map_apply, detTransfer_eq, truncatedMatrix_apply, transfer_apply]
  have h : map f F * monomial (truncatedExponent _ q b) 1 =
      map f (F * monomial (truncatedExponent _ q b) 1) := by simp
  rw [h, shift_map, coeff_map, coeff_map]

end Semiring

variable [CommRing R] {q : ℕ}

private theorem transfer_mem (hq : 0 < q) (F : MvPolynomial (Fin n × Fin n) R) :
    ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q),
      transfer q F P ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q) := by
  intro P hP
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hP
  rw [map_sum]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  rw [transfer_apply, ← mul_assoc, mul_comm, map_mul, map_pow, shift_X]
  split_ifs with h
  · rw [← map_pow, coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · rw [(mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a.1, rfl⟩)) _
      fun _ ↦ Nat.sub_lt hq one_pos]
    exact zero_mem _

/-- Left multiplication of the generic matrix by `g`, on polynomials in the entries. -/
private noncomputable abbrev leftSubst (g : Matrix (Fin n) (Fin n) R) :=
  linearSubst (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))

private theorem leftSubst_X (g : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leftSubst g (X (i, j)) = ∑ l, C (g i l) * X (l, j) := by
  have h := TauCeti.polynomialAction_blockDiagonal_X (fun _ : Fin n ↦ gᵀ) i j
  rw [TauCeti.polynomialAction_eq_linearSubst_transpose, Matrix.blockDiagonal_transpose] at h
  rw [leftSubst, Matrix.kronecker_one]
  simpa only [Matrix.transpose_transpose, Matrix.transpose_apply] using h

private theorem shift_leftSubst (g : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n × Fin n) R) :
    shift (leftSubst g P) =
      linearSubst (g.map C) (map (leftSubst g).toRingHom (shift P)) := by
  have key : (shift.toRingHom.comp (leftSubst g).toRingHom :
        MvPolynomial (Fin n × Fin n) R →+* _) =
      (linearSubst (g.map C)).toRingHom.comp
        ((map (leftSubst g).toRingHom).comp shift.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun ⟨i, j⟩ ↦ ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe]
      rw [algHom_C (leftSubst g), algebraMap_eq, shift_C, map_C, algHom_C]
      exact congrArg C (algHom_C (leftSubst g) a).symm
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe]
      rw [leftSubst_X, map_sum, shift_X]
      by_cases hj : j.val + 1 < n
      · simp only [dite_eq_left hj, map_C, algHom_C, MvPolynomial.algebraMap_apply,
          RingHom.coe_coe, leftSubst_X, map_sum, map_mul, shift_X, Algebra.algebraMap_self_apply]
      · simp only [dite_eq_right hj, map_X, linearSubst_X, map_mul, shift_X, shift_C,
          Matrix.map_apply]
  exact DFunLike.congr_fun key P

private theorem transfer_leftSubst (p r : ℕ) [Fact p.Prime] [CharP R p]
    (g : Matrix (Fin n) (Fin n) R) (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer (p ^ r) (leftSubst g F) (leftSubst g P) =
      C (g.det ^ (p ^ r - 1)) * leftSubst g (transfer (p ^ r) F P) := by
  have hdet : (g.map C).det = (C g.det : MvPolynomial (Fin n × Fin n) R) :=
    (RingHom.map_det C g).symm
  simp only [transfer_apply]
  rw [← map_mul, shift_leftSubst, coeff_linearSubst_eq_det_pow_mul, coeff_map, hdet, map_pow]
  rfl

end Transfer

section Fixed

variable {n : ℕ} {R : Type*} [CommRing R] {q : ℕ}

/-- The staircase exponents: `q - 1` strictly above the diagonal and `0` elsewhere. -/
private def stair (n : ℕ) (hq : 0 < q) (a : Fin n × Fin n) : Fin q :=
  if a.1 < a.2 then ⟨q - 1, Nat.sub_lt hq one_pos⟩ else ⟨0, hq⟩

private theorem monomial_stair (hq : 0 < q) :
    (monomial (truncatedExponent _ _ (stair n hq)) 1 : MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i < j then X (i, j) ^ (q - 1) else 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type,
    Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i < j <;> simp [stair, h]

private theorem diagonal_mul_stair (hq : 0 < q) :
    ((∏ i : Fin n, X (i, i)) ^ (q - 1) * monomial (truncatedExponent _ _ (stair n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i ≤ j then X (i, j) ^ (q - 1) else 1 := by
  rw [monomial_stair, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter, ← Finset.prod_filter, Finset.filter_gt_eq_Iio, Finset.filter_ge_eq_Iic]
  exact Finset.mul_prod_Iio_eq_prod_Iic (f := fun i ↦ X (i, j) ^ (q - 1)) j

/-- The shift moves the staircase with its diagonal to the staircase, times the top monomial in the
new variables. -/
private theorem shift_diagonal_mul_stair (hq : 0 < q) :
    shift ((∏ i : Fin n, X (i, i)) ^ (q - 1) * monomial (truncatedExponent _ _ (stair n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      C (monomial (truncatedExponent _ _ (stair n hq)) 1) *
        monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) 1 := by
  have htop : (monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) 1 :
      MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) =
      ∏ i, X i ^ (q - 1) :=
    (TauCeti.prod_X_pow_eq_monomial_equivFunOnFinite_symm _).symm.trans
      (Finset.prod_pow _ _ _).symm
  rw [diagonal_mul_stair, monomial_stair, htop]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.prod_univ_castSucc, map_mul, Fin.prod_univ_succ (fun j : Fin (m + 1) ↦
      ∏ i, if i < j then (X (i, j) : MvPolynomial _ R) ^ (q - 1) else 1)]
    simp only [Fin.not_lt_zero, ite_false, Finset.prod_const_one, one_mul]
    congr 1
    · rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.le_castSucc_iff]
      split
      · simp [shift, j.isLt, Fin.succ]
      · simp
    · rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (Fin.le_last _), map_pow, shift_X, dite_eq_right (by simp)]

/-- The determinant power and the power of the diagonal product agree on the staircase, modulo the
`q`-th powers of the entries. -/
private theorem det_sub_diagonal_mul_stair_mem (hq : 0 < q) :
    ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1) - (∏ i : Fin n, X (i, i)) ^ (q - 1)) *
      monomial (truncatedExponent _ _ (stair n hq)) 1 ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q) := by
  obtain ⟨Q, hQ⟩ := sub_dvd_pow_sub_pow (mvPolynomialX (Fin n) (Fin n) R).det
    (∏ i : Fin n, X (i, i)) (q - 1)
  have hsum : (mvPolynomialX (Fin n) (Fin n) R).det - ∏ i : Fin n, X (i, i) =
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ((↑(π.sign : ℤ) : MvPolynomial (Fin n × Fin n) R) * ∏ j, X (π j, j)) := by
    rw [sub_eq_iff_eq_add, Matrix.det_apply', ← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
    simp
  rw [hQ, hsum, Finset.sum_mul, Finset.sum_mul]
  refine Ideal.sum_mem _ fun π hπ ↦ ?_
  obtain ⟨j, hj⟩ :=
    Equiv.Perm.exists_apply_lt_of_ne_one (Finset.ne_of_mem_erase hπ)
  refine Ideal.mem_of_dvd _ ?_ (Ideal.subset_span ⟨(π j, j), rfl⟩)
  beta_reduce
  rw [← mul_pow_sub_one hq.ne' (X (π j, j) : MvPolynomial (Fin n × Fin n) R)]
  refine mul_dvd_mul (Dvd.dvd.mul_right (Dvd.dvd.mul_left
    (Finset.dvd_prod_of_mem (fun j ↦ X (π j, j)) (Finset.mem_univ j)) _) _) ?_
  rw [X_pow_eq_monomial, monomial_dvd_monomial]
  refine ⟨Or.inr (Finsupp.single_le_iff.mpr ?_), dvd_rfl⟩
  simp [stair, hj]

/-- The transfer of the determinant power fixes the staircase modulo `q`-th powers. -/
private theorem transfer_det_stair (hq : 0 < q) (a : Fin n × Fin n → Fin q) :
    (transfer q ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1))
      (monomial (truncatedExponent _ _ (stair n hq)) 1)).coeff (truncatedExponent _ _ a) =
      (monomial (truncatedExponent _ _ (stair n hq)) (1 : R)).coeff (truncatedExponent _ _ a) := by
  have h := (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp
    (transfer_mem hq 1 _ (det_sub_diagonal_mul_stair_mem (n := n) (R := R) hq))
    (truncatedExponent _ _ a) fun i ↦ (truncatedExponent_apply _ a i).trans_lt (a i).isLt
  have he (F P : MvPolynomial (Fin n × Fin n) R) : transfer q 1 (F * P) = transfer q F P := by
    simp only [transfer_apply, one_mul]
  rw [sub_mul, map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, he, he] at h
  rw [h, transfer_apply, shift_diagonal_mul_stair, coeff_C_mul, coeff_monomial,
    ite_eq_left rfl, mul_one]

/-- For `0 < q` let `M` be the determinant transfer of the determinant power `det ^ (q - 1)`. Then
the determinant of `1 - M` is zero, because `M` fixes a standard basis vector. -/
@[simp]
theorem det_one_sub_detTransfer_det_pow (hq : 0 < q) :
    (1 - detTransfer q ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1))).det = 0 := by
  refine det_eq_zero_of_column_eq_zero (stair n hq) fun a ↦ ?_
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply, detTransfer_eq, truncatedMatrix_apply]
  refine Eq.trans ?_ (transfer_det_stair hq a).symm
  rw [coeff_monomial]
  exact if_congr ⟨fun h ↦ h ▸ rfl, fun h ↦ (truncatedExponent _ _).injective h⟩ rfl rfl

end Fixed

section Equivariant

variable {n : ℕ} {R : Type*} [CommRing R] (p r : ℕ) [Fact p.Prime] [CharP R p]

private theorem leftSubst_mem (g : Matrix (Fin n) (Fin n) R) :
    ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ p ^ r),
      (leftSubst g).toLinearMap P ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ p ^ r) :=
  fun _ hP ↦ linearSubst_mem_ideal_span_range_X_pow p r _ hP

private theorem truncatedMatrix_leftSubst_mul {g h : Matrix (Fin n) (Fin n) R} (hgh : g * h = 1) :
    truncatedMatrix (q := p ^ r) (leftSubst h).toLinearMap *
      truncatedMatrix (leftSubst g).toLinearMap = 1 := by
  have e (P : MvPolynomial (Fin n × Fin n) R) : leftSubst h (leftSubst g P) = P := by
    rw [leftSubst, leftSubst, ← linearSubst_mul_apply, ← mul_kronecker_mul, hgh, one_mul,
      one_kronecker_one, linearSubst_one, AlgHom.id_apply]
  rw [truncatedMatrix_mul (leftSubst_mem p r h)]
  ext a b
  simp only [truncatedMatrix_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, e,
    coeff_monomial, Matrix.one_apply]
  exact if_congr (truncatedExponent _ _).injective.eq_iff rfl rfl

/-- **The determinant transfer is equivariant.** If left multiplication by an invertible matrix `g`
takes `F` to `det g ^ (p ^ r - 1)` times `H`, then the transfers of `F` and `H` are similar, by a
matrix that depends only on `g`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_detTransfer_mul_eq (g : GL (Fin n) R) :
    ∃ U : (Matrix (Fin n × Fin n → Fin (p ^ r)) (Fin n × Fin n → Fin (p ^ r)) R)ˣ,
      ∀ F H : MvPolynomial (Fin n × Fin n) R,
        linearSubst (g.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) F =
          C (g.val.det ^ (p ^ r - 1)) * H →
        detTransfer (p ^ r) H * U.val = U.val * detTransfer (p ^ r) F := by
  refine ⟨⟨truncatedMatrix (leftSubst g.val).toLinearMap,
    truncatedMatrix (leftSubst g.inv).toLinearMap,
    truncatedMatrix_leftSubst_mul p r g.inv_val, truncatedMatrix_leftSubst_mul p r g.val_inv⟩,
    fun F H he ↦ ?_⟩
  have hu : IsUnit (C (g.val.det ^ (p ^ r - 1)) : MvPolynomial (Fin n × Fin n) R) :=
    (((isUnit_iff_isUnit_det _).mp g.isUnit).pow _).map C
  simp only [detTransfer_eq]
  rw [truncatedMatrix_mul (transfer_mem (pow_pos (Fact.out : p.Prime).pos r) H),
    truncatedMatrix_mul (leftSubst_mem p r g.val)]
  congr 1
  refine LinearMap.ext fun P ↦ hu.mul_left_cancel ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← transfer_leftSubst, he]
  simp only [← smul_eq_C_mul, map_smul, LinearMap.smul_apply]

end Equivariant

end MvPolynomial
