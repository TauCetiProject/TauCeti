/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.RingTheory.MvPolynomial.FrobeniusTopCoefficient
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The determinant transfer in positive characteristic

Let `R` be a commutative ring, let `p` be a prime and let `q = p ^ r`. This file constructs a linear
map from the polynomials in the entries of an `n × n` matrix to square matrices over `R`. In
characteristic `p` it turns the weight `det ^ (q - 1)` of a polynomial under left multiplication
into a similarity of matrices.

The matrix of a polynomial `F` describes the following operator on the polynomials modulo the `q`-th
powers of the matrix entries: multiply by `F`, move each column one step to the right, and take the
coefficient of the top monomial in the last column. The last step supplies the determinant weight,
by `MvPolynomial.coeff_linearSubst_eq_det_pow_mul`. The operator of `det ^ (q - 1)` fixes the
monomial whose exponents are `q - 1` strictly above the diagonal and `0` elsewhere.

These properties are the linear-algebra input for the geometric reductivity of the general linear
group in characteristic `p`.

## Main definitions

* `MvPolynomial.detTransfer`: the linear map.

## Main results

* `MvPolynomial.det_one_sub_detTransfer_det_pow`: the value at `det ^ (q - 1)` has eigenvalue one.
* `MvPolynomial.exists_detTransfer_mul_eq`: equivariance under left multiplication.
* `MvPolynomial.detTransfer_map`: compatibility with ring homomorphisms.

## References

* E. Formanek and C. Procesi, *Mumford's conjecture for the general linear group*, Advances in
  Mathematics 19 (1976).
-/

public section

open Matrix Kronecker

namespace MvPolynomial

section Box

variable {σ R : Type*} [Finite σ] [CommRing R] {q : ℕ}

/-- The exponent vector of a function with values less than `q`. -/
private noncomputable abbrev expo (d : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a ↦ (d a : ℕ)

/-- The matrix of a linear operator on the monomials with all exponents less than `q`, linear in the
operator. -/
private noncomputable def boxMatrix :
    (MvPolynomial σ R →ₗ[R] MvPolynomial σ R) →ₗ[R] Matrix (σ → Fin q) (σ → Fin q) R :=
  (Matrix.ofLinearEquiv R).toLinearMap ∘ₗ LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    lcoeff R (expo i) ∘ₗ LinearMap.applyₗ (monomial (expo j) 1)

/-- The entries of `boxMatrix L` are the coefficients of `L` on the box monomials. -/
private theorem boxMatrix_apply (L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (i j : σ → Fin q) :
    boxMatrix L i j = (L (monomial (expo j) 1)).coeff (expo i) :=
  (rfl)

private theorem expo_injective : Function.Injective (expo (σ := σ) (q := q)) := fun _ _ h ↦
  _root_.funext fun i ↦ Fin.ext (DFunLike.congr_fun h i)

variable [Fintype σ] [DecidableEq σ]

/-- On operators that preserve the ideal of `q`-th powers, `boxMatrix` computes box coefficients. -/
private theorem sum_boxMatrix_mul_coeff {L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q))
    (a : σ → Fin q) (P : MvPolynomial σ R) :
    ∑ b, boxMatrix L a b * P.coeff (expo b) = (L P).coeff (expo a) := by
  have hP : P - ∑ b : σ → Fin q, P.coeff (expo b) • monomial (expo b) (1 : R) ∈
      Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q) := by
    refine (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mpr fun d hd ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : σ → Fin q, expo c = d := ⟨fun i ↦ ⟨d i, hd i⟩, Finsupp.ext fun _ ↦ rfl⟩
    simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_sum_monomial_of_injOn expo_injective.injOn (Finset.mem_univ c), sub_self]
  have h := (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp (hL _ hP) (expo a)
    fun i ↦ (a i).isLt
  rw [map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at h
  rw [h, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [boxMatrix_apply, map_smul, smul_eq_C_mul, coeff_C_mul, mul_comm]

private theorem boxMatrix_mul {L M : MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q)) :
    boxMatrix (q := q) L * boxMatrix M = boxMatrix (L ∘ₗ M) := by
  ext a b
  exact sum_boxMatrix_mul_coeff hL a _

end Box

section Transfer

variable {n : ℕ} {R : Type*} [CommRing R] (p r : ℕ)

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

/-- Multiply by `F`, shift the columns, and take the top coefficient in the last column. -/
private noncomputable def transfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      MvPolynomial (Fin n × Fin n) R →ₗ[R] MvPolynomial (Fin n × Fin n) R :=
  (LinearMap.mul R _).compr₂
    ((lcoeff (MvPolynomial (Fin n × Fin n) R)
      (Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ r - 1)).restrictScalars R ∘ₗ shift.toLinearMap)

/-- The value of `transfer` on two polynomials. -/
private theorem transfer_apply (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer p r F P =
      (shift (F * P)).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ r - 1) :=
  (rfl)

/-- **The determinant transfer**: a linear map from the polynomials in the entries of an `n × n`
matrix to the square matrices on the monomials with all exponents less than `p ^ r`. It is
equivariant up to the weight `det ^ (p ^ r - 1)`, and its value at the determinant power
`det ^ (p ^ r - 1)` has eigenvalue one. -/
noncomputable def detTransfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      Matrix (Fin n × Fin n → Fin (p ^ r)) (Fin n × Fin n → Fin (p ^ r)) R :=
  boxMatrix ∘ₗ transfer p r

/-- `detTransfer F` is the matrix of `transfer F` on the box monomials. -/
private theorem detTransfer_apply (F : MvPolynomial (Fin n × Fin n) R) :
    detTransfer p r F = boxMatrix (transfer p r F) :=
  (rfl)

variable {p r} [Fact p.Prime]

private theorem transfer_mem (F : MvPolynomial (Fin n × Fin n) R) :
    ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ p ^ r),
      transfer p r F P ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ p ^ r) := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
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

variable [CharP R p]

/-- Left multiplication of the generic matrix by `g`, on polynomials in the entries. -/
private noncomputable abbrev leftSubst (g : Matrix (Fin n) (Fin n) R) :=
  linearSubst (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))

omit [Fact p.Prime] [CharP R p] in
private theorem leftSubst_X (g : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leftSubst g (X (i, j)) = ∑ l, C (g i l) * X (l, j) := by
  have h := TauCeti.polynomialAction_blockDiagonal_X (fun _ : Fin n ↦ gᵀ) i j
  rw [TauCeti.polynomialAction_eq_linearSubst_transpose, Matrix.blockDiagonal_transpose] at h
  rw [leftSubst, Matrix.kronecker_one]
  simpa only [Matrix.transpose_transpose, Matrix.transpose_apply] using h

omit [Fact p.Prime] [CharP R p] in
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

private theorem transfer_leftSubst (g : Matrix (Fin n) (Fin n) R)
    (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer p r (leftSubst g F) (leftSubst g P) =
      C (g.det ^ (p ^ r - 1)) * leftSubst g (transfer p r F P) := by
  rw [transfer_apply, transfer_apply, ← map_mul, shift_leftSubst,
    coeff_linearSubst_eq_det_pow_mul, coeff_map, map_pow, RingHom.map_det,
    RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

end Transfer

section Fixed

variable {n : ℕ} {R : Type*} [CommRing R] {p r : ℕ}

/-- The staircase exponents: `p ^ r - 1` strictly above the diagonal and `0` elsewhere. -/
private def stair (n : ℕ) {q : ℕ} (hq : 0 < q) (a : Fin n × Fin n) : Fin q :=
  if a.1 < a.2 then ⟨q - 1, Nat.sub_lt hq one_pos⟩ else ⟨0, hq⟩

private theorem monomial_stair {q : ℕ} (hq : 0 < q) :
    (monomial (expo (stair n hq)) 1 : MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i < j then X (i, j) ^ (q - 1) else 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type,
    Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i < j <;> simp [stair, h]

private theorem diagonal_mul_stair {q : ℕ} (hq : 0 < q) :
    ((∏ i : Fin n, X (i, i)) ^ (q - 1) * monomial (expo (stair n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i ≤ j then X (i, j) ^ (q - 1) else 1 := by
  rw [monomial_stair, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- `show` only types the auxiliary equation that writes the diagonal factor as a product over `i`.
  rw [← show (∏ i : Fin n, if i = j then (X (i, j) : MvPolynomial _ R) ^ (q - 1) else 1) =
    X (j, j) ^ (q - 1) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h.ne, h, h.le]
  · simp [h]
  · simp [h.ne', h.not_ge, h.not_gt]

/-- The shift moves the staircase with its diagonal to the staircase, times the top monomial in the
new variables. -/
private theorem shift_diagonal_mul_stair (hq : 0 < p ^ r) :
    shift ((∏ i : Fin n, X (i, i)) ^ (p ^ r - 1) * monomial (expo (stair n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      C (monomial (expo (stair n hq)) 1) *
        monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ r - 1) 1 := by
  have htop : (monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ r - 1) 1 :
      MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) =
      ∏ i, X i ^ (p ^ r - 1) :=
    (TauCeti.prod_X_pow_eq_monomial_equivFunOnFinite_symm _).symm.trans
      (Finset.prod_pow _ _ _).symm
  rw [diagonal_mul_stair, monomial_stair, htop]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.prod_univ_castSucc, map_mul, Fin.prod_univ_succ (fun j : Fin (m + 1) ↦
      ∏ i, if i < j then (X (i, j) : MvPolynomial _ R) ^ (p ^ r - 1) else 1)]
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
private theorem det_sub_diagonal_mul_stair_mem {q : ℕ} (hq : 0 < q) :
    ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1) - (∏ i : Fin n, X (i, i)) ^ (q - 1)) *
      monomial (expo (stair n hq)) 1 ∈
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

variable [Fact p.Prime]

/-- The transfer of the determinant power fixes the staircase modulo `p ^ r`-th powers. -/
private theorem transfer_det_stair (hq : 0 < p ^ r) (a : Fin n × Fin n → Fin (p ^ r)) :
    (transfer p r ((mvPolynomialX (Fin n) (Fin n) R).det ^ (p ^ r - 1))
      (monomial (expo (stair n hq)) 1)).coeff (expo a) =
      (monomial (expo (stair n hq)) (1 : R)).coeff (expo a) := by
  have h := (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp
    (transfer_mem (p := p) (r := r) 1 _
    (det_sub_diagonal_mul_stair_mem (n := n) (R := R) hq)) (expo a) fun i ↦ (a i).isLt
  have he (F P : MvPolynomial (Fin n × Fin n) R) :
      transfer p r 1 (F * P) = transfer p r F P := by
    rw [transfer_apply, transfer_apply, one_mul]
  rw [sub_mul, map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, he, he] at h
  rw [h, transfer_apply, shift_diagonal_mul_stair, coeff_C_mul, coeff_monomial,
    ite_eq_left rfl, mul_one]

/-- **The determinant transfer of the determinant power has eigenvalue one.** -/
theorem det_one_sub_detTransfer_det_pow :
    (1 - detTransfer p r ((mvPolynomialX (Fin n) (Fin n) R).det ^ (p ^ r - 1))).det = 0 := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  refine det_eq_zero_of_column_eq_zero (stair n hq) fun a ↦ ?_
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply, detTransfer_apply, boxMatrix_apply]
  refine Eq.trans ?_ (transfer_det_stair hq a).symm
  rw [coeff_monomial]
  exact if_congr ⟨fun h ↦ h ▸ rfl, fun h ↦ expo_injective h⟩ rfl rfl

/-- **The determinant transfer is equivariant.** If left multiplication by an invertible matrix `g`
takes `F` to `det g ^ (p ^ r - 1)` times `H`, then the transfers of `F` and `H` are similar, by a
matrix that depends only on `g`. -/
theorem exists_detTransfer_mul_eq [CharP R p] (g : GL (Fin n) R) :
    ∃ U : (Matrix (Fin n × Fin n → Fin (p ^ r)) (Fin n × Fin n → Fin (p ^ r)) R)ˣ,
      ∀ F H : MvPolynomial (Fin n × Fin n) R,
        linearSubst (g.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) F =
          C (g.val.det ^ (p ^ r - 1)) * H →
        detTransfer p r H * U.val = U.val * detTransfer p r F := by
  have hs (g : Matrix (Fin n) (Fin n) R) {P : MvPolynomial (Fin n × Fin n) R} :=
    linearSubst_mem_ideal_span_range_X_pow p r (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) (P := P)
  have hinv {g h : Matrix (Fin n) (Fin n) R} (hgh : g * h = 1) :
      boxMatrix (q := p ^ r) (leftSubst h).toLinearMap * boxMatrix (leftSubst g).toLinearMap =
        1 := by
    rw [boxMatrix_mul fun P hP ↦ hs h hP]
    ext a b
    rw [boxMatrix_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, ← linearSubst_mul_apply, ← mul_kronecker_mul, hgh,
      one_mul, one_kronecker_one,
      linearSubst_one, AlgHom.id_apply, coeff_monomial, Matrix.one_apply]
    exact if_congr ⟨fun h ↦ expo_injective h, fun h ↦ h ▸ rfl⟩ rfl rfl
  refine ⟨⟨boxMatrix (leftSubst g.val).toLinearMap, boxMatrix (leftSubst g.inv).toLinearMap,
    hinv g.inv_val, hinv g.val_inv⟩, fun F H he ↦ ?_⟩
  have hu : IsUnit (C (g.val.det ^ (p ^ r - 1)) : MvPolynomial (Fin n × Fin n) R) :=
    (((isUnit_iff_isUnit_det _).mp g.isUnit).pow _).map C
  rw [detTransfer_apply, detTransfer_apply, boxMatrix_mul (transfer_mem H),
    boxMatrix_mul fun P hP ↦ hs g.val hP]
  congr 1
  refine LinearMap.ext fun P ↦ hu.mul_left_cancel ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, ← transfer_leftSubst, he, ← smul_eq_C_mul, ← smul_eq_C_mul,
    map_smul, LinearMap.smul_apply]

omit [Fact p.Prime] in
/-- The determinant transfer commutes with ring homomorphisms. -/
theorem detTransfer_map {S : Type*} [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin n × Fin n) R) :
    detTransfer p r (map f F) = (detTransfer p r F).map f := by
  have h (P : MvPolynomial (Fin n × Fin n) R) : shift (map f P) = map (map f) (shift P) := by
    have hf : (algebraMap S (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) S))).comp f =
        (map (map f)).comp
          (algebraMap R (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R))) :=
      RingHom.ext fun x ↦ by
        simp only [RingHom.comp_apply, MvPolynomial.algebraMap_apply, algebraMap_eq, map_C]
    rw [shift, shift, map_aeval_eq_aeval_map f (map (map f)) hf]
    congr 2
    refine _root_.funext fun a ↦ ?_
    split_ifs <;> simp
  ext a b
  rw [Matrix.map_apply, detTransfer_apply, detTransfer_apply, boxMatrix_apply, boxMatrix_apply,
    transfer_apply, transfer_apply, ← coeff_map, ← coeff_map, ← h, map_mul (MvPolynomial.map f),
    map_monomial, f.map_one]

end Fixed

end MvPolynomial
