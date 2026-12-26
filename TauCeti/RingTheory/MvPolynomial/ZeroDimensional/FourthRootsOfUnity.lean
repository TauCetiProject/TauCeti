/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.PowerBasis

/-!
# The zero-dimensional ideal `(x² − y, y² − 1)`

Over a field `k`, the ideal `I = (x² − y, y² − 1)` of `k[x, y]` (with `x = X 0`, `y = X 1`) is a
standard small example of a zero-dimensional ideal: its points are the `(ζ, ζ²)` with `ζ⁴ = 1`,
that is `(±1, 1)` and `(±i, −1)` over `ℂ`. This file computes the invariants of
`A = k[x, y] ⧸ I` that the general theory of zero-dimensional ideals describes, and checks them
against that theory: the number of points against the dimension of `A`, the eigenvalues of a
multiplication map against the values at the points, and the multiplicities of the points against
radicality.

Since `y ≡ x²` modulo `I`, the class of `x` generates `A`, and `A` is `k[T] ⧸ (T⁴ − 1)`
(`TauCeti.quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot`); so `A` has dimension `4`, with basis
`1, x, x², x³`, that is `1, x, y, xy`.

## Main results

* `TauCeti.finrank_quotient_span_X_sq_sub_X_X_sq_sub_one`: `A` has dimension `4`.
* `TauCeti.isGroebnerBasis_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.standardMonomials_span_X_sq_sub_X_X_sq_sub_one`: for every monomial order with
  `y < x²`, such as the lexicographic order with `x > y` and the graded reverse lexicographic
  order, the generators are a Gröbner basis of `I`, with leading monomials `x²` and `y²`, and the
  standard monomials are `1, y, x, xy`.
* `TauCeti.mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff`,
  `TauCeti.zeroLocus_span_X_sq_sub_X_X_sq_sub_one_complex` and
  `TauCeti.card_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_complex`: the points of `I`; over `ℂ` they
  are the four points `(±1, 1)`, `(±i, −1)`, as many as `dim A`.
* `TauCeti.zeroLocus_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.ncard_zeroLocus_span_X_sq_sub_X_X_sq_sub_one`: over an ordered field, `I` has the two
  points `(±1, 1)`.
* `TauCeti.isRadical_span_X_sq_sub_X_X_sq_sub_one_iff`: `I` is radical exactly when `2 ≠ 0` in
  `k`.
* `TauCeti.minpoly_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.minpoly_mk_X_one_span_X_sq_sub_X_X_sq_sub_one`: the minimal polynomials of `x` and `y`
  are `T⁴ − 1` and `T² − 1`.
* `TauCeti.charpoly_lmul_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.charpoly_lmul_mk_X_one_span_X_sq_sub_X_X_sq_sub_one`: the characteristic polynomials
  of multiplication by `x` and by `y` are `T⁴ − 1 = (T − 1)(T + 1)(T² + 1)` and
  `(T² − 1)² = (T − 1)²(T + 1)²`.
* `TauCeti.trace_mk_X_zero_pow_span_X_sq_sub_X_X_sq_sub_one` and
  `TauCeti.toMatrix_traceForm_span_X_sq_sub_X_X_sq_sub_one`: the trace of `x ^ n` is `4` when `4`
  divides `n` and `0` otherwise, so the Gram matrix of the trace form in the basis `1, x, y, xy`
  (`TauCeti.basisQuotientSpanXSqSubXXSqSubOne`) has the entry `4` exactly where `x ^ (i + j) = 1`.
* `TauCeti.pointMultiplicity_span_X_sq_sub_X_X_sq_sub_one_eq_one`: over an algebraically closed
  field in which `2 ≠ 0`, every point has multiplicity `1`, so that the characteristic polynomials
  above are the products of Stickelberger's formula, `MvPolynomial.charpoly_lmul_eq_finprod`.
* `TauCeti.hasEigenvalue_lmul_mk_X_zero_mul_X_one_span_X_sq_sub_X_X_sq_sub_one_iff`: over an
  algebraically closed field, the eigenvalues of multiplication by `xy` are the fourth roots of
  unity, the values of `xy` at the points; over `ℂ` they are `1, −1, ±i`.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.1–2.2 (standard monomials, multiplication maps).
* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorems 1.1 and 1.2.
-/

public section

namespace TauCeti

open MvPolynomial
open scoped _root_.MonomialOrder

variable {k : Type*}

section Quotient

variable [CommRing k]

/-- Evaluation at `(T, T²)` in `k[T] ⧸ (T⁴ − 1)` kills `x² − y` and `y² − 1`. -/
private theorem span_le_ker_aeval_root :
    (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) ≤ RingHom.ker
      (aeval (R := k) ![AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k),
        AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k) ^ 2] :
          MvPolynomial (Fin 2) k →+* AdjoinRoot (Polynomial.X ^ 4 - 1 : Polynomial k)) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp [← pow_mul]

/-- In `k[x, y] ⧸ (x² − y, y² − 1)` the class of `y` is the square of the class of `x`. -/
private theorem mk_X_one_eq_mk_X_zero_sq :
    Ideal.Quotient.mk (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))
      (X 1) = Ideal.Quotient.mk _ (X 0) ^ 2 := by
  rw [← map_pow, eq_comm, Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

/-- In `k[x, y] ⧸ (x² − y, y² − 1)` the class of `x` is a fourth root of unity. -/
private theorem mk_X_zero_pow_four :
    Ideal.Quotient.mk (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))
      (X 0) ^ 4 = 1 := by
  have hfactor : (X 0 ^ 4 - 1 : MvPolynomial (Fin 2) k) =
      (X 0 ^ 2 + X 1) * (X 0 ^ 2 - X 1) + (X 1 ^ 2 - 1) := by ring
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, hfactor]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))

/-- The map `k[x, y] ⧸ (x² − y, y² − 1) → k[T] ⧸ (T⁴ − 1)` sending `x` to `T` and `y` to `T²`. -/
private noncomputable def toAdjoinRoot :
    (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) →ₐ[k]
      AdjoinRoot (Polynomial.X ^ 4 - 1 : Polynomial k) :=
  Ideal.Quotient.liftₐ _ _ fun _ hp ↦ RingHom.mem_ker.1 (span_le_ker_aeval_root hp)

private theorem toAdjoinRoot_mk (p : MvPolynomial (Fin 2) k) :
    toAdjoinRoot (Ideal.Quotient.mk _ p) =
      aeval ![AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k),
        AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k) ^ 2] p := by
  rw [toAdjoinRoot, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- The quotient `k[x, y] ⧸ (x² − y, y² − 1)` is `k[T] ⧸ (T⁴ − 1)`, with the class of `x`
corresponding to the root `T` and that of `y` to `T²`. -/
noncomputable def quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot :
    (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) ≃ₐ[k]
      AdjoinRoot (Polynomial.X ^ 4 - 1 : Polynomial k) :=
  AlgEquiv.ofAlgHom toAdjoinRoot
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) _ <| by
      simpa [sub_eq_zero] using mk_X_zero_pow_four)
    (AdjoinRoot.algHom_ext <| by simp [toAdjoinRoot_mk])
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [toAdjoinRoot_mk, mk_X_one_eq_mk_X_zero_sq])

/-- `TauCeti.quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot` sends the class of `x` to the root `T`. -/
@[simp]
theorem quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_mk_X_zero :
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot (Ideal.Quotient.mk _ (X 0)) =
      AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k) := by
  simp [quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot, toAdjoinRoot_mk]

/-- `TauCeti.quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot` sends the class of `y` to `T²`. -/
@[simp]
theorem quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_mk_X_one :
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot (Ideal.Quotient.mk _ (X 1)) =
      AdjoinRoot.root (Polynomial.X ^ 4 - 1 : Polynomial k) ^ 2 := by
  simp [quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot, toAdjoinRoot_mk]

/-- The inverse of `TauCeti.quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot` sends the root `T` to the
class of `x`. -/
@[simp]
theorem quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_symm_root :
    (quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot (k := k)).symm (AdjoinRoot.root _) =
      Ideal.Quotient.mk _ (X 0) := by
  simp [quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot]

private theorem monic_X_pow_four_sub_one : (Polynomial.X ^ 4 - 1 : Polynomial k).Monic :=
  Polynomial.monic_X_pow_sub_one four_ne_zero

/-- The quotient `k[x, y] ⧸ (x² − y, y² − 1)` is finite as a module over `k`. -/
instance moduleFinite_quotient_span_X_sq_sub_X_X_sq_sub_one :
    Module.Finite k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) :=
  have := monic_X_pow_four_sub_one (k := k).finite_adjoinRoot
  .equiv quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot.symm.toLinearEquiv

end Quotient

section Basis

variable [CommRing k] [Nontrivial k]

private theorem natDegree_X_pow_four_sub_one :
    (Polynomial.X ^ 4 - 1 : Polynomial k).natDegree = 4 := by
  simpa using Polynomial.natDegree_X_pow_sub_C (n := 4) (a := (1 : k))

/-- The basis `1, x, x², x³` of `k[x, y] ⧸ (x² − y, y² − 1)`, that is `1, x, y, xy`. -/
noncomputable def basisQuotientSpanXSqSubXXSqSubOne :
    Module.Basis (Fin 4) k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) :=
  (AdjoinRoot.rootPowBasis monic_X_pow_four_sub_one natDegree_X_pow_four_sub_one).map
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot.symm.toLinearEquiv

/-- The basis vector of `TauCeti.basisQuotientSpanXSqSubXXSqSubOne` with index `i` is the `i`th
power of the class of `x`. -/
@[simp]
theorem basisQuotientSpanXSqSubXXSqSubOne_apply (i : Fin 4) :
    basisQuotientSpanXSqSubXXSqSubOne (k := k) i = Ideal.Quotient.mk _ (X 0) ^ (i : ℕ) := by
  simp only [basisQuotientSpanXSqSubXXSqSubOne, Module.Basis.map_apply,
    AdjoinRoot.rootPowBasis_apply, AlgEquiv.toLinearEquiv_apply, map_pow,
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_symm_root]

/-- In the basis `1, x, x², x³`, multiplication by `x ^ s` is the cyclic shift by `s`. -/
private theorem toMatrix_lmul_pow (s : Fin 4) :
    LinearMap.toMatrix basisQuotientSpanXSqSubXXSqSubOne basisQuotientSpanXSqSubXXSqSubOne
      (Algebra.lmul k (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))
          (Ideal.Quotient.mk _ (X 0) ^ (s : ℕ))) =
      Matrix.of fun i j : Fin 4 ↦ if j + s = i then (1 : k) else 0 := by
  ext i j
  have hj : ((s : ℕ) + j) % 4 = ((j + s : Fin 4) : ℕ) := by
    rw [Fin.val_add, add_comm]
  rw [LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    basisQuotientSpanXSqSubXXSqSubOne_apply, ← pow_add, pow_eq_pow_mod _ mk_X_zero_pow_four, hj,
    ← basisQuotientSpanXSqSubXXSqSubOne_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Matrix.of_apply]
  simp only [eq_comm]

omit [Nontrivial k] in
/-- The trace of `x ^ n` on `k[x, y] ⧸ (x² − y, y² − 1)` is `4` if `4` divides `n` and `0`
otherwise: multiplication by `x ^ n` permutes the basis `1, x, x², x³` cyclically. -/
theorem trace_mk_X_zero_pow_span_X_sq_sub_X_X_sq_sub_one (n : ℕ) :
    Algebra.trace k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))
        (Ideal.Quotient.mk _ (X 0) ^ n) = if 4 ∣ n then 4 else 0 := by
  nontriviality k
  let s : Fin 4 := ⟨n % 4, Nat.mod_lt n four_pos⟩
  have hs : s = 0 ↔ 4 ∣ n := by
    rw [Fin.ext_iff, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace k basisQuotientSpanXSqSubXXSqSubOne,
    pow_eq_pow_mod _ mk_X_zero_pow_four, show n % 4 = (s : ℕ) from rfl, toMatrix_lmul_pow]
  by_cases h : s = 0
  · simp [Matrix.trace, h, hs.mp h]
  · simp [Matrix.trace, h, mt hs.mpr h]

/-- **The trace form of `k[x, y] ⧸ (x² − y, y² − 1)`.** Its Gram matrix in the basis
`1, x, y, xy` has the entry `4` at `(i, j)` when `x ^ (i + j) = 1` and `0` otherwise. In the
order `1, y, x, xy` its rows are `(4, 0, 0, 0)`, `(0, 4, 0, 0)`, `(0, 0, 0, 4)`, `(0, 0, 4, 0)`. -/
theorem toMatrix_traceForm_span_X_sq_sub_X_X_sq_sub_one :
    LinearMap.BilinForm.toMatrix basisQuotientSpanXSqSubXXSqSubOne
      (Algebra.traceForm k (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))) =
      !![4, 0, 0, 0; 0, 0, 0, 4; 0, 0, 4, 0; 0, 4, 0, 0] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply,
    basisQuotientSpanXSqSubXXSqSubOne_apply, basisQuotientSpanXSqSubXXSqSubOne_apply, ← pow_add,
    trace_mk_X_zero_pow_span_X_sq_sub_X_X_sq_sub_one]
  fin_cases i <;> fin_cases j <;> norm_num

end Basis

variable [Field k]

/-- The quotient `k[x, y] ⧸ (x² − y, y² − 1)` has dimension `4`. -/
theorem finrank_quotient_span_X_sq_sub_X_X_sq_sub_one :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) = 4 := by
  rw [quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot.toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis' monic_X_pow_four_sub_one).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_X_pow_four_sub_one]

section Polynomials

/-- The minimal polynomial of the class of `x` in `k[x, y] ⧸ (x² − y, y² − 1)` is `T⁴ − 1`. -/
theorem minpoly_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one :
    minpoly k (Ideal.Quotient.mk
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) (X 0)) =
      Polynomial.X ^ 4 - 1 := by
  rw [← minpoly.algEquiv_eq quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot,
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_mk_X_zero,
    AdjoinRoot.minpoly_root monic_X_pow_four_sub_one.ne_zero, monic_X_pow_four_sub_one.leadingCoeff]
  simp

/-- The minimal polynomial of the class of `y` in `k[x, y] ⧸ (x² − y, y² − 1)` is `T² − 1`. -/
theorem minpoly_mk_X_one_span_X_sq_sub_X_X_sq_sub_one :
    minpoly k (Ideal.Quotient.mk
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) (X 1)) =
      Polynomial.X ^ 2 - 1 := by
  have hmonic : (Polynomial.X ^ 2 - 1 : Polynomial k).Monic :=
    Polynomial.monic_X_pow_sub_one two_ne_zero
  rw [mk_X_one_eq_mk_X_zero_sq]
  refine (minpoly.unique _ _ hmonic (by simp [← pow_mul, mk_X_zero_pow_four])
    fun q hq hq0 ↦ ?_).symm
  -- `q(x²) = 0`, so `T⁴ − 1` divides `q(T²)`, whence `4 ≤ 2 deg q`.
  have hdvd : Polynomial.X ^ 4 - 1 ∣ q.comp (Polynomial.X ^ 2) := by
    rw [← minpoly_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one]
    exact minpoly.dvd _ _ (by rwa [Polynomial.aeval_comp, Polynomial.aeval_X_pow])
  have hle := Polynomial.natDegree_le_of_dvd hdvd
    (hq.comp (Polynomial.monic_X_pow 2) (by simp)).ne_zero
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, natDegree_X_pow_four_sub_one] at hle
  have hdegree : (Polynomial.X ^ 2 - 1 : Polynomial k).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : k))
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Polynomial.degree_eq_natDegree hq.ne_zero,
    hdegree]
  exact_mod_cast (by omega : 2 ≤ q.natDegree)

/-- The characteristic polynomial of multiplication by the class of `x` on
`k[x, y] ⧸ (x² − y, y² − 1)` is `T⁴ − 1 = (T − 1)(T + 1)(T² + 1)`. -/
theorem charpoly_lmul_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one :
    (Algebra.lmul k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))
        (Ideal.Quotient.mk _ (X 0))).charpoly = Polynomial.X ^ 4 - 1 := by
  have h := ((AdjoinRoot.powerBasis' monic_X_pow_four_sub_one).map
    (quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot (k := k)).symm).charpoly_lmul_gen
  simpa only [PowerBasis.map_gen, AdjoinRoot.powerBasis'_gen,
    quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot_symm_root,
    minpoly_mk_X_zero_span_X_sq_sub_X_X_sq_sub_one] using h

/-- The characteristic polynomial of multiplication by the class of `y` on
`k[x, y] ⧸ (x² − y, y² − 1)` is `(T² − 1)² = (T − 1)²(T + 1)²`. -/
theorem charpoly_lmul_mk_X_one_span_X_sq_sub_X_X_sq_sub_one :
    (Algebra.lmul k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)))
        (Ideal.Quotient.mk _ (X 1))).charpoly = (Polynomial.X ^ 2 - 1) ^ 2 := by
  have h := toMatrix_lmul_pow (k := k) 2
  have htwo : ((2 : Fin 4) : ℕ) = 2 := rfl
  rw [htwo] at h
  rw [mk_X_one_eq_mk_X_zero_sq,
    ← LinearMap.charpoly_toMatrix _ basisQuotientSpanXSqSubXXSqSubOne, h, Matrix.charpoly,
    Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix,
    Fin.succAbove]
  ring

/-- The ideal `(x² − y, y² − 1)` of `k[x, y]` is radical exactly when `2 ≠ 0` in `k`: its
quotient is `k[T] ⧸ (T⁴ − 1)`, the coordinate ring of `μ₄`, which is reduced exactly then. -/
theorem isRadical_span_X_sq_sub_X_X_sq_sub_one_iff :
    (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)).IsRadical ↔
      (2 : k) ≠ 0 := by
  have e := quotientSpanXSqSubXXSqSubOneEquivAdjoinRoot (k := k)
  have hreduced :
      IsReduced (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) ↔
      IsReduced (AdjoinRoot (Polynomial.X ^ 4 - 1 : Polynomial k)) :=
    ⟨fun _ ↦ isReduced_of_injective e.symm e.symm.injective,
      fun _ ↦ isReduced_of_injective e e.injective⟩
  rw [Ideal.isRadical_iff_quotient_reduced, hreduced,
    RootsOfUnityGroup.isReduced_adjoinRoot_X_pow_sub_one_iff]
  have hfour : ((4 : ℕ) : k) = 2 * 2 := by norm_num
  rw [hfour, mul_self_ne_zero]

end Polynomials

section Points

/-- The points of `(x² − y, y² − 1)` over a field `K` are the `a` with `a 0 ^ 2 = a 1` and
`a 1 ^ 2 = 1`, that is the `(ζ, ζ²)` with `ζ⁴ = 1`. -/
theorem mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff {K : Type*} [Field K] [Algebra k K]
    {a : Fin 2 → K} :
    a ∈ zeroLocus K (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) ↔
      a 0 ^ 2 = a 1 ∧ a 1 ^ 2 = 1 := by
  simp [zeroLocus_span, sub_eq_zero]

variable (k) in
/-- The points of `(x² − y, y² − 1)` over an ordered field are `(1, 1)` and `(−1, 1)`. -/
theorem zeroLocus_span_X_sq_sub_X_X_sq_sub_one (K : Type*) [Field K] [Algebra k K]
    [LinearOrder K] [IsStrictOrderedRing K] :
    zeroLocus K (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) =
      {![1, 1], ![-1, 1]} := by
  ext a
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, hy⟩
    -- `a 1 = a 0 ^ 2 ≥ 0` rules out `a 1 = -1`.
    have h1 : a 1 = 1 := by nlinarith [sq_nonneg (a 0)]
    exact (sq_eq_one_iff.mp (hx.trans h1)).imp (⟨·, h1⟩) (⟨·, h1⟩)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> simp [h0, h1]

variable (k) in
/-- The ideal `(x² − y, y² − 1)` has two points over an ordered field. -/
theorem ncard_zeroLocus_span_X_sq_sub_X_X_sq_sub_one (K : Type*) [Field K] [Algebra k K]
    [LinearOrder K] [IsStrictOrderedRing K] :
    (zeroLocus K
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))).ncard = 2 := by
  rw [zeroLocus_span_X_sq_sub_X_X_sq_sub_one, Set.ncard_pair fun h ↦ ?_]
  have := congrFun h 0
  simp only [Matrix.cons_val_zero] at this
  linarith [zero_lt_one' K]

/-- The complex points of `(x² − y, y² − 1)` are `(1, 1)`, `(−1, 1)`, `(i, −1)` and `(−i, −1)`. -/
theorem zeroLocus_span_X_sq_sub_X_X_sq_sub_one_complex [Algebra k ℂ] :
    zeroLocus ℂ (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) =
      {![1, 1], ![-1, 1], ![Complex.I, -1], ![-Complex.I, -1]} := by
  ext a
  rw [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · have ha : a = ![a 0, a 1] := by
      ext i
      fin_cases i <;> rfl
    have hne : (1 : ℂ) ≠ -1 := by norm_num
    rcases sq_eq_one_iff.1 h1 with h1 | h1 <;>
      rw [h1] at h0
    · rcases sq_eq_one_iff.1 h0 with h0 | h0 <;>
        (rw [ha, h0, h1]; simp [hne])
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h0.trans Complex.I_sq.symm) with h0 | h0 <;>
        (rw [ha, h0, h1]; simp)
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- `(x² − y, y² − 1)` has four complex points, as many as the dimension of its quotient. -/
theorem card_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_complex [Algebra k ℂ] :
    Nat.card (zeroLocus ℂ
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k))) = 4 := by
  rw [zeroLocus_span_X_sq_sub_X_X_sq_sub_one_complex, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  all_goals norm_num [funext_iff, Fin.forall_fin_two, Complex.ext_iff]

/-- Over an algebraically closed field `K` in which `2 ≠ 0`, every point of `(x² − y, y² − 1)` has
multiplicity `1`. -/
theorem pointMultiplicity_span_X_sq_sub_X_X_sq_sub_one_eq_one {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {a : Fin 2 → K}
    (ha : a ∈ zeroLocus K
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) K))) :
    pointMultiplicity (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1}) a = 1 :=
  (Ideal.isRadical_iff_forall_pointMultiplicity_eq_one _).1
    (isRadical_span_X_sq_sub_X_X_sq_sub_one_iff.2 h2) a ha

/-- Over an algebraically closed field `K`, the eigenvalues of multiplication by the class of `xy`
on `K[x, y] ⧸ (x² − y, y² − 1)` are the fourth roots of unity: they are the values `ζ³` of `xy` at
the points `(ζ, ζ²)`, `ζ⁴ = 1`. Over `ℂ` they are `1, −1, ±i`. -/
theorem hasEigenvalue_lmul_mk_X_zero_mul_X_one_span_X_sq_sub_X_X_sq_sub_one_iff {K : Type*}
    [Field K] [IsAlgClosed K] {μ : K} :
    (Algebra.lmul K (MvPolynomial (Fin 2) K ⧸
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) K)))
        (Ideal.Quotient.mk _ (X 0 * X 1))).HasEigenvalue μ ↔ μ ^ 4 = 1 := by
  rw [hasEigenvalue_lmul_iff K]
  simp only [mem_zeroLocus_span_X_sq_sub_X_X_sq_sub_one_iff, map_mul, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun ⟨a, ⟨h0, h1⟩, ha⟩ ↦ ?_, fun hμ ↦ ⟨![μ ^ 3, μ ^ 2], ⟨?_, ?_⟩, ?_⟩⟩
  · rw [← ha]
    linear_combination (a 1 ^ 4 * (a 0 ^ 2 + a 1)) * h0 + (a 1 ^ 4 + a 1 ^ 2 + 1) * h1
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination μ ^ 2 * hμ
  · linear_combination hμ
  · linear_combination μ * hμ

end Points

section Groebner

variable {m : MonomialOrder (Fin 2)}

private theorem degree_X_zero_sq_sub_X_one {R : Type*} [CommRing R] [Nontrivial R]
    (hm : Finsupp.single 1 1 ≺[m] Finsupp.single 0 2) :
    m.degree (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) R) = Finsupp.single 0 2 := by
  simpa [← X_pow_eq_monomial] using m.degree_monomial_sub_monomial_of_lt (one_ne_zero' R) 1 hm

private theorem degree_X_one_sq_sub_one :
    m.degree (X 1 ^ 2 - 1 : MvPolynomial (Fin 2) k) = Finsupp.single 1 2 := by
  classical
  rw [m.degree_sub_of_lt] <;> simp only [X_pow_eq_monomial, m.degree_monomial, one_ne_zero,
    ite_false, m.degree_one, map_zero]
  exact (m.zero_le _).lt_of_ne (Ne.symm (by simp))

private theorem X_zero_sq_sub_X_one_ne_zero :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) k) ≠ 0 := fun h ↦ by
  simpa using congrArg (eval ![1, 0]) h

private theorem X_one_sq_sub_one_ne_zero : (X 1 ^ 2 - 1 : MvPolynomial (Fin 2) k) ≠ 0 := fun h ↦ by
  simpa using congrArg (eval ![0, 0]) h

/-- For a monomial order with `y < x²`, the standard monomials of `(x² − y, y² − 1)` are
`1, y, x, xy`. -/
theorem standardMonomials_span_X_sq_sub_X_X_sq_sub_one
    (hm : Finsupp.single 1 1 ≺[m] Finsupp.single 0 2) :
    m.standardMonomials
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) =
      {0, Finsupp.single 1 1, Finsupp.single 0 1, Finsupp.single 0 1 + Finsupp.single 1 1} := by
  set I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1}
  -- A standard monomial is divisible by neither `x²` nor `y²`.
  have hsub : m.standardMonomials I ⊆
      {0, Finsupp.single 1 1, Finsupp.single 0 1, Finsupp.single 0 1 + Finsupp.single 1 1} :=
    fun c hc ↦ by
      rw [_root_.MonomialOrder.mem_standardMonomials_iff] at hc
      have h0 := hc _ (Ideal.subset_span (Set.mem_insert _ _)) X_zero_sq_sub_X_one_ne_zero
      have h1 := hc _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) X_one_sq_sub_one_ne_zero
      rw [degree_X_zero_sq_sub_X_one hm, Finsupp.single_le_iff, not_le] at h0
      rw [degree_X_one_sq_sub_one, Finsupp.single_le_iff, not_le] at h1
      exact Finsupp.mem_zero_single_single_add_single_of_fin_two_lt_two h0 h1
  -- There are as many standard monomials as the dimension of the quotient, `4`.
  have hcard : Nat.card (m.standardMonomials I) = 4 := by
    rw [← finrank_quotient_span_X_sq_sub_X_X_sq_sub_one (k := k)]
    exact (Module.finrank_eq_nat_card_basis
      ((_root_.MonomialOrder.isGroebnerBasis_self I).basisQuotient
        fun g _ hg ↦ (m.leadingCoeff_ne_zero_iff.2 hg).isUnit)).symm
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq (m.standardMonomials I), hcard]
  refine (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <| (Set.ncard_insert_le _ _).trans <|
    Nat.succ_le_succ <| (Set.ncard_insert_le _ _).trans ?_
  simp

/-- For a monomial order with `y < x²`, such as the lexicographic order with `x > y` or the graded
reverse lexicographic order, `x² − y` and `y² − 1` are a Gröbner basis of the ideal they generate,
with leading monomials `x²` and `y²`. -/
theorem isGroebnerBasis_span_X_sq_sub_X_X_sq_sub_one
    (hm : Finsupp.single 1 1 ≺[m] Finsupp.single 0 2) :
    m.IsGroebnerBasis {X 0 ^ 2 - X 1, X 1 ^ 2 - 1}
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) := by
  refine (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
    fun g _ hg ↦ (m.leadingCoeff_ne_zero_iff.2 hg).isUnit).2 ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
  -- The leading monomial of `p` is not standard, so it is divisible by `x²` or by `y²`.
  have hstd : m.degree p ∉ m.standardMonomials
      (Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2 - 1} : Ideal (MvPolynomial (Fin 2) k)) :=
    fun h ↦ _root_.MonomialOrder.mem_standardMonomials_iff.1 h p hp hp0 le_rfl
  rw [standardMonomials_span_X_sq_sub_X_X_sq_sub_one hm] at hstd
  by_cases h0 : m.degree p 0 < 2
  · by_cases h1 : m.degree p 1 < 2
    · exact absurd (Finsupp.mem_zero_single_single_add_single_of_fin_two_lt_two h0 h1) hstd
    · exact ⟨X 1 ^ 2 - 1, by simp, X_one_sq_sub_one_ne_zero, by
        rw [degree_X_one_sq_sub_one, Finsupp.single_le_iff]
        omega⟩
  · exact ⟨X 0 ^ 2 - X 1, by simp, X_zero_sq_sub_X_one_ne_zero, by
      rw [degree_X_zero_sq_sub_X_one hm, Finsupp.single_le_iff]
      omega⟩

section Examples

/-- The lexicographic order with `x > y` has `y < x²`. -/
example : Finsupp.single (1 : Fin 2) 1 ≺[_root_.MonomialOrder.lex] Finsupp.single 0 2 :=
  _root_.MonomialOrder.single_lex_lt_single_of_lt Fin.zero_lt_one 1 two_ne_zero

/-- The graded reverse lexicographic order has `y < x²`. -/
example :
    Finsupp.single (1 : Fin 2) 1 ≺[TauCeti.MonomialOrder.degRevLex] Finsupp.single 0 2 := by
  simp [TauCeti.MonomialOrder.degRevLex_lt_iff, DegRevLex.lt_iff]

end Examples

end Groebner

end TauCeti
