/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.Algebra.MvPolynomial.AffineMap
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Linear changes of variables in multivariate polynomials

For a square matrix `M` indexed by the variables, `MvPolynomial.linearSubst M` is the
`R`-algebra endomorphism of `R[Xᵢ : i ∈ σ]` substituting `Xᵢ ↦ ∑ⱼ Mᵢⱼ Xⱼ`. Evaluated at a
point `x`, the polynomial `linearSubst M p` is `p` evaluated at `M *ᵥ x`: the substitution is
the pullback of polynomial functions along `M`. It is therefore a *right* action of the matrix
monoid, `linearSubst (M * N) = (linearSubst N).comp (linearSubst M)`.

The substitution preserves homogeneity, and on forms of degree `n` a scalar matrix `c • 1`
acts by `cⁿ`. Restricted to the forms of a fixed degree `n` it is the representation
`MvPolynomial.linearSubstRep` of the opposite matrix monoid on `homogeneousSubmodule σ R n`.
In two variables this is the action `P ↦ P(aX + bY, cX + dY)` of `2 × 2` matrices on binary
forms of degree `n`, through which the modular group acts on period polynomials.

Its transpose `TauCeti.polynomialAction g` substitutes the standard vectors instead: the variable
`X j`, the `j`-th standard vector of `Rˢ`, goes to its image `∑ᵢ gᵢⱼ X i` under `g`. In two
variables, with `x = X 0` and `y = X 1`, the matrix `!![a, b; c, d]` substitutes `x ↦ a x + c y`
and `y ↦ b x + d y`. It is a left action,
`polynomialAction (g * h) = polynomialAction g ∘ polynomialAction h`, and restricted to the forms of
degree `d` it is the representation `TauCeti.polynomialRep` of the general linear group.

## Main definitions

* `MvPolynomial.linearSubst`: the substitution `Xᵢ ↦ ∑ⱼ Mᵢⱼ Xⱼ`.
* `MvPolynomial.linearSubstRep`: its restriction to forms of degree `n`, as a representation of
  `(Matrix σ σ R)ᵐᵒᵖ`.
* `MvPolynomial.linearSubstAlgEquiv`: the substitution by an invertible matrix, as an algebra
  automorphism.
* `Ideal.quotientComapLinearSubstEquiv`: the quotient by the pullback of an ideal along an
  invertible substitution is isomorphic to the quotient by the ideal.
* `TauCeti.polynomialAction`: the substitution of standard vectors by a square matrix.
* `TauCeti.polynomialRep`: its restriction to forms of degree `d`, as a representation of
  `GL σ R`.
* `Matrix.polynomialActionGraded`: the substitution of standard vectors, as a graded ring
  homomorphism for the grading by total degree.

## Main results

* `MvPolynomial.aeval_linearSubst`: `linearSubst M p` evaluated at `x` is `p` evaluated at
  `M *ᵥ x`.
* `MvPolynomial.linearSubst_mul`: the substitution is a right action.
* `MvPolynomial.linearSubst_X_add_C_mul_X`: if `a ^ 2 = -1`, substituting along
  `!![c, s; -s, c]` multiplies `X₀ + a X₁` by `c - a s`.
* `LinearMap.compMvPolynomial_toAffineMap`: precomposition of polynomials with a linear map, as an
  affine map, is the linear substitution by its matrix.
* `MvPolynomial.linearSubst_zero`, `MvPolynomial.constantCoeff_linearSubst`,
  `MvPolynomial.coeff_zero_linearSubst`: substituting the zero matrix leaves the constant term,
  and any linear substitution preserves the constant coefficient.
* `MvPolynomial.linearSubst_injective_of_det_mem_nonZeroDivisors`,
  `MvPolynomial.linearSubst_injective`: linear substitutions with regular determinant (or
  nonzero determinant over a domain) are injective.
* `MvPolynomial.pderiv_linearSubst`: the chain rule
  `∂/∂Xⱼ (linearSubst M p) = ∑ᵢ Mᵢⱼ linearSubst M (∂p/∂Xᵢ)`.
* `MvPolynomial.exists_aeval_pderiv_linearSubst_ne_zero`: a substitution with nonzero
  determinant preserves nonvanishing of the gradient at nonzero zeros over a faithful algebra
  without zero divisors.
* `MvPolynomial.map_linearSubst`: changing coefficients commutes with substitution.
* `MvPolynomial.linearSubst_diagonal`: a diagonal matrix rescales the variables by its
  diagonal entries.
* `MvPolynomial.linearSubst_diagonal_monomial`: a diagonal matrix scales each monomial by
  the product of its diagonal entries raised to the corresponding exponents.
* `MvPolynomial.coeff_linearSubst_eq_coeff_rescale_of_least_weight`: if every nonzero off-diagonal
  entry raises weight, the least-weight coefficients change only by diagonal rescaling.
* `MvPolynomial.coeff_linearSubst_transvection_monomial`: a transvection does not change the
  coefficient of a monomial at its own exponent.
* `MvPolynomial.coeff_linearSubst_X_pow_mul_X_pow`: the coefficients of a linear change of
  variables of a monomial in two variables.
* `MvPolynomial.coeff_linearSubst_upperTriangular_monomial`: under an upper-triangular
  substitution in two variables, the coefficient of `X₀ᵏ X₁ˡ` in its own image is `aᵏ dˡ`.
* `MvPolynomial.IsHomogeneous.linearSubst`: the substitution preserves homogeneity.
* `MvPolynomial.totalDegree_linearSubst_le`: linear substitution does not increase total degree.
* `MvPolynomial.totalDegree_linearSubst`: an invertible linear substitution preserves total
  degree.
* `MvPolynomial.IsHomogeneous.linearSubst_smul`: rescaling the matrix by `c` rescales a form
  of degree `n` by `cⁿ`.
* `MvPolynomial.homogeneousComponent_linearSubst`: the substitution commutes with taking
  homogeneous components.
* `TauCeti.polynomialAction_mul`: the substitution of standard vectors is a left action.
* `TauCeti.polynomialAction_sum_C_mul_X`: on linear forms it is matrix-vector multiplication of
  the coefficient vector.
* `TauCeti.polynomialAction_blockDiagonal_rename`: a block diagonal matrix acts on polynomials in
  a single block's variables through that block.
* `TauCeti.coeff_polynomialAction_blockDiagonal_monomial`: the coefficients of the image of a
  monomial under a block diagonal matrix factor over the blocks.
* `MvPolynomial.IsHomogeneous.polynomialAction_scalar`: the scalar matrix `c` multiplies a form of
  degree `n` by `cⁿ`.
* `Matrix.toMvPolynomial_eq_sum_smul_X` writes a row polynomial as a sum of scalar multiples of
  variables, and `Matrix.pderiv_toMvPolynomial` computes its partial derivative using
  `MvPolynomial.pderiv_X_self` and `MvPolynomial.pderiv_X_of_ne`.
* `Matrix.toMvPolynomial_replicateRow_single`: every row equal to the basis vector
  `Pi.single j 1` gives the coordinate variable `X j`.
* `Matrix.eval_aeval_toMvPolynomial`: substituting the rows of a rectangular matrix `A` as linear
  forms gives the polynomial `x ↦ p(A x)`.
* `MvPolynomial.aeval_toMvPolynomial_eq_linearSubst`: for a square matrix `M`, substituting the
  rows of `M` as linear forms is `MvPolynomial.linearSubst M`.
-/

public section

open Matrix MulOpposite

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The linear change of variables `Xᵢ ↦ ∑ⱼ Mᵢⱼ Xⱼ` given by a square matrix `M`. -/
noncomputable def linearSubst (M : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ ∑ j, C (M i j) * X j

theorem linearSubst_eq_aeval (M : Matrix σ σ R) :
    linearSubst M = aeval fun i ↦ ∑ j, C (M i j) * X j :=
  (rfl)

@[simp]
theorem linearSubst_X (M : Matrix σ σ R) (i : σ) :
    linearSubst M (X i) = ∑ j, C (M i j) * X j :=
  aeval_X _ _

/-- For a square root `a` of `-1`, the substitution along `!![c, s; -s, c]` multiplies the
isotropic linear form `X₀ + a X₁` by `c - a s`. -/
theorem linearSubst_X_add_C_mul_X {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 2 = -1) (c s : R) :
    linearSubst !![c, s; -s, c] (X 0 + C a * X 1 : MvPolynomial (Fin 2) R) =
      C (c - a * s) * (X 0 + C a * X 1) := by
  have ha' : (C (a ^ 2) : MvPolynomial (Fin 2) R) = -1 := by rw [ha, map_neg, map_one]
  simp only [map_add, map_mul, linearSubst_X, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, map_sub,
    map_pow, algHom_C, algebraMap_eq] at ha' ⊢
  linear_combination (C s * X 1 : MvPolynomial (Fin 2) R) * ha'

/-- Changing the coefficients commutes with substitution, after mapping the matrix entries. -/
theorem map_linearSubst {S : Type*} [CommSemiring S] (f : R →+* S) (M : Matrix σ σ R)
    (p : MvPolynomial σ R) :
    map f (linearSubst M p) = linearSubst (M.map f) (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSubst_eq_aeval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A diagonal change of variables is the rescaling of the variables by the diagonal entries. -/
theorem linearSubst_diagonal [DecidableEq σ] (v : σ → R) :
    linearSubst (Matrix.diagonal v) = rescale v := by
  refine algHom_ext fun i ↦ ?_
  rw [linearSubst_X, rescale_X, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (by simp), diagonal_apply_eq]

/-- A diagonal change of variables scales a monomial by the product of its eigenvalues. -/
@[simp]
theorem linearSubst_diagonal_monomial [DecidableEq σ] (v : σ → R) (s : σ →₀ ℕ) :
    linearSubst (Matrix.diagonal v) (monomial s 1) =
      (s.prod fun i k => v i ^ k) • monomial s 1 := by
  rw [linearSubst_diagonal, rescale_monomial, smul_eq_C_mul, C_mul_monomial]

/-- If every nonzero off-diagonal entry `M i j` sends `i` to a strictly heavier variable `j`,
the coefficients of weight at most the lowest weight in `f` change only by diagonal rescaling.
Negative weights are allowed. -/
theorem coeff_linearSubst_eq_coeff_rescale_of_least_weight {Γ : Type*} [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] (f : MvPolynomial σ R) (M : Matrix σ σ R)
    (w : σ → Γ) (hM : ∀ i j, i ≠ j → M i j ≠ 0 → w i < w j) (α : σ →₀ ℕ)
    (hα : ∀ β ∈ f.support, Finsupp.weight w α ≤ Finsupp.weight w β) :
    (linearSubst M f).coeff α = (rescale (fun i ↦ M i i) f).coeff α := by
  classical
  revert α
  induction f using MvPolynomial.induction_on'' with
  | C r => simp [linearSubst_eq_aeval]
  | monomial_add β r p hβ hr hp hm =>
    intro α hα
    have hsupport : (monomial β r + p).support = (monomial β r).support ∪ p.support :=
      Finsupp.support_add_eq (disjoint_support_monomial hβ hr)
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply]
    rw [hm α (fun γ hγ ↦ hα γ (hsupport ▸ Finset.mem_union_left _ hγ)),
      hp α (fun γ hγ ↦ hα γ (hsupport ▸ Finset.mem_union_right _ hγ))]
  | mul_X p i hp =>
    intro α hα
    -- Multiplying by `X i` shifts the weight bound by `w i`. Only the diagonal summand
    -- contributes: every other nonzero entry shifts by strictly more.
    have hp' (β : σ →₀ ℕ) (hβ : β ∈ p.support) :
        Finsupp.weight w α ≤ Finsupp.weight w β + w i := by
      have h := hα (β + Finsupp.single i 1) (by
        rw [support_mul_X]
        exact Finset.mem_map_of_mem _ hβ)
      rwa [map_add, Finsupp.weight_single, one_nsmul] at h
    have hshift (j : σ) (hle : Finsupp.single j 1 ≤ α) :
        Finsupp.weight w (α - Finsupp.single j 1) + w j = Finsupp.weight w α := by
      simpa only [map_add, Finsupp.weight_single, one_nsmul] using
        congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
    simp only [map_mul, linearSubst_X, rescale_X, Finset.mul_sum, coeff_sum, C_mul_X_eq_monomial]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
    · rw [coeff_mul_monomial', coeff_mul_monomial']
      split_ifs with hle
      · congr 1
        exact hp _ fun β hβ ↦ le_of_add_le_add_right ((hshift i hle).trans_le (hp' β hβ))
      · rfl
    · rw [coeff_mul_monomial']
      split_ifs with hle
      · by_cases hj : M i j = 0
        · simp [hj]
        have hlt (β) (hβ : β ∈ p.support) :
            Finsupp.weight w (α - Finsupp.single j 1) < Finsupp.weight w β :=
          lt_of_add_lt_add_right ((hshift j hle).trans_lt
            ((hp' β hβ).trans_lt (add_lt_add_right (hM i j hji.symm hj) _)))
        rw [hp _ (fun β hβ ↦ (hlt β hβ).le), notMem_support_iff.mp
          (fun h ↦ (hlt _ (support_rescale_subset _ _ h)).false), zero_mul]
      · rfl

/-- A transvection does not change the coefficient of a monomial at its own exponent: the
substitution `X i ↦ X i + c * X j` with `i ≠ j` sends `X ^ d` to a polynomial whose coefficient at
`d` is `1`. -/
theorem coeff_linearSubst_transvection_monomial {R : Type*} [CommRing R] [DecidableEq σ] {i j : σ}
    (hij : i ≠ j) (c : R) (d : σ →₀ ℕ) :
    (linearSubst (transvection i j c) (monomial d 1)).coeff d = 1 := by
  -- The weight that is `0` at `i` and `1` at the other variables increases from `i` to `j`.
  rw [coeff_linearSubst_eq_coeff_rescale_of_least_weight _ _
    (fun a ↦ if a = i then 0 else 1 : σ → ℕ) (fun a b hab h ↦ ?_) _ fun β hβ ↦ ?_]
  · have h1 : (fun a ↦ transvection i j c a a) = 1 := funext fun a ↦ by
      have h : ¬ (i = a ∧ j = a) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [transvection, h]
    rw [h1, rescale_one, AlgHom.id_apply, coeff_monomial, ite_eq_left rfl]
  · have h' : i = a ∧ j = b := by
      by_contra hn
      simp [transvection, Matrix.one_apply_ne hab, hn] at h
    rw [← h'.1, ← h'.2, ite_eq_left rfl, ite_eq_right hij.symm]
    exact one_pos
  · rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]

/-- The coefficients of a linear change of variables of a monomial in two variables: the
coefficient of `X₀ʲ X₁ⁱ⁺ᵏ⁻ʲ` in `(A₀₀ X₀ + A₀₁ X₁)ⁱ (A₁₀ X₀ + A₁₁ X₁)ᵏ` is
`∑ₗ C(i, l) C(k, j - l) A₀₀ˡ A₀₁ⁱ⁻ˡ A₁₀ʲ⁻ˡ A₁₁ᵏ⁻⁽ʲ⁻ˡ⁾`, the sum over `l ≤ i` with `l ≤ j` and
`j - l ≤ k`. -/
theorem coeff_linearSubst_X_pow_mul_X_pow (A : Matrix (Fin 2) (Fin 2) R) (i k j : ℕ) :
    (linearSubst A (X 0 ^ i * X 1 ^ k)).coeff
        (Finsupp.single 0 j + Finsupp.single 1 (i + k - j)) =
      ∑ l ∈ Finset.range (i + 1), if l ≤ j ∧ j - l ≤ k then
        i.choose l * k.choose (j - l) * A 0 0 ^ l * A 0 1 ^ (i - l) * A 1 0 ^ (j - l) *
          A 1 1 ^ (k - (j - l)) else 0 := by
  have hsingle {a b c d : ℕ} : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 c + Finsupp.single 1 d ↔ a = c ∧ b = d := by
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  simp only [map_mul, map_pow, linearSubst_X, Fin.sum_univ_two, C_mul_X_add_C_mul_X_pow,
    Finset.sum_mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial, add_add_add_comm,
    ← Finsupp.single_add, hsingle]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (j - l) (by grind) fun m _ hm ↦ ite_eq_right (by omega),
      ite_eq_left (by grind)]
    grind
  · exact Finset.sum_eq_zero fun _ hm ↦ ite_eq_right (by grind)

/-- An upper-triangular change of variables in two variables is triangular on monomials: the
coefficient of `X₀ᵏ X₁ˡ` in the image of `X₀ᵏ X₁ˡ` is `aᵏ dˡ`, independently of `b`. -/
theorem coeff_linearSubst_upperTriangular_monomial (a b d : R) (s : Fin 2 →₀ ℕ) :
    (linearSubst !![a, b; 0, d] (monomial s 1)).coeff s = a ^ s 0 * d ^ s 1 := by
  have hs : Finsupp.single 0 (s 0) + Finsupp.single 1 (s 0 + s 1 - s 0) = s := by
    ext i
    fin_cases i <;> simp
  have hm : monomial s (1 : R) = X 0 ^ s 0 * X 1 ^ s 1 := by
    simpa using monomial_fin_two s (1 : R)
  have h := coeff_linearSubst_X_pow_mul_X_pow !![a, b; 0, d] (s 0) (s 1) (s 0)
  rw [hs] at h
  rw [hm, h, Finset.sum_eq_single (s 0) (fun l _ hne ↦ ?_) (by simp)]
  · simp
  · split_ifs with hl'
    · have hsub : s 0 - l ≠ 0 := by grind
      simp [hsub]
    · rfl

/-- Evaluating `linearSubst M p` at `x` is evaluating `p` at `M *ᵥ x`. -/
theorem aeval_linearSubst {S : Type*} [CommSemiring S] [Algebra R S] (M : Matrix σ σ R)
    (x : σ → S) (p : MvPolynomial σ R) :
    aeval x (linearSubst M p) = aeval (M.map (algebraMap R S) *ᵥ x) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [mulVec, dotProduct]

/-- Evaluating `linearSubst M p` at `x` is evaluating `p` at `M *ᵥ x`. -/
theorem eval_linearSubst (M : Matrix σ σ R) (x : σ → R) (p : MvPolynomial σ R) :
    eval x (linearSubst M p) = eval (M *ᵥ x) p := by
  simpa using aeval_linearSubst M x p

/-- **The chain rule for a linear change of variables**:
`∂/∂Xⱼ (linearSubst M p) = ∑ᵢ Mᵢⱼ linearSubst M (∂p/∂Xᵢ)`. -/
theorem pderiv_linearSubst (M : Matrix σ σ R) (j : σ) (p : MvPolynomial σ R) :
    pderiv j (linearSubst M p) = ∑ i, C (M i j) * linearSubst M (pderiv i p) := by
  classical
  rw [linearSubst_eq_aeval, pderiv_aeval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [pderiv_X, Pi.single_apply, mul_comm]

/-- A linear substitution with nonzero determinant preserves nonvanishing of the gradient at
nonzero zeros: if at every nonzero zero `b ∈ Kˢ` of `p` some partial derivative of `p` is
nonzero, then the same holds for `linearSubst M p`. The coefficient ring embeds faithfully
into the evaluation algebra `K`, which has no zero divisors. -/
theorem exists_aeval_pderiv_linearSubst_ne_zero [DecidableEq σ] {k K : Type*} [CommRing k]
    [CommRing K] [NoZeroDivisors K] [Algebra k K] [FaithfulSMul k K]
    {p : MvPolynomial σ k} {M : Matrix σ σ k} (hM : M.det ≠ 0)
    (hp : ∀ b : σ → K, b ≠ 0 → aeval b p = 0 → ∃ l, aeval b (pderiv l p) ≠ 0)
    {b : σ → K} (hb : b ≠ 0) (hpb : aeval b (linearSubst M p) = 0) :
    ∃ l, aeval b (pderiv l (linearSubst M p)) ≠ 0 := by
  set M' := M.map (algebraMap k K)
  have hM' : M'.det ≠ 0 := by
    simpa only [M', ← RingHom.mapMatrix_apply, ← RingHom.map_det] using
      (FaithfulSMul.algebraMap_eq_zero_iff k K).not.mpr hM
  rw [aeval_linearSubst] at hpb
  obtain ⟨l, hl⟩ := hp (M' *ᵥ b) (fun h ↦ hb (eq_zero_of_mulVec_eq_zero hM' h)) hpb
  by_contra! h
  -- The gradient of `p` at `M b`, multiplied by `M`, is the gradient of `linearSubst M p` at `b`.
  have hvec : (fun i ↦ aeval (M' *ᵥ b) (pderiv i p)) ᵥ* M' = 0 := by
    ext j
    have hj := h j
    rw [pderiv_linearSubst] at hj
    simpa [vecMul, dotProduct, aeval_linearSubst, M', mul_comm] using hj
  exact hl (congrFun (eq_zero_of_vecMul_eq_zero hM' hvec) l)

@[simp]
theorem linearSubst_one [DecidableEq σ] : linearSubst (1 : Matrix σ σ R) = AlgHom.id R _ :=
  algHom_ext fun i ↦ by simp [Matrix.one_apply]

/-- Substituting the zero matrix kills all positive-degree monomials, leaving the constant term. -/
@[simp]
theorem linearSubst_zero (p : MvPolynomial σ R) :
    linearSubst (0 : Matrix σ σ R) p = C (p.coeff 0) := by
  have h0 : (fun i : σ ↦ ∑ j : σ, C ((0 : Matrix σ σ R) i j) * X j) = 0 :=
    funext fun _ ↦ by simp
  rw [linearSubst_eq_aeval, h0, aeval_zero, algebraMap_eq, constantCoeff_eq]

/-- A linear change of variables preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_linearSubst (M : Matrix σ σ R) (p : MvPolynomial σ R) :
    constantCoeff (linearSubst M p) = constantCoeff p := by
  rw [← eval_zero, eval_linearSubst, Matrix.mulVec_zero, eval_zero]

/-- A linear change of variables preserves the constant coefficient. -/
@[simp]
theorem coeff_zero_linearSubst (M : Matrix σ σ R) (p : MvPolynomial σ R) :
    (linearSubst M p).coeff 0 = p.coeff 0 :=
  constantCoeff_linearSubst M p

/-- The substitution is a right action of the matrix monoid: substituting along `M * N` is
substituting along `M` and then along `N`. -/
theorem linearSubst_mul (M N : Matrix σ σ R) :
    linearSubst (M * N) = (linearSubst N).comp (linearSubst M) := by
  refine algHom_ext fun i ↦ ?_
  simp only [map_sum C, Finset.sum_mul, mul_assoc, linearSubst_X, AlgHom.comp_apply, map_sum,
    map_mul, algHom_C, Matrix.mul_apply, Finset.mul_sum, algebraMap_eq]
  exact Finset.sum_comm

theorem linearSubst_mul_apply (M N : Matrix σ σ R) (p : MvPolynomial σ R) :
    linearSubst (M * N) p = linearSubst N (linearSubst M p) := by
  rw [linearSubst_mul, AlgHom.comp_apply]

/-- The linear change of variables by an invertible matrix `M`, as an `R`-algebra automorphism
whose inverse is the change of variables by `M⁻¹`. -/
noncomputable def linearSubstAlgEquiv [DecidableEq σ] (M : GL σ R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (linearSubst M.val) (linearSubst M⁻¹.val)
    (by rw [← linearSubst_mul, Units.inv_mul, linearSubst_one])
    (by rw [← linearSubst_mul, Units.mul_inv, linearSubst_one])

@[simp]
theorem linearSubstAlgEquiv_apply [DecidableEq σ] (M : GL σ R) (p : MvPolynomial σ R) :
    linearSubstAlgEquiv M p = linearSubst M.val p :=
  (rfl)

@[simp]
theorem toAlgHom_linearSubstAlgEquiv [DecidableEq σ] (M : GL σ R) :
    (linearSubstAlgEquiv M : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) = linearSubst M.val :=
  (rfl)

@[simp]
theorem linearSubstAlgEquiv_symm [DecidableEq σ] (M : GL σ R) :
    (linearSubstAlgEquiv M).symm = linearSubstAlgEquiv M⁻¹ :=
  (rfl)

/-- The change of variables along the identity matrix is the identity. -/
@[simp]
theorem linearSubstAlgEquiv_one [DecidableEq σ] :
    linearSubstAlgEquiv (1 : GL σ R) = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ by simp

/-- The change of variables along `M * N` is the change along `M` followed by the change along
`N`, matching `linearSubst_mul`. -/
theorem linearSubstAlgEquiv_mul [DecidableEq σ] (M N : GL σ R) :
    linearSubstAlgEquiv (M * N) = (linearSubstAlgEquiv M).trans (linearSubstAlgEquiv N) :=
  AlgEquiv.ext fun p ↦ by simp [linearSubst_mul_apply]

/-- A linear change of variables by an invertible matrix is surjective. -/
theorem linearSubst_surjective [DecidableEq σ] (M : GL σ R) :
    Function.Surjective (linearSubst M.val) :=
  (linearSubstAlgEquiv M).surjective

/-- A linear change of variables preserves homogeneity. -/
theorem IsHomogeneous.linearSubst {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (M : Matrix σ σ R) : (MvPolynomial.linearSubst M p).IsHomogeneous n := by
  rw [linearSubst_eq_aeval, ← one_mul n]
  exact hp.aeval _ fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (M i j) j

/-- Rescaling the matrix by `c` rescales a form of degree `n` by `cⁿ`. -/
theorem IsHomogeneous.linearSubst_smul {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (c : R) (M : Matrix σ σ R) :
    MvPolynomial.linearSubst (c • M) p = c ^ n • MvPolynomial.linearSubst M p := by
  simpa only [linearSubst_eq_aeval, Pi.smul_def, Finset.smul_sum, Matrix.smul_apply,
    smul_eq_mul, smul_eq_C_mul, map_mul, mul_assoc] using
    hp.aeval_smul_of_algebra (S := R) (A := MvPolynomial σ R) (fun i ↦ ∑ j, C (M i j) * X j) c

/-- On forms of degree `n`, negating the matrix multiplies by `(-1)ⁿ`. -/
theorem IsHomogeneous.linearSubst_neg {R : Type*} [CommRing R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (M : Matrix σ σ R) :
    MvPolynomial.linearSubst (-M) p = (-1 : R) ^ n • MvPolynomial.linearSubst M p := by
  rw [← neg_one_smul R M, hp.linearSubst_smul]

/-- A linear change of variables commutes with taking homogeneous components. -/
theorem homogeneousComponent_linearSubst (M : Matrix σ σ R) (n : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent n (linearSubst M p) = linearSubst M (homogeneousComponent n p) :=
  weightedHomogeneousComponent_aeval (w := 1)
    (fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (M i j) j) p n

/-- Linear substitution does not increase the total degree of a multivariate polynomial. -/
theorem totalDegree_linearSubst_le (M : Matrix σ σ R) (p : MvPolynomial σ R) :
    (linearSubst M p).totalDegree ≤ p.totalDegree := by
  rw [linearSubst_eq_aeval]
  refine (totalDegree_aeval_le (D := 1) p fun i _ ↦ ?_).trans_eq (mul_one _)
  exact (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (M i j) j).totalDegree_le

/-- A linear change of variables by an invertible matrix preserves the total degree. -/
@[simp]
theorem totalDegree_linearSubst [DecidableEq σ] (M : GL σ R) (p : MvPolynomial σ R) :
    (linearSubst M.val p).totalDegree = p.totalDegree := by
  refine (totalDegree_linearSubst_le _ p).antisymm ?_
  calc p.totalDegree = ((linearSubstAlgEquiv M).symm (linearSubstAlgEquiv M p)).totalDegree := by
        rw [AlgEquiv.symm_apply_apply]
    _ ≤ (linearSubst M.val p).totalDegree := by
        rw [linearSubstAlgEquiv_symm, linearSubstAlgEquiv_apply, linearSubstAlgEquiv_apply]
        exact totalDegree_linearSubst_le _ _

/-- A linear change of variables whose determinant is a nonzerodivisor is injective over any
commutative ring. -/
theorem linearSubst_injective_of_det_mem_nonZeroDivisors [DecidableEq σ] {R : Type*}
    [CommRing R] {M : Matrix σ σ R} (hM : M.det ∈ nonZeroDivisors R) :
    Function.Injective (linearSubst M) := by
  intro p q hpq
  have hres : rescale (fun _ ↦ M.det) p = rescale (fun _ ↦ M.det) q := by
    rw [← linearSubst_diagonal, ← Matrix.smul_one_eq_diagonal, ← Matrix.mul_adjugate M,
      linearSubst_mul_apply, linearSubst_mul_apply, hpq]
  ext n
  have hcoeff := congrArg (fun r : MvPolynomial σ R ↦ r.coeff n) hres
  simp only [coeff_rescale] at hcoeff
  have hprod : (n.prod fun _ k ↦ M.det ^ k) ∈ nonZeroDivisors R :=
    prod_mem fun _ _ ↦ pow_mem hM _
  rw [← sub_eq_zero]
  exact (mem_nonZeroDivisors_iff_left.mp hprod) _ (by rw [mul_sub, sub_eq_zero, hcoeff])

/-- A linear change of variables with nonzero determinant is injective over any integral domain. -/
theorem linearSubst_injective [DecidableEq σ] {R : Type*} [CommRing R] [IsDomain R]
    {M : Matrix σ σ R} (hM : M.det ≠ 0) : Function.Injective (linearSubst M) :=
  linearSubst_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hM)

/-- An invertible substitution can send any chosen variable to a linear form with a unit
coefficient. -/
theorem IsHomogeneous.exists_linearSubst_X_eq_of_isUnit {R : Type*} [CommRing R] [DecidableEq σ]
    {l : MvPolynomial σ R} (hl : l.IsHomogeneous 1) {j : σ}
    (hj : IsUnit (l.coeff (Finsupp.single j 1))) (i : σ) :
    ∃ M : Matrix.GeneralLinearGroup σ R, MvPolynomial.linearSubst M.val (X i) = l := by
  have hl' : l ∈ Submodule.span R (Set.range (X : σ → MvPolynomial σ R)) := by
    rwa [← homogeneousSubmodule_one_eq_span_X]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hl'
  have hu : IsUnit (c j) := by
    simpa [← hc, coeff_sum, coeff_X, Finsupp.single_left_inj] using hj
  obtain ⟨A, hA, hrow⟩ := Matrix.exists_isUnit_det_row_eq i hu
  refine ⟨Matrix.GeneralLinearGroup.mk'' A hA, ?_⟩
  simpa only [Matrix.GeneralLinearGroup.val_mk'', linearSubst_X, hrow, smul_eq_C_mul] using hc

/-- Every nonzero linear form over a field is the image of any chosen variable under an
invertible substitution. -/
theorem IsHomogeneous.exists_linearSubst_X_eq {k : Type*} [Field k] [DecidableEq σ]
    {l : MvPolynomial σ k} (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) (i : σ) :
    ∃ M : Matrix.GeneralLinearGroup σ k, MvPolynomial.linearSubst M.val (X i) = l := by
  obtain ⟨j, hj⟩ := hl.exists_coeff_single_ne_zero hl0
  exact hl.exists_linearSubst_X_eq_of_isUnit (isUnit_iff_ne_zero.2 hj) i

/-- The quotient by the pullback of an ideal `I` along an invertible linear change of variables
`M` is isomorphic to the quotient by `I`: the class of `p` goes to the class of
`linearSubst M p`. -/
noncomputable def _root_.Ideal.quotientComapLinearSubstEquiv [DecidableEq σ] {R : Type*}
    [CommRing R] (I : Ideal (MvPolynomial σ R)) (M : GL σ R) :
    (MvPolynomial σ R ⧸ I.comap (linearSubst M.val : MvPolynomial σ R →+* MvPolynomial σ R)) ≃ₐ[R]
      MvPolynomial σ R ⧸ I :=
  Ideal.quotientEquivAlg _ _ (linearSubstAlgEquiv M)
    (Ideal.map_comap_of_surjective _ (linearSubst_surjective M) I).symm

@[simp]
theorem _root_.Ideal.quotientComapLinearSubstEquiv_mk [DecidableEq σ] {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial σ R)) (M : GL σ R) (p : MvPolynomial σ R) :
    I.quotientComapLinearSubstEquiv M (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk I (linearSubst M.val p) :=
  (rfl)

@[simp]
theorem _root_.Ideal.quotientComapLinearSubstEquiv_symm_mk [DecidableEq σ] {R : Type*}
    [CommRing R] (I : Ideal (MvPolynomial σ R)) (M : GL σ R) (p : MvPolynomial σ R) :
    (I.quotientComapLinearSubstEquiv M).symm (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk _ (linearSubst M⁻¹.val p) :=
  (rfl)

variable (σ R) in
/-- The linear changes of variables restricted to the forms of degree `n`, as a representation
of the opposite matrix monoid: `op M` acts by `p ↦ linearSubst M p`. -/
noncomputable def linearSubstRep [DecidableEq σ] (n : ℕ) :
    Representation R (Matrix σ σ R)ᵐᵒᵖ (homogeneousSubmodule σ R n) where
  toFun M := (linearSubst M.unop).toLinearMap.restrict fun _ hp ↦ IsHomogeneous.linearSubst hp _
  map_one' := LinearMap.ext fun p ↦ Subtype.ext <| by simp
  map_mul' M N := LinearMap.ext fun p ↦ Subtype.ext <| linearSubst_mul_apply _ _ _

@[simp]
theorem coe_linearSubstRep_apply [DecidableEq σ] {n : ℕ} (M : (Matrix σ σ R)ᵐᵒᵖ)
    (p : homogeneousSubmodule σ R n) :
    (linearSubstRep σ R n M p : MvPolynomial σ R) = linearSubst M.unop p :=
  (rfl)

end MvPolynomial

/-- For a linear map, precomposition is the linear change of variables by its matrix. -/
theorem LinearMap.compMvPolynomial_toAffineMap {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (f : (σ → R) →ₗ[R] (σ → R)) :
    f.toAffineMap.compMvPolynomial = MvPolynomial.linearSubst (LinearMap.toMatrix' f) := by
  ext i
  simp [AffineMap.toMvPolynomial_eq_sum, LinearMap.toMatrix'_apply]

namespace TauCeti

open _root_.MvPolynomial

section Action

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The substitution of standard vectors by a square matrix `g`: the variable `X j`, the `j`-th
standard vector, goes to its image `∑ᵢ gᵢⱼ X i` under `g`. In two variables the matrix
`!![a, b; c, d]` substitutes `X 0 ↦ a X 0 + c X 1` and `X 1 ↦ b X 0 + d X 1`. -/
noncomputable def polynomialAction (g : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  linearSubst gᵀ

/-- The substitution of standard vectors is the change of variables along the transpose. -/
theorem polynomialAction_eq_linearSubst_transpose (g : Matrix σ σ R) :
    polynomialAction g = linearSubst gᵀ :=
  (rfl)

@[simp]
theorem polynomialAction_X (g : Matrix σ σ R) (j : σ) :
    polynomialAction g (X j) = ∑ i, C (g i j) * X i := by
  simp [polynomialAction_eq_linearSubst_transpose]

@[simp]
theorem polynomialAction_one [DecidableEq σ] :
    polynomialAction (1 : Matrix σ σ R) = AlgHom.id R _ := by
  simp [polynomialAction_eq_linearSubst_transpose]

/-- The substitution of standard vectors is a left action of the matrix monoid. -/
theorem polynomialAction_mul (g h : Matrix σ σ R) :
    polynomialAction (g * h) = (polynomialAction g).comp (polynomialAction h) := by
  rw [polynomialAction_eq_linearSubst_transpose, transpose_mul, linearSubst_mul]
  rfl

theorem polynomialAction_mul_apply (g h : Matrix σ σ R) (p : MvPolynomial σ R) :
    polynomialAction (g * h) p = polynomialAction g (polynomialAction h p) := by
  rw [polynomialAction_mul, AlgHom.comp_apply]

/-- Changing the coefficients commutes with the substitution of standard vectors, after mapping
the matrix entries; the analogue of `MvPolynomial.map_linearSubst`. -/
theorem map_polynomialAction {S : Type*} [CommSemiring S] (f : R →+* S) (g : Matrix σ σ R)
    (p : MvPolynomial σ R) :
    map f (polynomialAction g p) = polynomialAction (g.map f) (map f p) := by
  rw [polynomialAction_eq_linearSubst_transpose, polynomialAction_eq_linearSubst_transpose,
    map_linearSubst, transpose_map]

/-- On linear forms the substitution of standard vectors is matrix-vector multiplication of the
coefficient vector: the linear form with coefficients `v` goes to the one with coefficients
`g *ᵥ v`. -/
theorem polynomialAction_sum_C_mul_X (g : Matrix σ σ R) (v : σ → R) :
    polynomialAction g (∑ j, C (v j) * X j) = ∑ i, C ((g *ᵥ v) i) * X i := by
  simp only [map_sum, map_mul, polynomialAction_X, algHom_C, algebraMap_eq, Finset.mul_sum,
    mulVec, dotProduct, map_sum C, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The substitution of standard vectors turns a monomial `r ∏ⱼ Xⱼ ^ βⱼ` into `r` times the product
over `j` of the `βⱼ`-th power of the linear form `∑ᵢ gᵢⱼ Xᵢ`, the image of `Xⱼ`. -/
theorem _root_.Matrix.polynomialAction_monomial (g : Matrix σ σ R) (β : σ →₀ ℕ) (r : R) :
    polynomialAction g (monomial β r) = C r * ∏ j, (∑ i, C (g i j) * X i) ^ β j := by
  rw [polynomialAction_eq_linearSubst_transpose, linearSubst_eq_aeval, aeval_monomial,
    algebraMap_eq, Finsupp.prod_pow]
  simp only [transpose_apply]

/-- A diagonal matrix rescales each variable by its diagonal entry. -/
theorem polynomialAction_diagonal [DecidableEq σ] (t : σ → R) :
    polynomialAction (diagonal t) = rescale t := by
  rw [polynomialAction_eq_linearSubst_transpose, diagonal_transpose, linearSubst_diagonal]

/-- The substitution of standard vectors preserves homogeneity. -/
theorem _root_.MvPolynomial.IsHomogeneous.polynomialAction {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (g : Matrix σ σ R) :
    (TauCeti.polynomialAction g p).IsHomogeneous n :=
  hp.linearSubst gᵀ

/-- The scalar matrix `c` multiplies a form of degree `n` by `cⁿ` under the substitution of
standard vectors. -/
theorem _root_.MvPolynomial.IsHomogeneous.polynomialAction_scalar [DecidableEq σ]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (c : R) :
    TauCeti.polynomialAction (Matrix.scalar σ c) p = c ^ n • p := by
  rw [polynomialAction_eq_linearSubst_transpose, Matrix.scalar_apply, diagonal_transpose,
    ← smul_one_eq_diagonal, hp.linearSubst_smul, linearSubst_one, AlgHom.id_apply]

/-- The substitution of standard vectors commutes with taking homogeneous components. -/
theorem homogeneousComponent_polynomialAction (g : Matrix σ σ R) (n : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent n (polynomialAction g p) = polynomialAction g (homogeneousComponent n p) :=
  homogeneousComponent_linearSubst gᵀ n p

/-- Evaluating `polynomialAction g p` at `x` is evaluating `p` at `gᵀ *ᵥ x`. -/
theorem eval_polynomialAction (g : Matrix σ σ R) (x : σ → R) (p : MvPolynomial σ R) :
    eval x (polynomialAction g p) = eval (gᵀ *ᵥ x) p :=
  eval_linearSubst gᵀ x p

variable (σ R) in
/-- The substitution of standard vectors restricted to the forms of degree `d`, as a
representation of the general linear group. -/
noncomputable def polynomialRep [DecidableEq σ] (d : ℕ) :
    Representation R (GL σ R) (homogeneousSubmodule σ R d) :=
  (linearSubstRep σ R d).comp ((transposeRingEquiv σ R).toMonoidHom.comp (Units.coeHom _))

@[simp]
theorem coe_polynomialRep_apply [DecidableEq σ] {d : ℕ} (g : GL σ R)
    (p : homogeneousSubmodule σ R d) :
    (polynomialRep σ R d g p : MvPolynomial σ R) = polynomialAction (g : Matrix σ σ R) p := by
  simp [polynomialRep, polynomialAction_eq_linearSubst_transpose]

/-- Substituting standard vectors by a block diagonal matrix acts on each block separately. -/
theorem polynomialAction_blockDiagonal_X {m o S : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    [CommSemiring S] (M : o → Matrix m m S) (c : m) (s : o) :
    polynomialAction (Matrix.blockDiagonal M) (X (c, s)) = ∑ b, C (M s b c) * X (b, s) := by
  rw [polynomialAction_X, Fintype.sum_prod_type_right, Finset.sum_eq_single s]
  · simp [Matrix.blockDiagonal_apply_eq]
  · intro s' _ hs'
    simp [Matrix.blockDiagonal_apply_ne _ _ _ hs']
  · simp

/-- Substituting standard vectors by a block diagonal matrix acts on polynomials in a single
block's variables through that block. -/
theorem polynomialAction_blockDiagonal_rename {m o S : Type*} [Fintype m] [Fintype o]
    [DecidableEq o] [CommSemiring S] (M : o → Matrix m m S) (s : o) (g : MvPolynomial m S) :
    polynomialAction (Matrix.blockDiagonal M) (MvPolynomial.rename (fun i : m ↦ (i, s)) g) =
      MvPolynomial.rename (fun i : m ↦ (i, s)) (polynomialAction (M s) g) := by
  have h : (polynomialAction (Matrix.blockDiagonal M)).comp
        (MvPolynomial.rename (fun i : m ↦ (i, s))) =
      (MvPolynomial.rename (fun i : m ↦ (i, s))).comp (polynomialAction (M s)) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, polynomialAction_blockDiagonal_X,
        polynomialAction_X, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, rename_C, rename_X]
  exact AlgHom.congr_fun h g

/-- The coefficients of the image of a monomial under a block diagonal substitution are the
products over the blocks `s` of the coefficients at the slices of the exponents in block `s`. -/
theorem coeff_polynomialAction_blockDiagonal_monomial {m o S : Type*} [Fintype m] [Fintype o]
    [DecidableEq o] [CommSemiring S] (M : o → Matrix m m S) (α β : m × o →₀ ℕ) :
    (polynomialAction (Matrix.blockDiagonal M) (monomial β 1)).coeff α =
      ∏ s : o, (polynomialAction (M s)
        (monomial (Finsupp.equivFunOnFinite.symm fun i : m ↦ β (i, s)) 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i : m ↦ α (i, s)) := by
  have hcurry (s : o) : (β.mapDomain Prod.swap).curry s =
      Finsupp.equivFunOnFinite.symm fun i : m ↦ β (i, s) := by
    ext i
    rw [Finsupp.curry_apply, ← Prod.swap_prod_mk,
      Finsupp.mapDomain_apply_of_injective Prod.swap_injective,
      Finsupp.equivFunOnFinite_symm_apply_apply]
  have hmono : (monomial β (1 : S)) = ∏ s : o, MvPolynomial.rename (fun i : m ↦ (i, s))
      (monomial (Finsupp.equivFunOnFinite.symm fun i : m ↦ β (i, s)) 1) := by
    have h := congrArg (rename Prod.swap)
      (MvPolynomial.monomial_eq_prod_rename_curry (R := S) (β.mapDomain Prod.swap))
    rw [rename_monomial, ← Finsupp.mapDomain_comp, Prod.swap_swap_eq, Finsupp.mapDomain_id,
      map_prod] at h
    simpa only [rename_rename, hcurry, Function.comp_def, Prod.swap_prod_mk] using h
  rw [hmono, map_prod]
  simp_rw [polynomialAction_blockDiagonal_rename]
  let e : m × o ≃ Σ _ : o, m := (Equiv.prodComm m o).trans (Equiv.sigmaEquivProd o m).symm
  have he (i : m) (s : o) : e (i, s) = ⟨s, i⟩ := by simp [e]
  have he' (s : o) : ⇑e ∘ (fun i : m ↦ (i, s)) = Sigma.mk (β := fun _ : o ↦ m) s := by
    funext i; rw [Function.comp_apply, he]
  rw [← MvPolynomial.coeff_rename_mapDomain e e.injective, map_prod]
  simp_rw [rename_rename, he']
  rw [MvPolynomial.coeff_prod_rename]
  refine Finset.prod_congr rfl fun s _ ↦ congrArg _ (Finsupp.ext fun i ↦ ?_)
  rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, ← he, Finsupp.mapDomain_apply_of_injective
    e.injective, Finsupp.equivFunOnFinite_symm_apply_apply]

/-- The block diagonal matrix of identity matrices acts trivially. -/
@[simp]
theorem polynomialAction_blockDiagonal_one {m o S : Type*} [Fintype m] [Fintype o] [DecidableEq m]
    [DecidableEq o] [CommSemiring S] :
    polynomialAction (Matrix.blockDiagonal fun _ : o ↦ (1 : Matrix m m S)) = AlgHom.id S _ := by
  rw [show (Matrix.blockDiagonal fun _ : o ↦ (1 : Matrix m m S)) = 1 from Matrix.blockDiagonal_one,
    polynomialAction_one]

/-- Substituting standard vectors does not raise the total degree. -/
theorem totalDegree_polynomialAction_le {σ S : Type*} [Fintype σ] [CommSemiring S]
    (g : Matrix σ σ S) (p : MvPolynomial σ S) :
    (polynomialAction g p).totalDegree ≤ p.totalDegree := by
  rw [polynomialAction_eq_linearSubst_transpose]
  exact totalDegree_linearSubst_le _ p

end Action

end TauCeti

namespace Matrix

section PolynomialActionGraded

open TauCeti

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The substitution of standard vectors `TauCeti.polynomialAction g`, as a graded ring
homomorphism for the grading of the polynomial ring by total degree. -/
noncomputable def polynomialActionGraded (g : Matrix σ σ R) :
    MvPolynomial.homogeneousSubmodule σ R →+*ᵍ MvPolynomial.homogeneousSubmodule σ R where
  __ := (polynomialAction g).toRingHom
  map_mem hp := hp.polynomialAction g

/-- The graded substitution has the same value as the polynomial action. -/
@[simp]
theorem polynomialActionGraded_apply (g : Matrix σ σ R) (p : MvPolynomial σ R) :
    g.polynomialActionGraded p = polynomialAction g p := (rfl)

/-- Inverse matrices give inverse graded substitutions. -/
theorem GeneralLinearGroup.polynomialActionGraded_inv_apply [DecidableEq σ] (g : GL σ R)
    (p : MvPolynomial σ R) :
    ((g⁻¹ : GL σ R) : Matrix σ σ R).polynomialActionGraded
      ((g : Matrix σ σ R).polynomialActionGraded p) = p := by
  simp only [polynomialActionGraded_apply, ← polynomialAction_mul_apply,
    Units.inv_mul, polynomialAction_one, AlgHom.id_apply]

end PolynomialActionGraded

/-- The linear polynomial associated to row `i` of `A` is the sum of its entries times
the corresponding variables. -/
theorem toMvPolynomial_eq_sum_smul_X {σ τ R : Type*} [CommSemiring R]
    [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    A.toMvPolynomial i = ∑ j, A i j • MvPolynomial.X j := by
  -- Mathlib defines the row polynomial using monomials rather than scalar multiples.
  simp only [toMvPolynomial, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_X_eq_monomial]

/-- Every row of the matrix whose rows all equal the basis vector `Pi.single j 1` gives the
coordinate variable `X j`. -/
@[simp]
theorem toMvPolynomial_replicateRow_single {ι τ R : Type*} [CommSemiring R] [Fintype τ]
    [DecidableEq τ] (j : τ) :
    (replicateRow ι (Pi.single j (1 : R))).toMvPolynomial = fun _ ↦ MvPolynomial.X j := by
  ext1 k
  simp [toMvPolynomial_eq_sum_smul_X, Pi.single_apply]

/-- The partial derivative of row `i` of `A` in variable `j` is the constant polynomial
with value `A i j`. -/
@[simp]
theorem pderiv_toMvPolynomial {σ τ R : Type*} [CommSemiring R]
    [Fintype τ] (A : Matrix σ τ R) (i : σ) (j : τ) :
    MvPolynomial.pderiv j (A.toMvPolynomial i) = MvPolynomial.C (A i j) := by
  classical
  rw [A.toMvPolynomial_eq_sum_smul_X, map_sum, Finset.sum_eq_single j]
  · rw [Derivation.map_smul, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
  · intro k _ hkj
    simp only [Derivation.map_smul, MvPolynomial.pderiv_X_of_ne hkj, smul_zero]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Substituting the linear forms `∑ⱼ Aᵢⱼ Xⱼ` given by the rows of a rectangular matrix `A` into
`p` gives the polynomial `x ↦ p(A x)`: this is the pullback of polynomial functions along the
linear map `A`, generalizing `MvPolynomial.eval_linearSubst` to rectangular matrices. -/
theorem eval_aeval_toMvPolynomial {m n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) (x : n → R) (p : MvPolynomial m R) :
    MvPolynomial.eval x (MvPolynomial.aeval A.toMvPolynomial p) = MvPolynomial.eval (A *ᵥ x) p := by
  have hpt : (fun i ↦ MvPolynomial.eval x (A.toMvPolynomial i)) = A *ᵥ x :=
    funext (A.toMvPolynomial_eval_eq_apply · x)
  rw [← hpt]
  simpa only [MvPolynomial.aeval_eq_eval] using
    MvPolynomial.comp_aeval_apply (f := A.toMvPolynomial) (MvPolynomial.aeval x) p

end Matrix

/-- The partial derivative of the polynomial of an affine functional `ℓ` in the variable `j` is
the constant `ℓ.linear (Pi.single j 1)`. -/
@[simp]
theorem AffineMap.pderiv_toMvPolynomial {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (ℓ : (σ → R) →ᵃ[R] R) (j : σ) :
    MvPolynomial.pderiv j ℓ.toMvPolynomial = MvPolynomial.C (ℓ.linear (Pi.single j 1)) := by
  simp [AffineMap.toMvPolynomial_eq_sum, MvPolynomial.pderiv_X, Pi.single_apply]

namespace MvPolynomial

/-- Substituting the rows of a square matrix `M` as linear forms is the linear change of
variables `MvPolynomial.linearSubst M`. -/
theorem aeval_toMvPolynomial_eq_linearSubst {σ R : Type*} [CommSemiring R] [Fintype σ]
    (M : Matrix σ σ R) :
    aeval M.toMvPolynomial = linearSubst M :=
  algHom_ext fun i ↦ by simp [M.toMvPolynomial_eq_sum_smul_X, smul_eq_C_mul]

end MvPolynomial
