/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Jacobian matrices of polynomial families at a point

For a family of polynomials `p : ι → MvPolynomial σ R` and a point `v : σ → R`, the matrix
`TauCeti.jacobiMatrixAt p v` has `(i, j)` entry `∂(p i)/∂X_j` evaluated at `v`; as a linear map
it is `(jacobiMatrixAt p v).mulVecLin : (σ → R) →ₗ[R] ι → R`. When every `p i` is homogeneous
and `v ≠ 0`, this is the cone Jacobian `J_p(v)` of the projective zero locus of `p`, whose rank
at the points of that locus governs its smoothness. Full rank means that
`(jacobiMatrixAt p v).mulVec` is surjective; over a field this says that the rank is the number
of equations, by Mathlib's `Matrix.mulVec_surjective_iff_rank_eq_card`.

This file proves the basic properties of this rank on the cone over the zero locus. Euler's
identity puts the radial direction `v` in the kernel at a zero, so the rank is less than the
number of variables, and full rank forces fewer equations than variables. Rescaling the point
multiplies each row by a power of the scalar, so the rank depends only on the projective point.
In the standard affine chart where coordinate `i` is one, the Jacobian of the dehomogenized
equations is the cone Jacobian with column `i` deleted. At a zero, Euler's identity writes that
column in terms of the others, so the chart Jacobian at the coordinate ratios has the same image
and rank as the cone Jacobian at the homogeneous coordinates. In particular full rank can be
tested in any standard chart containing the point, and the answer is independent of the chart.

For a square family `p : σ → MvPolynomial σ R`, the Jacobian determinant `TauCeti.jacobian p` is
the polynomial `det (∂(p i)/∂X_j)`. Its value at a point is the determinant of the Jacobian
matrix there, it commutes with change of coefficients, and reordering the equations changes it
by a sign. Inverting it on the zero locus of `p` gives the Jacobian-open algebra of the system.
From any family of equations whose gradients at a point span, after a ring homomorphism to a
field, one can select as many equations as variables with Jacobian determinant nonzero there.

Joining two families stacks their Jacobian matrices, so full rank of the joined family forces
full rank of each part, and a family of linear forms
`Matrix.toMvPolynomial M` has the constant Jacobian matrix `M`. So adding the equation of a
hyperplane `ℓ = 0` to a family of full rank at `v` keeps the rank full exactly when `ℓ` is not a
linear combination of the rows of `J_p(v)`, the gradients of the equations: this is the
transversality test for hyperplane sections.

The Jacobian matrix is also the infinitesimal part of evaluation at a dual-number point: evaluating
`p` at `v + ε w` with `ε² = 0` gives `p(v) + ε J_p(v) w`. This turns the computation of a
Jacobian into a computation of values, which is convenient when `p` is built from matrix
products, as the multiplicativity of evaluation then replaces the Leibniz rule.

## Main results

* `TauCeti.jacobiMatrixAt_mulVec_self`: Euler's identity `J_p(v) v = (d_i p_i(v))_i`.
* `TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval`: `p(v + ε w) = p(v) + ε J_p(v) w` over
  the dual numbers, from `MvPolynomial.aeval_inl_add_inr`.
* `TauCeti.jacobiMatrixAt_smul`: `J_p(t • v) = diag(t ^ (d_i - 1)) J_p(v)`.
* `TauCeti.matrixOf_pderiv_aeval`, `TauCeti.jacobian_aeval`: the chain rule, the Jacobian matrix
  of a substitution is a product of Jacobian matrices, and likewise for determinants; with
  `TauCeti.jacobian_X`, the Jacobian determinant of the identity substitution is one.
* `TauCeti.jacobiMatrixAt_zero`: at the origin the Jacobian matrix is the matrix of linear
  coefficients.
* `TauCeti.exists_perm_degree_eq_of_det_jacobiMatrixAt_zero_ne_zero`: a nonzero determinant
  at the origin matches the degrees of a weighted homogeneous family with the variable weights.
* `TauCeti.eval_jacobian`, `TauCeti.aeval_jacobian`, `TauCeti.map_jacobian`: the Jacobian
  determinant evaluates to the determinant of the evaluated partial derivatives and commutes
  with change of coefficients.
* `TauCeti.exists_map_aeval_jacobian_comp_ne_zero`: equations with spanning gradients at a point
  contain a square subsystem with nonzero Jacobian determinant there.
* `TauCeti.rank_jacobiMatrixAt_eq_of_mk_eq_mk`,
  `TauCeti.mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk`: the rank, and so whether it is
  full, depends only on the projective point.
* `TauCeti.jacobiMatrixAt_dehomogenize`: the chart Jacobian is a submatrix of the cone Jacobian.
* `TauCeti.range_mulVecLin_jacobiMatrixAt_dehomogenize`,
  `TauCeti.rank_jacobiMatrixAt_dehomogenize_div`: at a zero, the chart Jacobian and the cone
  Jacobian have the same image and the same rank.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_dehomogenize_iff`: at a zero, the chart Jacobian is
  onto exactly when the cone Jacobian is.
* `TauCeti.rank_jacobiMatrixAt_lt_card`,
  `TauCeti.card_lt_card_of_mulVec_surjective_jacobiMatrixAt`: at a nonzero zero, the rank is less
  than the number of variables, so full rank needs fewer equations than variables.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero`: a single equation
  has full rank exactly where some partial derivative does not vanish.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_sub_C`: the level set `f = c` of a homogeneous `f`
  of degree `d` is smooth when `d * c` is a unit.
* `TauCeti.jacobiMatrixAt_sumElim`, `TauCeti.jacobiMatrixAt_toMvPolynomial`: the Jacobian
  matrix of a joined family is stacked, and that of a family of linear forms is its matrix
  by `Matrix.pderiv_toMvPolynomial`.
* `TauCeti.jacobiMatrixAt_aeval_toMvPolynomial`: the chain rule `J_{p ∘ A}(v) = J_p(A v) A` for a
  linear substitution.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_aeval_toMvPolynomial`,
  `TauCeti.mulVec_surjective_jacobiMatrixAt_rep_aeval_toMvPolynomial`: full rank, of the affine
  and of the cone Jacobian, is invariant under linear changes of coordinates.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_of_sumElim`: if a joined family has full rank, so
  does its first part.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_sumElim_toMvPolynomial_iff`: adding the equation of
  the hyperplane `ℓ = 0` to a family of full rank keeps full rank exactly when `ℓ` is not a
  combination of the rows of the Jacobian matrix.

## References

* W. Fulton, *Algebraic Curves*, Chapter 5, Section 1, for the single-equation chart criterion
  that the chart comparison here extends to families.
* J. Harris, *Algebraic Geometry: A First Course*, Lecture 14, for the projective Jacobian
  criterion.
-/

public section

namespace TauCeti

open MvPolynomial Matrix

variable {R σ ι : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The Jacobian matrix of a family of polynomials `p` at a point `v`: its `(i, j)` entry is the
partial derivative of `p i` in the variable `X_j`, evaluated at `v`. For homogeneous `p` and
`v ≠ 0` this is the cone Jacobian of the projective zero locus of `p`. -/
noncomputable def jacobiMatrixAt (p : ι → MvPolynomial σ R) (v : σ → R) : Matrix ι σ R :=
  Matrix.of fun i j ↦ eval v (pderiv j (p i))

@[simp]
theorem jacobiMatrixAt_apply (p : ι → MvPolynomial σ R) (v : σ → R) (i : ι) (j : σ) :
    jacobiMatrixAt p v i j = eval v (pderiv j (p i)) := (rfl)

/-- The Jacobian matrix of the union of two families of equations stacks their Jacobian
matrices. -/
@[simp]
theorem jacobiMatrixAt_sumElim {κ : Type*} (p : ι → MvPolynomial σ R) (q : κ → MvPolynomial σ R)
    (v : σ → R) :
    jacobiMatrixAt (Sum.elim p q) v = (jacobiMatrixAt p v).fromRows (jacobiMatrixAt q v) := by
  ext (i | i) j <;> simp

/-- The Jacobian matrix of the family of linear forms `Matrix.toMvPolynomial M` is `M` at every
point. -/
@[simp]
theorem jacobiMatrixAt_toMvPolynomial [Fintype σ] (M : Matrix ι σ R) (v : σ → R) :
    jacobiMatrixAt M.toMvPolynomial v = M := by
  ext i j
  simp only [jacobiMatrixAt_apply, Matrix.pderiv_toMvPolynomial, eval_C]

/-- **The chain rule for Jacobian matrices.** Substituting `f` for the variables of a family `g`
multiplies Jacobian matrices: the matrix `(∂(g i)(f)/∂Y_j)` is the product of `g`'s Jacobian
matrix with `f` substituted into its entries and `f`'s Jacobian matrix. -/
theorem matrixOf_pderiv_aeval {τ : Type*} [Fintype σ] (f : σ → MvPolynomial τ R)
    (g : ι → MvPolynomial σ R) :
    (Matrix.of fun i j ↦ pderiv j (aeval f (g i))) =
      (Matrix.of fun i k ↦ aeval f (pderiv k (g i))) * Matrix.of fun k j ↦ pderiv j (f k) := by
  ext i j
  simp [Matrix.mul_apply, pderiv_aeval]

/-- **The chain rule for a linear substitution.** Substituting for the variables of `p` the linear
forms given by the rows of a matrix `A` multiplies the Jacobian matrix on the right by `A`: the
Jacobian matrix of `x ↦ p (A x)` at `v` is `J_p(A v) A`. -/
theorem jacobiMatrixAt_aeval_toMvPolynomial {τ : Type*} [Fintype σ] [Fintype τ]
    (p : ι → MvPolynomial σ R) (A : Matrix σ τ R) (v : τ → R) :
    jacobiMatrixAt (fun k ↦ aeval A.toMvPolynomial (p k)) v = jacobiMatrixAt p (A *ᵥ v) * A := by
  ext k j
  simpa [Matrix.mul_apply, eval_aeval_toMvPolynomial] using
    congrArg (eval v) (congrFun₂ (matrixOf_pderiv_aeval A.toMvPolynomial p) k j)

/-- **Full rank survives a surjective linear substitution.** If `A` is onto and the Jacobian matrix
of `p` is onto at `A v`, then the Jacobian matrix of `x ↦ p (A x)` is onto at `v`, by the chain
rule `TauCeti.jacobiMatrixAt_aeval_toMvPolynomial`. -/
theorem mulVec_surjective_jacobiMatrixAt_aeval_toMvPolynomial {τ : Type*} [Fintype σ] [Fintype τ]
    {p : ι → MvPolynomial σ R} {A : Matrix σ τ R} (hA : A.mulVec.Surjective) {v : τ → R}
    (h : (jacobiMatrixAt p (A *ᵥ v)).mulVec.Surjective) :
    (jacobiMatrixAt (fun k ↦ aeval A.toMvPolynomial (p k)) v).mulVec.Surjective := by
  rw [jacobiMatrixAt_aeval_toMvPolynomial]
  intro y
  obtain ⟨w, hw⟩ := h y
  obtain ⟨u, rfl⟩ := hA w
  exact ⟨u, by rw [← mulVec_mulVec, hw]⟩

/-- If the Jacobian matrix of the joined family `Sum.elim p q` is onto at `v`, then so is the
Jacobian matrix of `p`: its rows are among the rows of the joined family. -/
theorem mulVec_surjective_jacobiMatrixAt_of_sumElim [Fintype σ] {κ : Type*}
    {p : ι → MvPolynomial σ R} {q : κ → MvPolynomial σ R} {v : σ → R}
    (h : (jacobiMatrixAt (Sum.elim p q) v).mulVec.Surjective) :
    (jacobiMatrixAt p v).mulVec.Surjective := fun y ↦ by
  obtain ⟨x, hx⟩ := h (Sum.elim y 0)
  refine ⟨x, funext fun m ↦ ?_⟩
  simpa [Matrix.fromRows_mulVec] using congr_fun hx (Sum.inl m)

/-- **Euler's identity** for the Jacobian matrix of a family of homogeneous polynomials: applied
to the point itself, it returns each equation's value scaled by its degree. -/
theorem jacobiMatrixAt_mulVec_self [Fintype σ] {p : ι → MvPolynomial σ R} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (v : σ → R) :
    jacobiMatrixAt p v *ᵥ v = fun i ↦ d i • eval v (p i) := by
  ext i
  have h := congrArg (eval v) (hp i).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul] at h
  simpa only [mulVec, dotProduct, jacobiMatrixAt_apply, mul_comm] using h

/-- At a common zero of a family of homogeneous polynomials, the radial direction lies in the
kernel of the Jacobian matrix. -/
theorem jacobiMatrixAt_mulVec_self_eq_zero [Fintype σ] {p : ι → MvPolynomial σ R}
    {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) {v : σ → R}
    (hv : ∀ i, eval v (p i) = 0) :
    jacobiMatrixAt p v *ᵥ v = 0 := by
  rw [jacobiMatrixAt_mulVec_self hp]
  ext i
  simp [hv]

/-- Rescaling the point multiplies the row of a homogeneous equation of degree `d` by the
`(d - 1)`-st power of the scalar. -/
theorem jacobiMatrixAt_smul_apply {p : ι → MvPolynomial σ R} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (t : R) (v : σ → R) (i : ι) (j : σ) :
    jacobiMatrixAt p (t • v) i j = t ^ (d i - 1) * jacobiMatrixAt p v i j := by
  simp only [jacobiMatrixAt_apply, ((hp i).pderiv).eval_smul]

/-- Rescaling the point multiplies the Jacobian matrix of a family of homogeneous equations on
the left by the diagonal matrix of the powers `t ^ (d i - 1)`. -/
theorem jacobiMatrixAt_smul [Fintype ι] [DecidableEq ι] {p : ι → MvPolynomial σ R}
    {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) (t : R) (v : σ → R) :
    jacobiMatrixAt p (t • v) = diagonal (fun i ↦ t ^ (d i - 1)) * jacobiMatrixAt p v := by
  ext i j
  rw [diagonal_mul, jacobiMatrixAt_smul_apply hp]

/-- In the standard affine chart where coordinate `i` is one, the Jacobian matrix of the
dehomogenized equations is the Jacobian matrix of the homogeneous equations with column `i`
deleted. -/
theorem jacobiMatrixAt_dehomogenize {n : ℕ} (i : Fin (n + 1))
    (p : ι → MvPolynomial (Fin (n + 1)) R) (a : Fin n → R) :
    jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) a =
      (jacobiMatrixAt p (i.insertNth 1 a)).submatrix id i.succAbove := by
  ext k j
  simp

/-- **The Jacobian matrix as the infinitesimal part of a dual-number evaluation.** The Jacobian
matrix of `p` at `v`, applied to `w`, is the `ε`-coefficient of `p(v + ε w)`. -/
theorem jacobiMatrixAt_mulVec_apply_eq_snd_aeval [Fintype σ] (p : ι → MvPolynomial σ R)
    (v w : σ → R) (i : ι) :
    (jacobiMatrixAt p v *ᵥ w) i =
      (aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt R R) (p i)).snd := by
  rw [aeval_inl_add_inr]
  simp [mulVec, dotProduct, mul_comm]

/-- At the origin the Jacobian matrix records the linear coefficients: its `(i, j)` entry is the
coefficient of `X_j` in `p i`. -/
theorem jacobiMatrixAt_zero (p : ι → MvPolynomial σ R) :
    jacobiMatrixAt p 0 = Matrix.of fun i j ↦ (p i).coeff (Finsupp.single j 1) := by
  ext i j
  simp [eval_zero, constantCoeff_eq, coeff_pderiv]

end CommSemiring

section CommRing

variable [CommRing R]

section Jacobian

variable [Fintype σ] [DecidableEq σ]

/-- If the linear part of a weighted homogeneous polynomial family has nonzero determinant,
its output degrees match the variable weights up to permutation. -/
theorem exists_perm_degree_eq_of_det_jacobiMatrixAt_zero_ne_zero
    {M : Type*} [AddCommMonoid M] {w d : σ → M} {p : σ → MvPolynomial σ R}
    (hp : ∀ i, (p i).IsWeightedHomogeneous w (d i))
    (h : (jacobiMatrixAt p 0).det ≠ 0) :
    ∃ e : Equiv.Perm σ, ∀ j, d (e j) = w j := by
  rw [jacobiMatrixAt_zero] at h
  obtain ⟨e, he⟩ := Matrix.exists_perm_forall_ne_zero_of_det_ne_zero h
  refine ⟨e, fun j ↦ ?_⟩
  have hj : (p (e j)).coeff (Finsupp.single j 1) ≠ 0 := he j
  simpa [Finsupp.weight_single] using (hp (e j) hj).symm

/-- The Jacobian determinant of a square family of polynomials `p : σ → MvPolynomial σ R`: the
determinant of the matrix of partial derivatives `∂(p i)/∂X_j`, with the equations indexing
the rows and the variables indexing the columns. -/
noncomputable def jacobian (p : σ → MvPolynomial σ R) : MvPolynomial σ R :=
  (Matrix.of fun i j ↦ pderiv j (p i)).det

theorem jacobian_eq_det (p : σ → MvPolynomial σ R) :
    jacobian p = (Matrix.of fun i j ↦ pderiv j (p i)).det := (rfl)

/-- Evaluating the Jacobian determinant in an `R`-algebra gives the determinant of the evaluated
partial derivatives. -/
theorem aeval_jacobian {A : Type*} [CommRing A] [Algebra R A] (x : σ → A)
    (p : σ → MvPolynomial σ R) :
    aeval x (jacobian p) = (Matrix.of fun i j ↦ aeval x (pderiv j (p i))).det := by
  rw [jacobian_eq_det, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp

/-- Evaluating the Jacobian determinant at a point gives the determinant of the Jacobian matrix
at that point. -/
theorem eval_jacobian (v : σ → R) (p : σ → MvPolynomial σ R) :
    eval v (jacobian p) = (jacobiMatrixAt p v).det := by
  rw [jacobian_eq_det, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp

/-- The Jacobian determinant commutes with change of coefficients. -/
theorem map_jacobian {S : Type*} [CommRing S] (f : R →+* S) (p : σ → MvPolynomial σ R) :
    map f (jacobian p) = jacobian fun i ↦ map f (p i) := by
  rw [jacobian_eq_det, jacobian_eq_det, RingHom.map_det]
  congr 1 with i j
  simp [pderiv_map]

/-- **A nonzero Jacobian minor among spanning gradients.** Let `E` be a family of polynomials
over `R`, `x` a point in an `R`-algebra `A`, and `τ : A →+* L` a ring homomorphism to a field.
If the images under `τ` of the gradients of the `E a` at `x` span `σ → L`, then some `|σ|` of the
equations, selected by `e : σ ↪ κ`, have Jacobian determinant at `x` with nonzero image under
`τ`. In particular that determinant is nonzero in `A`. -/
theorem exists_map_aeval_jacobian_comp_ne_zero {κ A L : Type*} [CommRing A] [Algebra R A]
    [Field L] (τ : A →+* L) (x : σ → A) (E : κ → MvPolynomial σ R)
    (h : Submodule.span L (Set.range fun a j ↦ τ (aeval x (pderiv j (E a)))) = ⊤) :
    ∃ e : σ ↪ κ, τ (aeval x (jacobian (E ∘ e))) ≠ 0 := by
  set v : κ → σ → L := fun a j ↦ τ (aeval x (pderiv j (E a)))
  -- Extract a basis of `σ → L` from the spanning gradients and match it with `σ`.
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' L v
  let b : Module.Basis κ' L (σ → L) := .mk hli (by rw [hspan, h])
  have : Fintype κ' := FiniteDimensional.fintypeBasisIndex b
  let e : σ ↪ κ := (b.indexEquiv (Pi.basisFun L σ)).symm.toEmbedding.trans ⟨a, ha⟩
  have hrow : LinearIndependent L (Matrix.of fun i ↦ v (e i)).row :=
    hli.comp _ (b.indexEquiv (Pi.basisFun L σ)).symm.injective
  refine ⟨e, ?_⟩
  have hmap : τ.mapMatrix (Matrix.of fun i j ↦ aeval x (pderiv j ((E ∘ e) i))) =
      Matrix.of fun i ↦ v (e i) := by
    ext i j
    simp [v]
  rw [aeval_jacobian, RingHom.map_det, hmap]
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_row_iff_isUnit.1 hrow)).ne_zero

/-- The Jacobian determinant of the identity substitution is one. -/
@[simp]
theorem jacobian_X : jacobian (X : σ → MvPolynomial σ R) = 1 := by
  have h : (Matrix.of fun i j ↦ pderiv j (X i : MvPolynomial σ R)) = 1 := by
    ext i j
    simp [pderiv_X, Matrix.one_apply, Pi.single_apply]
  rw [jacobian_eq_det, h, det_one]

/-- **The chain rule for Jacobian determinants.** Substituting `f` for the variables of `g`
multiplies the Jacobian determinant of `g`, with `f` substituted, by that of `f`. -/
theorem jacobian_aeval (f g : σ → MvPolynomial σ R) :
    jacobian (fun i ↦ aeval f (g i)) = aeval f (jacobian g) * jacobian f := by
  rw [jacobian_eq_det, matrixOf_pderiv_aeval, det_mul, jacobian_eq_det, jacobian_eq_det,
    AlgHom.map_det]
  refine congrArg (· * _) (congrArg det (Matrix.ext fun i j ↦ ?_))
  simp

/-- Reordering the equations multiplies the Jacobian determinant by the sign of the
permutation. -/
theorem jacobian_comp_perm (p : σ → MvPolynomial σ R) (e : Equiv.Perm σ) :
    jacobian (p ∘ e) = Equiv.Perm.sign e * jacobian p := by
  rw [jacobian_eq_det, jacobian_eq_det, ← det_permute]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp

end Jacobian

/-- Rescaling the point by a unit does not change the rank of the Jacobian matrix of a family of
homogeneous equations. -/
theorem rank_jacobiMatrixAt_smul [Finite ι] [Finite σ] {p : ι → MvPolynomial σ R}
    {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) {t : R} (ht : IsUnit t) (v : σ → R) :
    (jacobiMatrixAt p (t • v)).rank = (jacobiMatrixAt p v).rank := by
  classical
  cases nonempty_fintype ι
  rw [jacobiMatrixAt_smul hp, rank_mul_eq_right_of_isUnit_det _ _ ?_]
  rw [det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i ↦ ht.pow _

/-- At a zero in the standard affine chart where coordinate `i` is one, Euler's identity
expresses column `i` of the Jacobian matrix of homogeneous equations through the other columns,
weighted by the affine coordinates. -/
theorem col_jacobiMatrixAt_insertNth {n : ℕ} (i : Fin (n + 1))
    {p : ι → MvPolynomial (Fin (n + 1)) R} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {a : Fin n → R} (ha : ∀ k, eval a (dehomogenize i (p k)) = 0) :
    (jacobiMatrixAt p (i.insertNth 1 a)).col i =
      -∑ j, a j • (jacobiMatrixAt p (i.insertNth 1 a)).col (i.succAbove j) := by
  ext k
  rw [col_apply, jacobiMatrixAt_apply, eval_pderiv_eq_neg_sum_dehomogenize i (hp k) a (ha k)]
  simp

/-- At a zero in the standard affine chart where coordinate `i` is one, the Jacobian matrix of
the dehomogenized equations has the same image as the Jacobian matrix of the homogeneous
equations. -/
theorem range_mulVecLin_jacobiMatrixAt_dehomogenize {n : ℕ} (i : Fin (n + 1))
    {p : ι → MvPolynomial (Fin (n + 1)) R} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {a : Fin n → R} (ha : ∀ k, eval a (dehomogenize i (p k)) = 0) :
    LinearMap.range (jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) a).mulVecLin =
      LinearMap.range (jacobiMatrixAt p (i.insertNth 1 a)).mulVecLin := by
  set J := jacobiMatrixAt p (i.insertNth 1 a)
  rw [range_mulVecLin, range_mulVecLin, jacobiMatrixAt_dehomogenize]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨i.succAbove j, (col_submatrix J id i.succAbove j).symm⟩
  · rintro _ ⟨l, rfl⟩
    have hmem : ∀ j, J.col (i.succAbove j) ∈
        Submodule.span R (Set.range (J.submatrix id i.succAbove).col) := fun j ↦
      Submodule.subset_span ⟨j, col_submatrix J id i.succAbove j⟩
    refine Fin.succAboveCases i ?_ hmem l
    rw [col_jacobiMatrixAt_insertNth i hp ha]
    exact neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j))

/-- At a zero in the standard affine chart where coordinate `i` is one, the Jacobian matrix of
the dehomogenized equations is onto exactly when the Jacobian matrix of the homogeneous equations
is, as the two have the same image. -/
theorem mulVec_surjective_jacobiMatrixAt_dehomogenize_iff {n : ℕ} (i : Fin (n + 1))
    {p : ι → MvPolynomial (Fin (n + 1)) R} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {a : Fin n → R} (ha : ∀ k, eval a (dehomogenize i (p k)) = 0) :
    (jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) a).mulVec.Surjective ↔
      (jacobiMatrixAt p (i.insertNth 1 a)).mulVec.Surjective := by
  rw [← coe_mulVecLin, ← coe_mulVecLin, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    range_mulVecLin_jacobiMatrixAt_dehomogenize i hp ha]

/-- At a zero in the standard affine chart where coordinate `i` is one, the Jacobian matrix of
the dehomogenized equations has the same rank as the Jacobian matrix of the homogeneous
equations. -/
theorem rank_jacobiMatrixAt_dehomogenize {n : ℕ} (i : Fin (n + 1))
    {p : ι → MvPolynomial (Fin (n + 1)) R} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {a : Fin n → R} (ha : ∀ k, eval a (dehomogenize i (p k)) = 0) :
    (jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) a).rank =
      (jacobiMatrixAt p (i.insertNth 1 a)).rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    range_mulVecLin_jacobiMatrixAt_dehomogenize i hp ha]

/-- **The level set `f = c` of a homogeneous polynomial is smooth when `d * c` is a unit.** Let
`f` be homogeneous of degree `d`, and let `d * c` be a unit. At every point `v` where `f v = c`,
the Jacobian matrix of the single equation `f - c` is onto: by Euler's identity it sends `v` to
`d * f v = d * c`. For instance the affine quadric `∑ i, X i ^ 2 = 1` is smooth when `2` is a
unit. -/
theorem mulVec_surjective_jacobiMatrixAt_sub_C [Fintype σ] {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) {c : R} (hc : IsUnit ((d : R) * c)) {v : σ → R}
    (hv : eval v f = c) :
    (jacobiMatrixAt (fun _ : Unit ↦ f - C c) v).mulVec.Surjective := by
  obtain ⟨u, hu⟩ := hc
  refine fun w ↦ ⟨(w () * ↑u⁻¹) • v, funext fun i ↦ ?_⟩
  have hJ : jacobiMatrixAt (fun _ : Unit ↦ f - C c) v = jacobiMatrixAt (fun _ ↦ f) v := by
    ext
    simp
  rw [hJ, mulVec_smul, Pi.smul_apply, jacobiMatrixAt_mulVec_self (fun _ ↦ hf), hv]
  simp [← hu, mul_assoc]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The rank of the Jacobian matrix of a family of homogeneous equations at a nonzero point
depends only on the projective point it represents. -/
theorem rank_jacobiMatrixAt_eq_of_mk_eq_mk [Finite ι] [Finite σ] {p : ι → MvPolynomial σ K}
    {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) {v w : σ → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk K v hv = Projectivization.mk K w hw) :
    (jacobiMatrixAt p v).rank = (jacobiMatrixAt p w).rank := by
  obtain ⟨t, rfl⟩ := (Projectivization.mk_eq_mk_iff' K v w hv hw).mp h
  exact rank_jacobiMatrixAt_smul hp (isUnit_iff_ne_zero.mpr (left_ne_zero_of_smul hv)) w

/-- Whether the Jacobian matrix of a family of homogeneous equations at a nonzero point is onto
depends only on the projective point it represents. -/
theorem mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk [Fintype σ]
    {p : ι → MvPolynomial σ K} {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) {v w : σ → K}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : Projectivization.mk K v hv = Projectivization.mk K w hw) :
    (jacobiMatrixAt p v).mulVec.Surjective ↔ (jacobiMatrixAt p w).mulVec.Surjective := by
  -- Rescaling a point by a nonzero scalar scales each row by a nonzero scalar, which does not
  -- change surjectivity of `mulVec`, for any family of equations.
  have key (t : K) (ht : t ≠ 0) (u : σ → K) (hu : (jacobiMatrixAt p u).mulVec.Surjective) :
      (jacobiMatrixAt p (t • u)).mulVec.Surjective := fun y ↦ by
    obtain ⟨x, hx⟩ := hu fun i ↦ (t ^ (d i - 1))⁻¹ * y i
    refine ⟨x, funext fun i ↦ ?_⟩
    have := congr_fun hx i
    simp only [mulVec, dotProduct, jacobiMatrixAt_smul_apply hp, mul_assoc, ← Finset.mul_sum]
      at this ⊢
    rw [this, mul_inv_cancel_left₀ (pow_ne_zero _ ht)]
  obtain ⟨t, rfl⟩ := (Projectivization.mk_eq_mk_iff' K v w hv hw).mp h
  have ht : t ≠ 0 := left_ne_zero_of_smul hv
  exact ⟨fun hs ↦ by simpa [smul_smul, ht] using key t⁻¹ (inv_ne_zero ht) _ hs, key t ht w⟩

/-- **The Jacobian test is invariant under linear changes of coordinates.** Substituting a linear
automorphism `e` of `σ → K` into a homogeneous family `p` gives the family `x ↦ p (e x)`, whose
cone Jacobian is onto at a projective point `L` whenever the cone Jacobian of `p` is onto at the
image point `e L`. -/
theorem mulVec_surjective_jacobiMatrixAt_rep_aeval_toMvPolynomial [Fintype σ] [DecidableEq σ]
    {p : ι → MvPolynomial σ K} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    (e : (σ → K) ≃ₗ[K] σ → K) {L : Projectivization K (σ → K)}
    (h : (jacobiMatrixAt p
      (L.map (e : (σ → K) →ₗ[K] σ → K) e.injective).rep).mulVec.Surjective) :
    (jacobiMatrixAt (fun k ↦
      aeval (LinearMap.toMatrix' (e : (σ → K) →ₗ[K] σ → K)).toMvPolynomial (p k))
        L.rep).mulVec.Surjective := by
  refine mulVec_surjective_jacobiMatrixAt_aeval_toMvPolynomial
    (fun w ↦ ⟨e.symm w, by simp⟩) ?_
  rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]
  -- `e L.rep` is a representative of the image point `e L`.
  refine (mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk hp
    ((map_ne_zero_iff e e.injective).2 L.rep_ne_zero) (Projectivization.rep_ne_zero _) ?_).2 h
  rw [Projectivization.mk_rep]
  conv_rhs => rw [← L.mk_rep]
  simp only [Projectivization.map_mk, LinearEquiv.coe_toLinearMap]

/-- **The Jacobian criterion in a ratio chart**: at a common zero `b` of a family of homogeneous
equations with `b i ≠ 0`, the Jacobian matrix of the dehomogenized equations at the coordinate
ratios `b (i.succAbove j) / b i` has the same rank as the Jacobian matrix of the homogeneous
equations at `b`. -/
theorem rank_jacobiMatrixAt_dehomogenize_div [Finite ι] {n : ℕ} (i : Fin (n + 1))
    {p : ι → MvPolynomial (Fin (n + 1)) K} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {b : Fin (n + 1) → K} (hi : b i ≠ 0) (hb : ∀ k, eval b (p k) = 0) :
    (jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) fun j ↦ b (i.succAbove j) / b i).rank =
      (jacobiMatrixAt p b).rank := by
  rw [rank_jacobiMatrixAt_dehomogenize i hp fun k ↦ by
      rw [eval_dehomogenize_div i (hp k) b hi, hb, mul_zero],
    Fin.insertNth_one_div_eq_inv_smul i b hi,
    rank_jacobiMatrixAt_smul hp (isUnit_iff_ne_zero.mpr (inv_ne_zero hi))]

/-- At a nonzero common zero of a family of homogeneous equations, the rank of the Jacobian
matrix is less than the number of variables, since the radial direction lies in its kernel. -/
theorem rank_jacobiMatrixAt_lt_card [Fintype σ] {p : ι → MvPolynomial σ K} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) {v : σ → K} (hv : v ≠ 0)
    (hpv : ∀ i, eval v (p i) = 0) :
    (jacobiMatrixAt p v).rank < Fintype.card σ := by
  have hker : 0 < Module.finrank K (LinearMap.ker (jacobiMatrixAt p v).mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, jacobiMatrixAt_mulVec_self_eq_zero hp hpv⟩, fun h ↦ hv (congrArg Subtype.val h)⟩
  have h := LinearMap.finrank_range_add_finrank_ker (jacobiMatrixAt p v).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [← finrank_range_mulVecLin]
  omega

/-- At a nonzero common zero of a family of homogeneous equations where the Jacobian matrix has
full rank, there are fewer equations than variables. -/
theorem card_lt_card_of_mulVec_surjective_jacobiMatrixAt [Fintype ι] [Fintype σ]
    {p : ι → MvPolynomial σ K} {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) {v : σ → K}
    (hv : v ≠ 0) (hpv : ∀ i, eval v (p i) = 0) (hJ : (jacobiMatrixAt p v).mulVec.Surjective) :
    Fintype.card ι < Fintype.card σ :=
  mulVec_surjective_iff_rank_eq_card.mp hJ ▸ rank_jacobiMatrixAt_lt_card hp hv hpv

/-- **The Jacobian criterion for a single equation**: the Jacobian matrix of a hypersurface
equation has full rank at a point exactly when some partial derivative of the equation is nonzero
there. -/
theorem mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero [Unique ι] [Fintype σ]
    {p : ι → MvPolynomial σ K} {v : σ → K} :
    (jacobiMatrixAt p v).mulVec.Surjective ↔ ∃ j, eval v (pderiv j (p default)) ≠ 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ y ↦ ⟨Pi.single j (y default / eval v (pderiv j (p default))),
    funext fun i ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := h 1
    by_contra! h0
    simpa [Matrix.mulVec, dotProduct, h0] using congrFun hx default
  · simp only [Unique.eq_default i, Matrix.mulVec_single]
    simp [field]

/-- **Transversality of a hyperplane section.** At a point where the Jacobian matrix of `p` is
onto, adding the equation of the hyperplane `ℓ = 0` keeps it onto exactly when `ℓ` is not a
linear combination `c ᵥ* J_p(v)` of the gradients of the equations. -/
theorem mulVec_surjective_jacobiMatrixAt_sumElim_toMvPolynomial_iff [Fintype ι] [Fintype σ]
    {p : ι → MvPolynomial σ K} {v : σ → K} (hv : (jacobiMatrixAt p v).mulVec.Surjective)
    (ℓ : σ → K) :
    (jacobiMatrixAt (Sum.elim p (replicateRow Unit ℓ).toMvPolynomial) v).mulVec.Surjective ↔
      ℓ ∉ Set.range (· ᵥ* jacobiMatrixAt p v) := by
  rw [jacobiMatrixAt_sumElim, jacobiMatrixAt_toMvPolynomial]
  exact mulVec_surjective_fromRows_replicateRow_iff hv ℓ

end Field

end TauCeti
