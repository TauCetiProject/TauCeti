/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous partial derivatives and affine first jets

A form `F` of degree `d` in the variables `Option σ` (the homogenizing variable `X₀ = X none` and
the affine variables `Xⱼ = X (some j)`) has, at a point `Q`, the vector of homogeneous partial
derivatives `(∂ᵥ F (Q))ᵥ`. The homogeneous first-jet map `TauCeti.homogeneousJetMap Q d` collects
these vectors at a family of points `Q i`; this is the first-jet map of forms of degree `d`, the
projective counterpart of the affine first-jet map `TauCeti.firstJetMap`.

At a point `(1, x)` of the affine chart `X₀ = 1`, write `f(x) = F(1, x)`. Euler's identity
`∑ᵥ Xᵥ ∂ᵥ F = d F` and the fact that the affine partial derivatives commute with setting `X₀ = 1`
give

  `∂₀ F(1, x) = d f(x) - ∑ⱼ xⱼ ∂ⱼ f(x)`,  `∂ⱼ F(1, x) = ∂ⱼ f(x)`.

So the homogeneous partial vector is the product of the matrix `TauCeti.eulerJetMatrix x d`, with
first row `(d, -x₁, …, -xᵣ)` and remaining rows `(0, I)`, with the affine value-and-gradient
vector (`TauCeti.homogeneousJetMap_eq_eulerJetMatrix_mulVec`). This holds over every commutative
ring and in every degree. The matrix has determinant `d` (`TauCeti.det_eulerJetMatrix`), so when
`d` is a unit, for instance when `d ≠ 0` over a field of characteristic zero, the transformation is
invertible at every point. Under fixed homogenization `MvPolynomial.homogenizeEquiv`, the
homogeneous first-jet map at the chart points `(1, P i)` then has the same rank as the affine
first-jet matrix of the points `P i`, and it is onto exactly when the points are well poised in
degree `d`. No condition on the points is needed.

The unit hypothesis cannot be dropped: in degree zero the constant form `1` has affine value `1`
and all homogeneous partial derivatives zero.

## Main definitions

* `TauCeti.homogeneousJetMap Q d`: the homogeneous partial derivatives of the forms of degree `d`
  at the points `Q i`.
* `TauCeti.eulerJetMatrix x d`: the matrix turning the value and affine partial derivatives at `x`
  into the homogeneous partial derivatives at `(1, x)`.

## Main results

* `TauCeti.det_eulerJetMatrix`: the determinant of `TauCeti.eulerJetMatrix x d` is `d`.
* `TauCeti.homogeneousJetMap_eq_eulerJetMatrix_mulVec`,
  `TauCeti.homogeneousJetMap_homogenizeEquiv`: the homogeneous first jet of a form `F` of degree `d`
  at `(1, P i)` is `TauCeti.eulerJetMatrix (P i) d` applied to the affine first jet of `F(1, ·)` at
  `P i`; in particular this holds for the homogenization of a polynomial `f`.
* `TauCeti.homogeneousJetMap_surjective_iff_wellPoised`: if `d` is a unit, the homogeneous first-jet
  map at the chart points is onto exactly when the points are well poised.
* `TauCeti.finrank_range_homogeneousJetMap`: if `d` is a unit, the rank of the homogeneous first-jet
  map at the chart points is the rank of the affine first-jet matrix.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, Proposition 2.1.
* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial

open scoped Matrix

variable {ι σ τ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The homogeneous first-jet map of the points `Q i` in degree `d`: a form `F` of degree `d` is
sent to the family whose `(i, v)` entry is the homogeneous partial derivative `∂ᵥ F (Q i)`. -/
noncomputable def homogeneousJetMap (Q : ι → τ → R) (d : ℕ) :
    homogeneousSubmodule τ R d →ₗ[R] ι → τ → R :=
  LinearMap.pi fun i ↦ LinearMap.pi fun v ↦
    (aeval (Q i)).toLinearMap ∘ₗ (pderiv v).toLinearMap ∘ₗ (homogeneousSubmodule τ R d).subtype

/-- An entry of the homogeneous first jet is a homogeneous partial derivative at a point. -/
@[simp]
theorem homogeneousJetMap_apply (Q : ι → τ → R) (d : ℕ) (F : homogeneousSubmodule τ R d) (i : ι)
    (v : τ) : homogeneousJetMap Q d F i v = eval (Q i) (pderiv v (F : MvPolynomial τ R)) := by
  simp [homogeneousJetMap]

end CommSemiring

section CommRing

variable [CommRing R] [DecidableEq σ]

/-- The Euler matrix at an affine point `x` in degree `d`, indexed by `Option σ`: its `none` row is
`(d, -x₁, …, -xᵣ)` and its `some j` row is the `j`-th standard basis row `(0, eⱼ)`. It sends the
value and affine partial derivatives at `x` of a polynomial of degree at most `d` to the
homogeneous partial derivatives at `(1, x)` of its homogenization in degree `d`
(`TauCeti.homogeneousJetMap_homogenizeEquiv`). -/
def eulerJetMatrix (x : σ → R) (d : ℕ) : Matrix (Option σ) (Option σ) R :=
  Matrix.of fun v w ↦ match v, w with
    | none, none => d
    | none, some k => -x k
    | some _, none => 0
    | some j, some k => if j = k then 1 else 0

/-- The corner entry of the Euler matrix is the degree. -/
@[simp]
theorem eulerJetMatrix_none_none (x : σ → R) (d : ℕ) : eulerJetMatrix x d none none = d :=
  (rfl)

/-- The `none` row of the Euler matrix has `-xₖ` in the column `some k`. -/
@[simp]
theorem eulerJetMatrix_none_some (x : σ → R) (d : ℕ) (k : σ) :
    eulerJetMatrix x d none (some k) = -x k :=
  (rfl)

/-- The `some j` rows of the Euler matrix vanish in the column `none`. -/
@[simp]
theorem eulerJetMatrix_some_none (x : σ → R) (d : ℕ) (j : σ) :
    eulerJetMatrix x d (some j) none = 0 :=
  (rfl)

/-- On the affine variables the Euler matrix is the identity matrix. -/
@[simp]
theorem eulerJetMatrix_some_some (x : σ → R) (d : ℕ) (j k : σ) :
    eulerJetMatrix x d (some j) (some k) = if j = k then 1 else 0 :=
  (rfl)

variable [Fintype σ]

/-- The Euler matrix applied to a vector `y`: the `none` entry is `d y₀ - ∑ⱼ xⱼ yⱼ` and the other
entries are unchanged. -/
theorem eulerJetMatrix_mulVec (x : σ → R) (d : ℕ) (y : Option σ → R) :
    eulerJetMatrix x d *ᵥ y =
      fun v ↦ v.elim (d * y none - ∑ j, x j * y (some j)) fun j ↦ y (some j) := by
  ext (_ | j)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_option, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_option]

/-- The determinant of the Euler matrix in degree `d` is `d`. -/
@[simp]
theorem det_eulerJetMatrix (x : σ → R) (d : ℕ) : (eulerJetMatrix x d).det = d := by
  -- After moving `none` to the end, the matrix is block lower triangular with diagonal blocks
  -- the identity and the `1 × 1` matrix `d`.
  let e := Equiv.optionEquivSumPUnit.{0} σ
  have h : Matrix.reindex e e (eulerJetMatrix x d) =
      Matrix.fromBlocks 1 0 (Matrix.of fun _ k ↦ -x k) (Matrix.of fun _ _ ↦ (d : R)) := by
    ext (j | _) (k | _) <;> simp [e, Matrix.one_apply]
  rw [← Matrix.det_reindex_self e, h, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- **Homogeneous partials and affine first jets.** Let `F` be a form of degree `d` and
`f = F(1, ·)` the polynomial of total degree at most `d` obtained by setting `X₀ = 1`. At the point
`(1, P i)` of the chart `X₀ = 1`, the homogeneous partial derivatives of `F` are obtained from the
value and affine partial derivatives of `f` at `P i` by the Euler matrix:
`∂₀ F(1, x) = d f(x) - ∑ⱼ xⱼ ∂ⱼ f(x)` and `∂ⱼ F(1, x) = ∂ⱼ f(x)`. -/
theorem homogeneousJetMap_eq_eulerJetMatrix_mulVec (P : ι → σ → R) (d : ℕ)
    (F : homogeneousSubmodule (Option σ) R d) (i : ι) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d F i =
      eulerJetMatrix (P i) d *ᵥ firstJetMap P d ((homogenizeEquiv σ R d).symm F) i := by
  -- Euler's identity `∑ᵥ Xᵥ ∂ᵥ F = d F` at the point `(1, P i)`.
  have hE := congrArg (eval (Option.elim' 1 (P i))) F.property.sum_X_mul_pderiv
  simp only [map_add, map_sum, map_mul, map_natCast, eval_X, Fintype.sum_option,
    Option.elim'_none, Option.elim'_some, one_mul, nsmul_eq_mul] at hE
  rw [eulerJetMatrix_mulVec]
  ext (_ | j)
  · simp only [homogeneousJetMap_apply, firstJetMap_apply_none, firstJetMap_apply_some,
      coe_homogenizeEquiv_symm_apply, pderiv_aeval_option_elim_one_X, eval_aeval_option_elim_one_X,
      Option.elim_none]
    linear_combination hE
  · simp only [homogeneousJetMap_apply, firstJetMap_apply_some, coe_homogenizeEquiv_symm_apply,
      pderiv_aeval_option_elim_one_X, eval_aeval_option_elim_one_X, Option.elim_some]

/-- In particular, at the point `(1, P i)` the homogeneous partial derivatives of the
homogenization in degree `d` of `f` are the Euler matrix applied to the first jet of `f` at
`P i`. -/
theorem homogeneousJetMap_homogenizeEquiv (P : ι → σ → R) (d : ℕ)
    (f : restrictTotalDegree σ R d) (i : ι) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d (homogenizeEquiv σ R d f) i =
      eulerJetMatrix (P i) d *ᵥ firstJetMap P d f i := by
  rw [homogeneousJetMap_eq_eulerJetMatrix_mulVec, LinearEquiv.symm_apply_apply]

end CommRing

section Rank

variable [CommRing R]

/-- When the degree `d` is a unit, the homogeneous first-jet map at the chart points `(1, P i)`
is, up to fixed homogenization in the source and an automorphism of the target, the affine
first-jet map of the points `P i`. -/
private theorem exists_homogeneousJetMap_eq_comp [Finite σ] (P : ι → σ → R) {d : ℕ}
    (hd : IsUnit (d : R)) :
    ∃ E : (ι → Option σ → R) ≃ₗ[R] (ι → Option σ → R),
      homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d =
        E.toLinearMap ∘ₗ firstJetMap P d ∘ₗ (homogenizeEquiv σ R d).symm.toLinearMap := by
  classical
  have := Fintype.ofFinite σ
  have hinv (i : ι) : Invertible (eulerJetMatrix (P i) d) :=
    Matrix.invertibleOfIsUnitDet _ (by rwa [det_eulerJetMatrix])
  refine ⟨LinearEquiv.piCongrRight fun i ↦ (eulerJetMatrix (P i) d).toLinearEquiv' (hinv i), ?_⟩
  ext F i : 2
  rw [homogeneousJetMap_eq_eulerJetMatrix_mulVec]
  -- `Matrix.toLinearEquiv'_apply` describes the equivalence as an endomorphism `mulVecLin`.
  exact (LinearMap.congr_fun (Matrix.toLinearEquiv'_apply _ (hinv i)) _).symm

/-- When the degree `d` is a unit, for instance `d ≠ 0` over a field of characteristic zero, the
homogeneous first-jet map in degree `d` at the chart points `(1, P i)` is onto exactly when the
points `P i` are well poised in degree `d`. -/
theorem homogeneousJetMap_surjective_iff_wellPoised [Finite σ] {P : ι → σ → R} {d : ℕ}
    (hd : IsUnit (d : R)) :
    Function.Surjective (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d) ↔
      WellPoised P d := by
  obtain ⟨E, hE⟩ := exists_homogeneousJetMap_eq_comp P hd
  rw [hE, wellPoised_iff, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- When the degree `d` is a unit, for instance `d ≠ 0` over a field of characteristic zero, the
homogeneous first-jet map in degree `d` at the chart points `(1, P i)` has the rank of the affine
first-jet matrix of the points `P i`. -/
theorem finrank_range_homogeneousJetMap [Finite ι] [Finite σ] {P : ι → σ → R} {d : ℕ}
    (hd : IsUnit (d : R)) :
    Module.finrank R (LinearMap.range (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d)) =
      (firstJetMatrix P d).rank := by
  obtain ⟨E, hE⟩ := exists_homogeneousJetMap_eq_comp P hd
  rw [hE, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearEquiv.finrank_map_eq, rank_firstJetMatrix_eq_finrank_range]

end Rank

end TauCeti
