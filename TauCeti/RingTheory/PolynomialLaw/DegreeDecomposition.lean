/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Coeff
public import TauCeti.RingTheory.PolynomialLaw.Multiplicative
public import Mathlib.RingTheory.Idempotents

/-!
# The degree decomposition of a multiplicative polynomial law

Let `f : A →ₚₗ[R] B` be a polynomial law between `R`-algebras. Its restriction to the scalars
`R · 1 ⊆ A` is recorded by the finitely many coefficients `eₖ ∈ B` of
`f (T ⊗ 1) = ∑ₖ Tᵏ ⊗ eₖ` over the polynomial ring `R[T]`; these are the *scalar coefficients*
`PolynomialLaw.scalarCoeff f`. After scalar extension to any commutative `R`-algebra `S`,
`f (s ⊗ 1) = ∑ₖ sᵏ ⊗ eₖ`.

When `f` is multiplicative, comparing the coefficients of `UⁱTʲ` in
`f (UT ⊗ 1) = f (U ⊗ 1) f (T ⊗ 1)` shows that the `eₖ` are orthogonal idempotents, and `f 1 = 1`
shows that they sum to `1`. They therefore split `B` into finitely many direct summands `eₖ B`
(right ideals of `B`; ring direct factors when `B` is commutative), and the law `x ↦ e_d f x` with
values in the `d`-th summand is homogeneous of degree `d`: since `s • x = (s ⊗ 1) x`,
multiplicativity gives `f (s • x) = f (s ⊗ 1) f x`, and multiplying by `e_d` cuts `f (s ⊗ 1)` down
to `sᵈ ⊗ e_d`.
In particular a multiplicative law is homogeneous of degree `d` exactly when `e_d = 1`, and over a
coefficient algebra with no idempotents other than `0` and `1` it is homogeneous of some degree.
No hypothesis on `R` or `B` is needed: disconnected, nonreduced and zero coefficient rings are
included, as is degree zero.

Applied to a multiplicative law `D : R[G] → R` on a group algebra, this splits `R` into direct
factors `e_d R` on each of which `D` is homogeneous of degree `d`; in particular `D` is a
`d`-dimensional determinant exactly when `e_d = 1`. This is how the degree of a multiplicative law,
and with it the dimension of the determinant it defines, is read off.

## Main declarations

* `PolynomialLaw.scalarCoeff f`: the coefficients of `f (T ⊗ 1)`, with
  `PolynomialLaw.toFun_tmul_one` computing `f (s ⊗ 1)` from them and
  `PolynomialLaw.sum_scalarCoeff` identifying their sum with the ground value `f 1`.
* `PolynomialLaw.IsHomogeneousOfDegree.scalarCoeff_eq`: a law homogeneous of degree `d` has a
  single scalar coefficient, in degree `d`.
* `PolynomialLaw.IsMultiplicative.orthogonalIdempotents_scalarCoeff` and
  `PolynomialLaw.IsMultiplicative.completeOrthogonalIdempotents_scalarCoeff`: the scalar
  coefficients of a multiplicative law are a complete family of orthogonal idempotents.
* `PolynomialLaw.IsMultiplicative.toFun_smul` and
  `PolynomialLaw.IsMultiplicative.one_tmul_scalarCoeff_mul_toFun_tmul_one`: a multiplicative law
  sends `s • x` to `f (s ⊗ 1) f x`, and `e_d` cuts `f (s ⊗ 1)` down to `sᵈ ⊗ e_d`.
* `PolynomialLaw.scalarCoeffComponent f d`: the law `x ↦ e_d f x`, with values in the summand
  `e_d B`, which is homogeneous of degree `d` when `f` is multiplicative
  (`PolynomialLaw.IsMultiplicative.isHomogeneousOfDegree_scalarCoeffComponent`). These laws sum
  to `f` when `f 1 = 1` (`PolynomialLaw.sum_scalarCoeffComponent`).
* `PolynomialLaw.IsMultiplicative.isHomogeneousOfDegree_iff_scalarCoeff_eq_one`: a
  multiplicative law is homogeneous of degree `d` if and only if `e_d = 1`; such a degree is
  unique when `B` is nontrivial (`PolynomialLaw.IsMultiplicative.eq_of_isHomogeneousOfDegree`),
  and exists when `B` has no idempotents other than `0` and `1`
  (`PolynomialLaw.IsMultiplicative.exists_isHomogeneousOfDegree`).

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Lemma 5.3.13 and its proof,
  <https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf>
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.1](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open TensorProduct

namespace PolynomialLaw

variable {R : Type u} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

section ScalarCoeff

variable {N : Type*} [AddCommMonoid N] [Module R N] (f : A →ₚₗ[R] N)

/-- The scalar coefficients of a polynomial law `f : A →ₚₗ[R] N` on an `R`-algebra: the
coefficients `eₖ ∈ N` of `f (T ⊗ 1) = ∑ₖ Tᵏ ⊗ eₖ`, computed over the polynomial ring `R[T]`. They
determine the restriction of `f` to the scalars, see `PolynomialLaw.toFun_tmul_one`. -/
def scalarCoeff : ℕ →₀ N :=
  (coeff R N (fun _ : Unit ↦ (1 : A)) f).equivMapDomain (Finsupp.uniqueEquiv ())

/-- The `k`-th scalar coefficient is the coefficient of `Xᵏ` at the one-term family `1`. -/
theorem scalarCoeff_apply (k : ℕ) :
    f.scalarCoeff k = coeff R N (fun _ : Unit ↦ (1 : A)) f (Finsupp.single () k) := by
  rw [scalarCoeff, Finsupp.equivMapDomain_apply, Finsupp.uniqueEquiv_symm_apply]

/-- After scalar extension to `S`, a polynomial law sends `s ⊗ 1` to `∑ₖ sᵏ ⊗ eₖ`, where the
`eₖ` are its scalar coefficients. -/
theorem toFun_tmul_one {S : Type*} [CommSemiring S] [Algebra R S] (s : S) :
    f.toFun S (s ⊗ₜ[R] 1) = f.scalarCoeff.sum fun k b ↦ (s ^ k) ⊗ₜ[R] b := by
  have h := toFun_sum_tmul_eq_coeff_sum (fun _ : Unit ↦ (1 : A)) f fun _ ↦ s
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton] at h
  rw [h, scalarCoeff, Finsupp.sum_equivMapDomain]
  simp only [Finsupp.uniqueEquiv_apply]

@[simp]
theorem scalarCoeff_zero : (0 : A →ₚₗ[R] N).scalarCoeff = 0 := by
  ext k
  simp [scalarCoeff_apply]

@[simp]
theorem scalarCoeff_add (g : A →ₚₗ[R] N) :
    (f + g).scalarCoeff = f.scalarCoeff + g.scalarCoeff := by
  ext k
  simp [scalarCoeff_apply]

@[simp]
theorem scalarCoeff_smul (r : R) : (r • f).scalarCoeff = r • f.scalarCoeff := by
  ext k
  simp [scalarCoeff_apply]

/-- The scalar coefficients of a polynomial law sum to its ground value at `1`. -/
theorem sum_scalarCoeff : f.scalarCoeff.sum (fun _ b ↦ b) = f.ground 1 := by
  have h := congrArg (TensorProduct.lid R N) (f.toFun_tmul_one (1 : R))
  rw [map_finsuppSum] at h
  simpa [ground_apply, toFun'_eq_toFun] using h.symm

/-- A law homogeneous of degree `d` has a single scalar coefficient, the ground value `f 1`, in
degree `d`. -/
theorem IsHomogeneousOfDegree.scalarCoeff_eq {d : ℕ} {f : A →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) : f.scalarCoeff = Finsupp.single d (f.ground 1) := by
  have hzero (k : ℕ) (hk : k ≠ d) : f.scalarCoeff k = 0 := by
    rw [scalarCoeff_apply]
    exact hf.coeff_eq_zero _ (by simpa using hk)
  ext k
  rcases eq_or_ne k d with rfl | hk
  · rw [Finsupp.single_eq_same, ← sum_scalarCoeff, Finsupp.sum_eq_single k
      (fun j _ hj ↦ hzero j hj) (fun _ ↦ rfl)]
  · simp [hzero k hk, hk]

/-- A law with `f 1 ≠ 0` is homogeneous of at most one degree. -/
theorem IsHomogeneousOfDegree.eq_of_ground_one_ne_zero {f : A →ₚₗ[R] N} (h1 : f.ground 1 ≠ 0)
    {d d' : ℕ} (hd : f.IsHomogeneousOfDegree d) (hd' : f.IsHomogeneousOfDegree d') : d = d' :=
  (Finsupp.single_left_inj h1).1 (hd.scalarCoeff_eq.symm.trans hd'.scalarCoeff_eq)

end ScalarCoeff

variable {B : Type*} [Semiring B] [Algebra R B]

/-- The law `x ↦ e_d f x`, where `e_d` is the `d`-th scalar coefficient of `f`; its values lie in
`e_d B`. When `f` is multiplicative, `e_d` is an idempotent and this law is homogeneous of
degree `d` (`PolynomialLaw.IsMultiplicative.isHomogeneousOfDegree_scalarCoeffComponent`). -/
def scalarCoeffComponent (f : A →ₚₗ[R] B) (d : ℕ) : A →ₚₗ[R] B :=
  (LinearMap.mulLeft R (f.scalarCoeff d)).toPolynomialLaw.comp f

/-- After scalar extension to `S`, the law `x ↦ e_d f x` is `f` multiplied on the left by
`1 ⊗ e_d`. -/
@[simp]
theorem toFun_scalarCoeffComponent (f : A →ₚₗ[R] B) (d : ℕ) {S : Type*} [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] A) :
    (f.scalarCoeffComponent d).toFun S x = (1 ⊗ₜ[R] f.scalarCoeff d) * f.toFun S x := by
  rw [scalarCoeffComponent, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun]
  exact LinearMap.congr_fun (Algebra.baseChange_lmul (f.scalarCoeff d)) _

/-- The ground map of `PolynomialLaw.scalarCoeffComponent f d` is `x ↦ e_d f x`. -/
@[simp]
theorem ground_scalarCoeffComponent (f : A →ₚₗ[R] B) (d : ℕ) (x : A) :
    (f.scalarCoeffComponent d).ground x = f.scalarCoeff d * f.ground x := by
  simp [scalarCoeffComponent]

/-- If the `d`-th scalar coefficient of `f` is `1`, then the law `x ↦ e_d f x` is `f`. -/
theorem scalarCoeffComponent_eq_self {f : A →ₚₗ[R] B} {d : ℕ} (h : f.scalarCoeff d = 1) :
    f.scalarCoeffComponent d = f := by
  ext S _ _ x
  rw [toFun'_eq_toFun, toFun'_eq_toFun, toFun_scalarCoeffComponent, h,
    ← Algebra.TensorProduct.one_def, one_mul]

/-- A law with `f 1 = 1`, for instance a multiplicative law (`PolynomialLaw.IsMultiplicative`), is
the sum of the laws `x ↦ e_d f x` over its scalar coefficients `e_d`. -/
theorem sum_scalarCoeffComponent {f : A →ₚₗ[R] B} (h1 : f.ground 1 = 1) :
    ∑ d ∈ f.scalarCoeff.support, f.scalarCoeffComponent d = f := by
  ext S _ _ x
  let ev : (A →ₚₗ[R] B) →+ S ⊗[R] B :=
    { toFun g := g.toFun S x
      map_zero' := by simp
      map_add' g g' := toFun_add_apply g g' x }
  have h := congrArg (fun b ↦ (1 ⊗ₜ[R] b) * f.toFun S x) (f.sum_scalarCoeff.trans h1)
  simp only [Finsupp.sum, tmul_sum, Finset.sum_mul, ← Algebra.TensorProduct.one_def,
    one_mul] at h
  rw [toFun'_eq_toFun, toFun'_eq_toFun, ← h]
  exact (map_sum ev _ _).trans (by simp [ev])

namespace IsMultiplicative

variable {f : A →ₚₗ[R] B}

/-- The products of the scalar coefficients of a multiplicative law, `eᵢ eⱼ = eᵢ` if `i = j` and
`0` otherwise, obtained by comparing the coefficients of `UⁱTʲ` in
`f (UT ⊗ 1) = f (U ⊗ 1) f (T ⊗ 1)` over `R[U][T]`. -/
private theorem scalarCoeff_mul_scalarCoeff (hf : f.IsMultiplicative) (i j : ℕ) :
    f.scalarCoeff i * f.scalarCoeff j = if i = j then f.scalarCoeff i else 0 := by
  classical
  -- The coefficient of `UⁱTʲ`, as an `R`-linear map `R[U][T] ⊗ B → B`.
  let Φ : Polynomial (Polynomial R) ⊗[R] B →ₗ[R] B :=
    TensorProduct.lid R B ∘ₗ ((Polynomial.lcoeff R i) ∘ₗ
      (Polynomial.lcoeff (Polynomial R) j).restrictScalars R).rTensor B
  have hΦ (a c : ℕ) (b : B) :
      Φ ((Polynomial.C (Polynomial.X ^ a) * Polynomial.X ^ c) ⊗ₜ[R] b) =
        if i = a ∧ j = c then b else 0 := by
    simp only [Φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp_all [Polynomial.coeff_X_pow]
  have h := congrArg Φ (hf.toFun_mul (Polynomial.C Polynomial.X ⊗ₜ[R] (1 : A))
    (Polynomial.X ⊗ₜ[R] (1 : A)))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, toFun_tmul_one, toFun_tmul_one,
    toFun_tmul_one, Finsupp.sum_mul, map_finsuppSum, map_finsuppSum] at h
  simp only [Finsupp.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_finsuppSum, mul_pow,
    ← map_pow] at h
  simp only [hΦ] at h
  -- Only the terms of index `i`, and `j` in the inner sum, survive.
  rw [Finsupp.sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha]) (fun _ ↦ by simp),
    Finsupp.sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha]) (fun _ ↦ by simp),
    Finsupp.sum_eq_single j (fun a _ ha ↦ by simp [Ne.symm ha]) (fun _ ↦ by simp)] at h
  simp only [true_and, and_true, ite_true] at h
  simpa only [eq_comm (a := j)] using h.symm

/-- The scalar coefficients of a multiplicative law are orthogonal idempotents. -/
theorem orthogonalIdempotents_scalarCoeff (hf : f.IsMultiplicative) :
    OrthogonalIdempotents ⇑f.scalarCoeff where
  idem i := by simpa [IsIdempotentElem] using hf.scalarCoeff_mul_scalarCoeff i i
  ortho i j hij := by simpa [hij] using hf.scalarCoeff_mul_scalarCoeff i j

/-- The scalar coefficients of a multiplicative law sum to `1`. -/
theorem sum_scalarCoeff_eq_one (hf : f.IsMultiplicative) :
    f.scalarCoeff.sum (fun _ b ↦ b) = 1 := by
  rw [sum_scalarCoeff, hf.ground_one]

/-- The scalar coefficients of a multiplicative law are a complete family of orthogonal
idempotents, indexed by the degrees below any bound `n` beyond which they vanish. They split the
coefficient algebra into the direct summands `eₖ B` (ring direct factors when it is commutative),
and the law `x ↦ eₖ f x` with values in `eₖ B` is homogeneous of degree `k`
(`PolynomialLaw.IsMultiplicative.isHomogeneousOfDegree_scalarCoeffComponent`). -/
theorem completeOrthogonalIdempotents_scalarCoeff (hf : f.IsMultiplicative) {n : ℕ}
    (hn : ∀ k, n ≤ k → f.scalarCoeff k = 0) :
    CompleteOrthogonalIdempotents fun k : Fin n ↦ f.scalarCoeff k where
  toOrthogonalIdempotents := hf.orthogonalIdempotents_scalarCoeff.embedding Fin.valEmbedding
  complete := by
    have hsupp : f.scalarCoeff.support ⊆ Finset.range n := fun k hk ↦
      Finset.mem_range.2 <| not_le.1 fun h ↦ Finsupp.mem_support_iff.1 hk (hn k h)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f.scalarCoeff k), ← hf.sum_scalarCoeff_eq_one,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ ↦ rfl]

/-- A multiplicative law sends `s • x` to `f (s ⊗ 1) * f x`, where
`f (s ⊗ 1) = ∑ₖ sᵏ ⊗ eₖ` by `PolynomialLaw.toFun_tmul_one`. -/
theorem toFun_smul (hf : f.IsMultiplicative) {S : Type*} [CommSemiring S] [Algebra R S]
    (s : S) (x : S ⊗[R] A) : f.toFun S (s • x) = f.toFun S (s ⊗ₜ[R] 1) * f.toFun S x := by
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    hf.toFun_mul]

/-- The `d`-th scalar coefficient `e_d` of a multiplicative law cuts `f (s ⊗ 1)` down to its
degree-`d` term: `(1 ⊗ e_d) * f (s ⊗ 1) = sᵈ ⊗ e_d`. -/
theorem one_tmul_scalarCoeff_mul_toFun_tmul_one (hf : f.IsMultiplicative) (d : ℕ) {S : Type*}
    [CommSemiring S] [Algebra R S] (s : S) :
    (1 ⊗ₜ[R] f.scalarCoeff d) * f.toFun S (s ⊗ₜ[R] 1) = (s ^ d) ⊗ₜ[R] f.scalarCoeff d := by
  have he := hf.orthogonalIdempotents_scalarCoeff
  simp only [toFun_tmul_one, Finsupp.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finsupp.sum_eq_single d (fun k _ hk ↦ by rw [he.ortho hk.symm, tmul_zero])
    (fun h ↦ by rw [h, mul_zero, tmul_zero]), (he.idem d).eq]

/-- For a multiplicative law `f`, the law `x ↦ e_d f x`, with values in the summand `e_d B` of its
coefficient algebra, is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree_scalarCoeffComponent (hf : f.IsMultiplicative) (d : ℕ) :
    (f.scalarCoeffComponent d).IsHomogeneousOfDegree d :=
  isHomogeneousOfDegree_iff.2 fun S _ _ s x ↦ by
    rw [toFun'_eq_toFun, toFun_scalarCoeffComponent, toFun_scalarCoeffComponent,
      hf.toFun_smul, ← mul_assoc, hf.one_tmul_scalarCoeff_mul_toFun_tmul_one, ← smul_mul_assoc,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A multiplicative law is homogeneous of degree `d` if and only if its `d`-th scalar coefficient
is `1`, that is, if the summand `e_d B` is all of `B`. -/
theorem isHomogeneousOfDegree_iff_scalarCoeff_eq_one (hf : f.IsMultiplicative) {d : ℕ} :
    f.IsHomogeneousOfDegree d ↔ f.scalarCoeff d = 1 := by
  refine ⟨fun h ↦ by rw [h.scalarCoeff_eq, Finsupp.single_eq_same, hf.ground_one], fun h ↦ ?_⟩
  exact scalarCoeffComponent_eq_self h ▸ hf.isHomogeneousOfDegree_scalarCoeffComponent d

/-- A multiplicative law with values in a nontrivial algebra is homogeneous of at most one
degree. -/
theorem eq_of_isHomogeneousOfDegree [Nontrivial B] (hf : f.IsMultiplicative) {d d' : ℕ}
    (hd : f.IsHomogeneousOfDegree d) (hd' : f.IsHomogeneousOfDegree d') : d = d' :=
  hd.eq_of_ground_one_ne_zero (hf.ground_one ▸ one_ne_zero) hd'

/-- A multiplicative law with values in an algebra whose only idempotents are `0` and `1` is
homogeneous of some degree. Together with
`PolynomialLaw.IsMultiplicative.eq_of_isHomogeneousOfDegree`, the degree is unique when the
algebra is nontrivial. -/
theorem exists_isHomogeneousOfDegree (hf : f.IsMultiplicative)
    (hB : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : ∃ d, f.IsHomogeneousOfDegree d := by
  simp_rw [hf.isHomogeneousOfDegree_iff_scalarCoeff_eq_one]
  by_contra! h
  have hzero (k : ℕ) : f.scalarCoeff k = 0 :=
    ((hB _ (hf.orthogonalIdempotents_scalarCoeff.idem k)).resolve_right (h k))
  have h1 : (1 : B) = 0 := by
    rw [← hf.sum_scalarCoeff_eq_one, Finsupp.sum, Finset.sum_eq_zero fun k _ ↦ hzero k]
  exact h 0 (by rw [hzero, h1])

end IsMultiplicative

end PolynomialLaw
