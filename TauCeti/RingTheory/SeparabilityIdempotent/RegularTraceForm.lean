/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Separability idempotents from the regular trace form

Let `S` be an algebra over a commutative ring `R`, not necessarily commutative, with a finite
basis `b`, and let `G` be the Gram matrix `Gᵢⱼ = tr(L_{bᵢ bⱼ})` of the regular trace form
`Algebra.regularTraceForm R S`, whose determinant is the regular discriminant
`Algebra.regularDiscr R b`. If this discriminant is a unit of `R`, then

`e = ∑ᵢⱼ (G⁻¹)ᵢⱼ bᵢ ⊗ bⱼ ∈ S ⊗[R] S`

is a separability idempotent of `S` over `R` (`TauCeti.IsSeparabilityIdempotent`). It is
`∑ᵢ bᵢ ⊗ dᵢ` for the family `dᵢ = ∑ⱼ (G⁻¹)ᵢⱼ bⱼ` dual to `b` under the trace form,
`tr(L_{dᵢ bⱼ}) = δᵢⱼ`, that is, the Casimir element of the regular trace form. The unit
hypothesis cannot be dropped: for `ℤ[i]` over `ℤ` with basis `1, i` the regular discriminant is
`-4`, and `ℤ[i]` is ramified at `2`.

Consequences:

* over a field `K`, a finite-dimensional algebra whose regular trace form is nondegenerate has a
  separability idempotent; in characteristic zero this applies to every finite-dimensional
  semisimple algebra (`TauCeti.nondegenerate_regularTraceForm`);
* an `R`-algebra `S` with a finite basis keeps a separability idempotent after base change to
  every commutative `R`-algebra in which the regular discriminant becomes a unit. For an order
  `S` over a domain `R` whose fraction field `K` has characteristic zero, with `K`-span a
  semisimple algebra, the discriminant is nonzero (`Algebra.regularDiscr_ne_zero`): there is one
  nonzero `d : R` such that `A ⊗[R] S` is separable over every `A` in which `d` is invertible.
  For `R = ℤ` this covers `ℤ[1/d]`, `ℤ_l` and `𝔽_l` for every prime `l ∤ d`.

The last statement is what makes separability, and with it the centralizer base-change identity
`TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`, available for `End(X) ⊗ ℤ_l` at
almost all primes `l` when `End(X)` is a `ℤ`-order in a semisimple `ℚ`-algebra, such as the
endomorphism ring of an abelian variety.

## Main results

* `Module.Basis.isSeparabilityIdempotent_sum_inv_regularTraceForm_tmul`: if the regular
  discriminant of `b` is a unit, `∑ᵢⱼ (G⁻¹)ᵢⱼ bᵢ ⊗ bⱼ` is a separability idempotent.
* `Module.Basis.exists_isSeparabilityIdempotent_baseChange`: `A ⊗[R] S` has a separability
  idempotent over `A` when the image of the regular discriminant in `A` is a unit.
* `TauCeti.exists_isSeparabilityIdempotent_of_nondegenerate`: over a field, a nondegenerate
  regular trace form gives a separability idempotent.
* `TauCeti.exists_isSeparabilityIdempotent`: a finite-dimensional semisimple algebra over a field
  of characteristic zero has a separability idempotent.
* `TauCeti.exists_ne_zero_forall_isSeparabilityIdempotent_baseChange`: an order in a semisimple
  algebra over a fraction field of characteristic zero becomes separable after inverting one
  nonzero element of the base.

## References

* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in
  Mathematics 181, Springer, 1971, Chapter II.
-/

public section

open Algebra LinearMap Matrix TensorProduct

namespace Module.Basis

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (b : Basis ι R S)

/-- The family `dᵢ = ∑ⱼ (G⁻¹)ᵢⱼ bⱼ` dual to `b` under the regular trace form, where `G` is the
Gram matrix of the regular trace form in `b`. -/
private noncomputable def regularTraceDual (i : ι) : S :=
  b.equivFun.symm ((BilinForm.toMatrix b (regularTraceForm R S))⁻¹ i)

/-- The regular trace form pairs `x` with a vector of coordinates `v` as `v ᵥ* G`. -/
private theorem regularTraceForm_apply_basis (x : S) (i : ι) :
    regularTraceForm R S x (b i) =
      (b.equivFun x ᵥ* BilinForm.toMatrix b (regularTraceForm R S)) i := by
  rw [BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, repr_self, dotProduct_mulVec,
    equivFun_apply]
  simp [dotProduct, Finsupp.single_apply]

variable {b}

/-- **The coordinates of `x` are its pairings with the dual family:** `bᵢ*(x) = tr(L_{dᵢ x})`. -/
private theorem regularTraceForm_regularTraceDual (h : IsUnit (regularDiscr R b)) (i : ι)
    (x : S) :
    regularTraceForm R S (b.regularTraceDual i) x = b.repr x i := by
  rw [regularDiscr_eq_det_toMatrix_regularTraceForm] at h
  rw [BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, regularTraceDual, ← equivFun_apply,
    LinearEquiv.apply_symm_apply, dotProduct_mulVec, ← Matrix.mul_apply_eq_vecMul,
    nonsing_inv_mul _ h]
  simp [Matrix.one_apply, dotProduct]

/-- **Expansion in the dual family:** `x = ∑ᵢ tr(L_{x bᵢ}) dᵢ`. -/
private theorem sum_regularTraceForm_smul_regularTraceDual (h : IsUnit (regularDiscr R b))
    (x : S) :
    ∑ i, regularTraceForm R S x (b i) • b.regularTraceDual i = x := by
  rw [regularDiscr_eq_det_toMatrix_regularTraceForm] at h
  apply b.equivFun.injective
  simp only [map_sum, map_smul, regularTraceDual, LinearEquiv.apply_symm_apply,
    regularTraceForm_apply_basis]
  have hv : (b.equivFun x ᵥ* BilinForm.toMatrix b (regularTraceForm R S)) ᵥ*
      (BilinForm.toMatrix b (regularTraceForm R S))⁻¹ = b.equivFun x := by
    rw [Matrix.vecMul_vecMul, mul_nonsing_inv _ h, Matrix.vecMul_one]
  ext k
  simpa [Matrix.vecMul, dotProduct] using congrFun hv k

/-- The separability element in terms of the dual family. -/
private theorem sum_inv_regularTraceForm_tmul_eq :
    ∑ i, ∑ j, (BilinForm.toMatrix b (regularTraceForm R S))⁻¹ i j • (b i ⊗ₜ[R] b j) =
      ∑ i, b i ⊗ₜ[R] b.regularTraceDual i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [regularTraceDual, equivFun_symm_apply, tmul_sum, tmul_smul]

/-- The product `∑ᵢ bᵢ dᵢ` of the separability element is `1`: both have the same pairing
`tr(L_y)` with every `y`. -/
private theorem sum_mul_regularTraceDual (h : IsUnit (regularDiscr R b)) :
    ∑ i, b i * b.regularTraceDual i = 1 := by
  refine b.ext_elem fun k ↦ ?_
  rw [← regularTraceForm_regularTraceDual h, ← regularTraceForm_regularTraceDual h, map_sum]
  -- `tr(L_y)`, computed in the basis `b`, is `∑ᵢ tr(L_{dᵢ y bᵢ}) = ∑ᵢ tr(L_{y bᵢ dᵢ})`.
  have htrace (y : S) :
      regularTraceForm R S y 1 = ∑ i, regularTraceForm R S y (b i * b.regularTraceDual i) := by
    rw [regularTraceForm_apply, mul_one, trace_eq_matrix_trace R b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coe_lmul_eq_mul, LinearMap.mul_apply',
      ← regularTraceForm_regularTraceDual h,
      (regularTraceForm_isSymm R S).eq, regularTraceForm_apply, regularTraceForm_apply, mul_assoc]
  exact (htrace _).symm

/-- **The trace-form separability idempotent.** Let `b` be a finite basis of an `R`-algebra `S`
and `G` the Gram matrix of the regular trace form in `b`. If the regular discriminant `det G` is
a unit, then `∑ᵢⱼ (G⁻¹)ᵢⱼ bᵢ ⊗ bⱼ` is a separability idempotent of `S` over `R`. -/
theorem isSeparabilityIdempotent_sum_inv_regularTraceForm_tmul (h : IsUnit (regularDiscr R b)) :
    TauCeti.IsSeparabilityIdempotent R S
      (∑ i, ∑ j, (BilinForm.toMatrix b (regularTraceForm R S))⁻¹ i j • (b i ⊗ₜ[R] b j)) := by
  rw [sum_inv_regularTraceForm_tmul_eq]
  refine ⟨by simpa using sum_mul_regularTraceDual h, fun a ↦ ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]
  -- expand `a bᵢ` in the basis `b` and `dₖ a` in the dual family; the coefficients agree
  conv_lhs =>
    enter [2, i]
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    enter [2, k]
    rw [← sum_regularTraceForm_smul_regularTraceDual h (b.regularTraceDual k * a)]
  simp only [sum_tmul, tmul_sum, smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← regularTraceForm_regularTraceDual h, regularTraceForm_apply, regularTraceForm_apply,
    mul_assoc]

/-- **Separability after base change.** If the image in a commutative `R`-algebra `A` of the
regular discriminant of a finite basis of `S` is a unit, then `A ⊗[R] S` has a separability
idempotent over `A`. -/
theorem exists_isSeparabilityIdempotent_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (h : IsUnit (algebraMap R A (regularDiscr R b))) :
    ∃ e, TauCeti.IsSeparabilityIdempotent A (A ⊗[R] S) e := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hb : regularDiscr A (b.baseChange A) = algebraMap R A (regularDiscr R b) := by
    rw [← regularDiscr_baseChange A (b : ι → S)]
    exact congrArg _ (funext fun i ↦ baseChange_apply A b i)
  exact ⟨_, (b.baseChange A).isSeparabilityIdempotent_sum_inv_regularTraceForm_tmul (hb ▸ h)⟩

end Module.Basis

namespace TauCeti

section Field

variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Over a field, a finite-dimensional algebra whose regular trace form is nondegenerate has a
separability idempotent. -/
theorem exists_isSeparabilityIdempotent_of_nondegenerate
    (h : (regularTraceForm K A).Nondegenerate) : ∃ e, IsSeparabilityIdempotent K A e := by
  classical
  let b := Module.finBasis K A
  refine ⟨_, b.isSeparabilityIdempotent_sum_inv_regularTraceForm_tmul ?_⟩
  rw [regularDiscr_eq_det_toMatrix_regularTraceForm, isUnit_iff_ne_zero,
    ← BilinForm.nondegenerate_iff_det_ne_zero]
  exact h

/-- **A semisimple algebra in characteristic zero is separable.** A finite-dimensional semisimple
algebra over a field of characteristic zero has a separability idempotent. -/
theorem exists_isSeparabilityIdempotent [CharZero K] [IsSemisimpleRing A] :
    ∃ e, IsSeparabilityIdempotent K A e :=
  exists_isSeparabilityIdempotent_of_nondegenerate K A nondegenerate_regularTraceForm

end Field

/-- **Orders in semisimple algebras are separable away from finitely many primes.** Let `S` be a
finite free algebra over a domain `R` whose fraction field `K` has characteristic zero, embedded
by an injective algebra map `f` in a semisimple `K`-algebra `E` so that its image spans `E`. Then
there is a nonzero `d : R` such that `A ⊗[R] S` has a separability idempotent over every
commutative `R`-algebra `A` in which `d` becomes a unit. -/
theorem exists_ne_zero_forall_isSeparabilityIdempotent_baseChange {R K S E : Type*}
    [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K] [Ring S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] [Ring E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [IsSemisimpleRing E] (f : S →ₐ[R] E) (hf : Function.Injective f)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∀ (A : Type*) [CommRing A] [Algebra R A],
      IsUnit (algebraMap R A d) → ∃ e, IsSeparabilityIdempotent A (A ⊗[R] S) e := by
  classical
  let b := Module.Free.chooseBasis R S
  exact ⟨regularDiscr R b, regularDiscr_ne_zero f hf hspan b,
    fun A _ _ h ↦ b.exists_isSeparabilityIdempotent_baseChange A h⟩

end TauCeti
