/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Casimir
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Separability idempotents from the regular trace form

Let `S` be an algebra over a commutative ring `R`, not necessarily commutative, with a finite
basis `b`, and let `G` be the Gram matrix `Gᵢⱼ = tr(L_{bᵢ bⱼ})` of the regular trace form
`Algebra.regularTraceForm R S`, whose determinant is the regular discriminant
`Algebra.regularDiscr R b`. If this discriminant is a unit of `R`, then

`e = ∑ᵢⱼ (G⁻¹)ᵢⱼ bᵢ ⊗ bⱼ ∈ S ⊗[R] S`

is a separability idempotent of `S` over `R` (`TauCeti.IsSeparabilityIdempotent`). The unit
discriminant makes the trace form a perfect pairing (`Module.Basis.isPerfPair_of_isUnit_det`), and
`e` is `∑ᵢ bᵢ ⊗ dᵢ` for the left dual basis `dᵢ = ∑ⱼ (G⁻¹)ᵢⱼ bⱼ` of `b` under the trace form
(`LinearMap.leftDualBasis`), `tr(L_{dᵢ bⱼ}) = δᵢⱼ`, that is, the Casimir element of the regular
trace form. The unit hypothesis cannot be dropped: for `ℤ[i]` over `ℤ` with basis `1, i` the
regular discriminant is `-4`, and `ℤ[i]` is ramified at `2`.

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
* `AlgHom.exists_ne_zero_forall_isSeparabilityIdempotent_baseChange`: an order in a semisimple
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
  [DecidableEq ι] {b : Basis ι R S}

/-- **The trace-form separability idempotent.** Let `b` be a finite basis of an `R`-algebra `S`
and `G` the Gram matrix of the regular trace form in `b`. If the regular discriminant `det G` is
a unit, then `∑ᵢⱼ (G⁻¹)ᵢⱼ bᵢ ⊗ bⱼ`, the Casimir `LinearMap.casimir` of the regular trace form, is
a separability idempotent of `S` over `R`. -/
theorem isSeparabilityIdempotent_sum_inv_regularTraceForm_tmul (h : IsUnit (regularDiscr R b)) :
    TauCeti.IsSeparabilityIdempotent R S
      (∑ i, ∑ j, (BilinForm.toMatrix b (regularTraceForm R S))⁻¹ i j • (b i ⊗ₜ[R] b j)) := by
  set p := regularTraceForm R S
  have : p.IsPerfPair := by
    rw [regularDiscr_eq_det_toMatrix_regularTraceForm] at h
    exact b.isPerfPair_of_isUnit_det b p h
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  set d := p.leftDualBasis b
  -- the element is the Casimir `∑ᵢ bᵢ ⊗ dᵢ` of `p`, for the left dual basis `d` of `b`
  have he : ∑ i, ∑ j, (BilinForm.toMatrix b p)⁻¹ i j • (b i ⊗ₜ[R] b j) = ∑ i, b i ⊗ₜ[R] d i :=
    (p.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul b b).symm.trans
      (p.casimir_eq_sum_tmul_leftDualBasis b)
  -- `∑ᵢ bᵢ dᵢ = 1`: both have the same pairing `tr(L_y)` with every `y`
  have hsum : ∑ i, b i * d i = 1 := by
    refine b.ext_elem fun k ↦ ?_
    rw [← p.apply_leftDualBasis_eq_repr b, ← p.apply_leftDualBasis_eq_repr b, map_sum]
    -- `tr(L_y)`, computed in the basis `b`, is `∑ᵢ tr(L_{dᵢ y bᵢ}) = ∑ᵢ tr(L_{y bᵢ dᵢ})`.
    have htrace (y : S) : p y 1 = ∑ i, p y (b i * d i) := by
      rw [regularTraceForm_apply, mul_one, trace_eq_matrix_trace R b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coe_lmul_eq_mul, LinearMap.mul_apply',
        ← p.apply_leftDualBasis_eq_repr b, (regularTraceForm_isSymm R S).eq,
        regularTraceForm_apply, regularTraceForm_apply, mul_assoc]
    exact (htrace _).symm
  rw [he]
  refine ⟨by simpa using hsum, fun a ↦ ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]
  -- `∑ᵢ bᵢ ⊗ dᵢ` is the Casimir element of the trace `y ↦ tr(L_y)`, so it commutes with `a`
  refine TensorProduct.sum_mul_tmul_eq_sum_tmul_mul Finset.univ
    (fun y ↦ LinearMap.trace R S (lmul R S y))
    (fun x y ↦ by simpa using (regularTraceForm_isSymm R S).eq x y) (fun x ↦ ?_) (fun x ↦ ?_) a
  · conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← p.apply_leftDualBasis_eq_repr b, (regularTraceForm_isSymm R S).eq]
    simp [p, d]
  · conv_rhs => rw [← p.sum_apply_smul_leftDualBasis b x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(regularTraceForm_isSymm R S).eq]
    simp [p, d]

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

end TauCeti

namespace AlgHom

/-- **Orders in semisimple algebras become separable after inverting one nonzero element.** Let
`S` be a finite free algebra over a domain `R` whose fraction field `K` has characteristic zero,
embedded by an injective algebra map `f` in a semisimple `K`-algebra `E` so that its image spans
`E`. Then there is a nonzero `d : R` such that `A ⊗[R] S` has a separability idempotent over every
commutative `R`-algebra `A` in which `d` becomes a unit. -/
theorem exists_ne_zero_forall_isSeparabilityIdempotent_baseChange {R K S E : Type*}
    [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K] [Ring S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] [Ring E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [IsSemisimpleRing E] (f : S →ₐ[R] E) (hf : Function.Injective f)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∀ (A : Type*) [CommRing A] [Algebra R A],
      IsUnit (algebraMap R A d) → ∃ e, TauCeti.IsSeparabilityIdempotent A (A ⊗[R] S) e := by
  classical
  let b := Module.Free.chooseBasis R S
  exact ⟨regularDiscr R b, regularDiscr_ne_zero f hf hspan b,
    fun A _ _ h ↦ b.exists_isSeparabilityIdempotent_baseChange A h⟩

end AlgHom
