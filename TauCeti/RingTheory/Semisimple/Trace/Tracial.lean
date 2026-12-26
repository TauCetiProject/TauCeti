/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Pi
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Tracial functionals on split semisimple algebras

A linear functional `τ` on an algebra is *tracial* when `τ (x * y) = τ (y * x)`. On a finite product
of matrix algebras every tracial functional is a combination of the traces of the blocks
(`LinearMap.exists_apply_eq_sum_mul_trace_of_map_mul_comm`). Let `T i` be a complete finite family
of pairwise non-isomorphic finite-dimensional simple modules of a semisimple algebra `A` over a
field `K`, and suppose that `A` is split: it maps onto each `End_K(T i)`, as it always does when `K`
is algebraically closed. Then `A` is isomorphic to the product of the `End_K(T i)`
(`IsSemisimpleRing.pi_lsmul_bijective_of_surjective`), so every tracial functional on `A` is
`a ↦ ∑ i, t i * tr(a | T i)` for exactly one vector `t` of scalars, its *trace vector*.

## Main results

* `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul_of_surjective`: existence and
  uniqueness of the trace vector of a tracial functional on a split semisimple algebra.
* `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul`: the case of an algebraically closed
  field.

## References

* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, Chapter 2, §2.5 (traces).
-/

public section

namespace IsSemisimpleRing

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
  [Fintype ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
  [∀ i, Module A (T i)] [∀ i, IsScalarTower K A (T i)] [∀ i, IsSimpleModule A (T i)]
  [∀ i, FiniteDimensional K (T i)]

/-- **The trace vector of a tracial functional.** Let `T i` be a complete finite family of pairwise
non-isomorphic finite-dimensional simple modules of a semisimple algebra `A` over a field `K`, such
that `A` maps onto each `End_K(T i)`. Every tracial functional on `A` is
`a ↦ ∑ i, t i * tr(a | T i)` for exactly one vector `t`. -/
theorem existsUnique_apply_eq_sum_mul_trace_lsmul_of_surjective
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul K K (T i) : A →ₐ[K] Module.End K (T i)))
    (τ : A →ₗ[K] K) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    ∃! t : ι → K, ∀ a, τ a = ∑ i, t i * LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) := by
  classical
  let e := AlgEquiv.ofBijective _ (pi_lsmul_bijective_of_surjective hT hT' hs)
  -- Bases of the `T i` turn `e` into an isomorphism onto a product of matrix algebras.
  let b (i : ι) := Module.finBasis K (T i)
  let e' := e.trans (AlgEquiv.piCongrRight fun i ↦ LinearMap.toMatrixAlgEquiv (b i))
  have he (a : A) (i : ι) : e a i = Algebra.lsmul K K (T i) a := by
    rw [AlgEquiv.ofBijective_apply, AlgHom.pi_apply]
  have he' (a : A) (i : ι) :
      e' a i = LinearMap.toMatrix (b i) (b i) (Algebra.lsmul K K (T i) a) := by
    ext x y
    simp only [e', AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply, he,
      LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  obtain ⟨t, -, ht⟩ := (τ ∘ₗ e'.symm.toLinearMap).exists_apply_eq_sum_mul_trace_of_map_mul_comm
    fun x y ↦ by simp [hτ (e'.symm x)]
  have hsum (a : A) : τ a = ∑ i, t i * LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) := by
    have h := ht (e' a)
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h
    exact h.trans <| Finset.sum_congr rfl fun i _ ↦ by
      rw [he', ← LinearMap.trace_eq_matrix_trace]
  exact ⟨t, hsum, fun s h ↦
    IsSemisimpleModule.eq_of_forall_sum_mul_trace_lsmul_eq_of_surjective hT hs fun a ↦
      (h a).symm.trans (hsum a)⟩

/-- **The trace vector of a tracial functional, over an algebraically closed field.** Let `T i` be a
complete finite family of pairwise non-isomorphic finite-dimensional simple modules of a semisimple
algebra `A`. Every tracial functional on `A` is `a ↦ ∑ i, t i * tr(a | T i)` for exactly one vector
`t`. -/
theorem existsUnique_apply_eq_sum_mul_trace_lsmul [IsAlgClosed K]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i))
    (τ : A →ₗ[K] K) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    ∃! t : ι → K, ∀ a, τ a = ∑ i, t i * LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) :=
  existsUnique_apply_eq_sum_mul_trace_lsmul_of_surjective hT hT'
    (fun _ ↦ IsSimpleModule.lsmul_surjective_of_isAlgClosed K) τ hτ

end IsSemisimpleRing
