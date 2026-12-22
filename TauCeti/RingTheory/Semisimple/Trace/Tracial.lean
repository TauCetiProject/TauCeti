/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Tracial functionals on split semisimple algebras

A linear functional `τ` on an algebra is *tracial* when `τ (x * y) = τ (y * x)`. On a full matrix
algebra every tracial functional is a multiple of the trace. Hence, if `T i` is a complete finite
family of pairwise non-isomorphic simple modules of a semisimple algebra `A` over an algebraically
closed field, all finite-dimensional, every tracial functional on `A` is
`a ↦ ∑ i, t i * tr(a | T i)` for exactly one vector `t` of scalars, its *trace vector*.

## Main results

* `TauCeti.Matrix.apply_eq_trace_smul_of_tracial`: a tracial linear map on a matrix algebra is
  `M ↦ trace M • τ (single i i 1)`.
* `LinearMap.exists_forall_apply_eq_mul_trace_of_tracial`: a tracial functional on `End V` is a
  multiple of the trace.
* `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul`: existence and uniqueness of the
  trace vector of a tracial functional.
-/

public section

namespace TauCeti

/-- **Uniqueness of the matrix trace.** A tracial linear map `τ` on a matrix algebra sends `M` to
`trace M • τ (single i i 1)`, for any index `i`. -/
theorem Matrix.apply_eq_trace_smul_of_tracial {R N n : Type*} [CommSemiring R] [AddCommMonoid N]
    [Module R N] [Fintype n] [DecidableEq n] (τ : Matrix n n R →ₗ[R] N)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (i : n) (x : Matrix n n R) :
    τ x = x.trace • τ (Matrix.single i i 1) := by
  have hsingle (j k : n) :
      τ (Matrix.single j k 1) = if j = k then τ (Matrix.single i i 1) else 0 := by
    have h : Matrix.single j k (1 : R) = Matrix.single j i 1 * Matrix.single i k 1 := by simp
    rw [h, hτ]
    split_ifs with hjk
    · simp [hjk]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hjk), map_zero]
  have h (j k : n) : τ (Matrix.single j k (x j k)) =
      if j = k then x j k • τ (Matrix.single i i 1) else 0 := by
    rw [← mul_one (x j k), ← smul_eq_mul, ← Matrix.smul_single, map_smul, hsingle, smul_ite,
      smul_zero, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
    Matrix.diag_apply, Finset.sum_smul]

/-- **Uniqueness of the trace on `End V`**: every tracial functional is a multiple of the trace. -/
theorem _root_.LinearMap.exists_forall_apply_eq_mul_trace_of_tracial {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (τ : Module.End R V →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    ∃ c : R, ∀ f, τ f = c * LinearMap.trace R V f := by
  classical
  let b := Module.Free.chooseBasis R V
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R V) with h | ⟨⟨i⟩⟩
  · have : Subsingleton V := b.repr.toEquiv.subsingleton
    exact ⟨0, fun f ↦ by rw [Subsingleton.elim f 0, map_zero, zero_mul]⟩
  · let e := LinearMap.toMatrixAlgEquiv b
    refine ⟨τ (e.symm (Matrix.single i i 1)), fun f ↦ ?_⟩
    have := Matrix.apply_eq_trace_smul_of_tracial (τ ∘ₗ e.symm.toLinearMap)
      (fun x y ↦ by simp [hτ (e.symm x)]) i (e f)
    have htr : (e f).trace = LinearMap.trace R V f := (LinearMap.trace_eq_matrix_trace R b f).symm
    rw [htr, smul_eq_mul, mul_comm] at this
    simpa using this

end TauCeti

namespace IsSemisimpleRing

variable {K A ι : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
  [Fintype ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
  [∀ i, Module A (T i)] [∀ i, IsScalarTower K A (T i)] [∀ i, IsSimpleModule A (T i)]
  [∀ i, FiniteDimensional K (T i)]

/-- **The trace vector of a tracial functional.** Let `T i` be a complete family of pairwise
non-isomorphic simple modules of a semisimple algebra `A` over an algebraically closed field. Every
tracial functional on `A` is `a ↦ ∑ i, t i * tr(a | T i)` for exactly one vector `t`. -/
theorem existsUnique_apply_eq_sum_mul_trace_lsmul
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i))
    (τ : A →ₗ[K] K) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    ∃! t : ι → K, ∀ a, τ a = ∑ i, t i * LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) := by
  classical
  let Φ : A →ₐ[K] ∀ i, Module.End K (T i) := AlgHom.pi fun i ↦ Algebra.lsmul K K (T i)
  have hΦ (a : A) (i : ι) : Φ a i = Algebra.lsmul K K (T i) a := rfl
  -- An element acting as zero on every `T i` lies in every maximal left ideal.
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ by
    rw [← Submodule.mem_bot A, ← IsSemisimpleRing.jacobson_eq_bot A]
    refine Ideal.mem_sInf.mpr fun {I} hI ↦ ?_
    obtain ⟨i, ⟨e⟩⟩ := hT' I ⟨hI⟩
    have hz : x • Submodule.Quotient.mk (p := I) (1 : A) = 0 := e.injective <| by
      simpa [hΦ] using LinearMap.congr_fun (congrFun hx i) (e (Submodule.Quotient.mk 1))
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hz
  have hsurj : Function.Surjective Φ := fun f ↦
    (IsSemisimpleModule.exists_forall_lsmul_eq hT f).imp fun _ h ↦ funext h
  let e := AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hsingle (i : ι) : ∃ c : K, ∀ f : Module.End K (T i),
      τ (e.symm (Pi.single i f)) = c * LinearMap.trace K (T i) f :=
    LinearMap.exists_forall_apply_eq_mul_trace_of_tracial
      (τ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single K (fun i ↦ Module.End K (T i)) i) fun x y ↦ by
        simp [Pi.single_mul, hτ (e.symm (Pi.single i x))]
  choose t ht using hsingle
  have hsum (a : A) : τ a = ∑ i, t i * LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) := by
    have : a = ∑ i, e.symm (Pi.single i (Φ a i)) := by
      rw [← map_sum, Finset.univ_sum_single, AlgEquiv.eq_symm_apply]
      rfl
    conv_lhs => rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ht i _
  refine ⟨t, hsum, fun s hs ↦ funext fun i ↦ sub_eq_zero.mp ?_⟩
  refine Fintype.linearIndependent_iff.mp (IsSemisimpleModule.linearIndependent_trace_lsmul
    (k := K) hT) (fun i ↦ s i - t i) (LinearMap.ext fun a ↦ ?_) i
  simpa [sub_mul, sub_eq_zero] using (hs a).symm.trans (hsum a)

end IsSemisimpleRing
