/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Bounded
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Matrices with entries in a bounded set

This file collects estimates for matrices with entries in a bounded set `S` of a topological
semiring or ring `A`. They control products with a matrix near zero, scalar multiples by a family
tending to zero, and determinants.

## Main results

* `TauCeti.Huber.IsBounded.exists_mem_nhds_forall_matrix_mul_mem`: let `A` be commutative, and let
  the additive submonoid `H` of `A` be a neighbourhood of zero. Then `M * N` has entries in `H` for
  every `M` with entries in `S` and every `N` with entries in a neighbourhood of zero that does not
  depend on the matrix sizes.
* `TauCeti.Huber.IsBounded.eventually_forall_matrix_mul_mem`: the same for all `N` near zero, for
  matrices `N` with a fixed finite set of rows and a fixed finite set of columns.
* `TauCeti.Huber.IsBounded.tendsto_matrix_smul`: if `a k` tends to zero in `A` and the matrices
  `s k` eventually have entries in `S`, then `a k • s k` tends to zero.
* `TauCeti.Huber.IsBounded.tendsto_matrix_pow_smul`: the case of the powers of a scalar `ϖ` whose
  image in `A` is topologically nilpotent.
* `TauCeti.Huber.isBounded_image_det`: over a commutative ring with a topological additive group,
  the determinants of the square matrices of a fixed finite size with entries in `S` form a bounded
  set. Applied to the powers of a matrix, this makes the determinant of a matrix with bounded powers
  power-bounded.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], Definition 5.27, for bounded sets.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section CommSemiring

variable {A : Type*} [CommSemiring A] [TopologicalSpace A] {S : Set A}
  {C : Type*} [SetLike C A] [AddSubmonoidClass C A] {H : C}

/-- Let `A` be a commutative semiring with a topology. If `S` is bounded and the additive submonoid
`H` is a neighbourhood of zero, then there is a neighbourhood `V` of zero such that `M * N` has
entries in `H` for all matrices `M` with entries in `S` and `N` with entries in `V`. The same `V`
serves all sizes of the matrices. -/
theorem IsBounded.exists_mem_nhds_forall_matrix_mul_mem (hS : IsBounded S)
    (hH : (H : Set A) ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : A), ∀ {l m n : Type*} [Fintype m] (M : Matrix l m A) (N : Matrix m n A),
      (∀ i j, M i j ∈ S) → (∀ i j, N i j ∈ V) → ∀ i j, (M * N) i j ∈ H := by
  obtain ⟨V, hV, hVS⟩ := isBounded_iff.mp hS H hH
  refine ⟨V, hV, fun M N hM hN i j ↦ ?_⟩
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_comm (M i k) _ ▸ hVS (Set.mul_mem_mul (hN k j) (hM i k))

/-- Let `A` be a commutative semiring with a topology. If `S` is bounded and the additive submonoid
`H` is a neighbourhood of zero, then for all `N` near zero the product `M * N` has entries in `H`
for every matrix `M` with entries in `S`. Here the row and column index types of `N` are finite, and
the row index type of `M` is arbitrary. -/
theorem IsBounded.eventually_forall_matrix_mul_mem {l m n : Type*} [Fintype m] [Finite n]
    (hS : IsBounded S) (hH : (H : Set A) ∈ 𝓝 0) :
    ∀ᶠ N : Matrix m n A in 𝓝 0, ∀ M : Matrix l m A, (∀ i j, M i j ∈ S) →
      ∀ i j, (M * N) i j ∈ H := by
  obtain ⟨V, hV, h⟩ := hS.exists_mem_nhds_forall_matrix_mul_mem hH
  have hN : ∀ᶠ N : Matrix m n A in 𝓝 0, ∀ i j, N i j ∈ V :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      ((continuous_id.matrix_elem i j).tendsto' 0 0 rfl) hV
  filter_upwards [hN] with N hN M hM using h M N hM hN

end CommSemiring

/-- If `a k` tends to zero and the matrices `s k` eventually have entries in a bounded set, then
`a k • s k` tends to zero. -/
theorem IsBounded.tendsto_matrix_smul {A : Type*} [MonoidWithZero A] [TopologicalSpace A]
    {S : Set A} (hS : IsBounded S) {ι m n : Type*} {l : Filter ι} {a : ι → A}
    (ha : Tendsto a l (𝓝 0)) {s : ι → Matrix m n A} (hs : ∀ᶠ k in l, ∀ i j, s k i j ∈ S) :
    Tendsto (fun k ↦ a k • s k) l (𝓝 0) := by
  -- The topology of matrices is by definition the product topology on the entries.
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa using hS.tendsto_mul ha (hs.mono fun k hk ↦ hk i j)

/-- If the image of `ϖ` in `A` is topologically nilpotent and the matrices `s k` eventually have
entries in a bounded set, then `ϖ ^ k • s k` tends to zero. -/
theorem IsBounded.tendsto_matrix_pow_smul {A : Type*} [Semiring A] [TopologicalSpace A]
    {S : Set A} (hS : IsBounded S) {m n R : Type*} [CommSemiring R] [Algebra R A] {ϖ : R}
    (hϖ : IsTopologicallyNilpotent (algebraMap R A ϖ)) {s : ℕ → Matrix m n A}
    (hs : ∀ᶠ k in atTop, ∀ i j, s k i j ∈ S) :
    Tendsto (fun k ↦ ϖ ^ k • s k) atTop (𝓝 0) :=
  (hS.tendsto_matrix_smul hϖ hs).congr fun k ↦ by rw [← map_pow, algebraMap_smul]

section CommRing

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Determinants of matrices with entries in a bounded set form a bounded set.** Each term of
the Leibniz expansion is, up to sign, a product of entries, and finite sums and negatives of
bounded sets are bounded. -/
theorem isBounded_image_det {T : Set A} (hT : IsBounded T) :
    IsBounded (Matrix.det '' {M : Matrix n n A | ∀ i j, M i j ∈ T}) := by
  have hP := isBounded_finsetProd Finset.univ fun (_ : n) _ ↦ hT
  refine (isBounded_finsetSum (Finset.univ : Finset (Equiv.Perm n))
    fun _ _ ↦ hP.union hP.neg).subset ?_
  rintro _ ⟨M, hM, rfl⟩
  rw [Matrix.det_apply]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun σ _ ↦ ?_
  have hσ := Set.finsetProd_mem_finsetProd Finset.univ _ _ fun i _ ↦ hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · exact .inl (by simpa [h] using hσ)
  · exact .inr (by simpa [h] using hσ)

end CommRing

end TauCeti.Huber
