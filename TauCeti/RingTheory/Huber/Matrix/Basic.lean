/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Nakayama for a matrix with topologically nilpotent entries

Over a complete nonarchimedean ring, `1 - B` is invertible as soon as every entry of `B` is
topologically nilpotent, and consequently a family satisfying `yᵢ = ∑ⱼ Bᵢⱼ • yⱼ` vanishes.

The vanishing argument is split from its topological input. Once `1 - B` is a unit the conclusion
is pure algebra, and `TauCeti.eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul` states it that way
in `TauCeti.LinearAlgebra.Matrix.Module`, where it needs no ring theory at all: the module `P`
carries **no topology**, and `A` need not be commutative, which is what lets it be applied where
`P` is an abstract subquotient. This file supplies only the topological input.

The file also shows, by the Leibniz expansion, that over a ring with a topological additive
group the determinants of the matrices with entries in a bounded set form a bounded set. Applied
to the powers of a matrix, this makes the determinant of a matrix with bounded powers
power-bounded. Two further estimates concern matrices with entries in a bounded set `S`: products
`M * N` with `M` over `S` are uniformly small for `N` near zero, and `ϖ ^ k • s k` tends to zero for
matrices `s k` over `S` when `ϖ` is topologically nilpotent.

## Main results

* `TauCeti.Huber.isTopologicallyNilpotent_one_sub_det_one_sub`: `1 - det (1 - B)` is topologically
  nilpotent.
* `TauCeti.Huber.isUnit_one_sub_of_isTopologicallyNilpotent_entries`: hence `1 - B` is a unit.
* `TauCeti.Huber.eq_zero_of_isTopologicallyNilpotent_entries_of_forall_eq_sum_smul`: the
  topological criterion combined with the algebraic core, which is imported from
  `TauCeti.LinearAlgebra.Matrix.Module`.
* `TauCeti.Huber.isBounded_image_det`: over a ring with a topological additive group, the
  determinants of the matrices with entries in a bounded set form a bounded set.
* `TauCeti.Huber.IsBounded.exists_mem_nhds_forall_matrix_mul_mem`: if an additive submonoid `H` is a
  neighbourhood of zero, then `M * N` has entries in `H` for every `M` with entries in a bounded set
  and every `N` with entries in a neighbourhood of zero that does not depend on the matrix sizes.
* `TauCeti.Huber.IsBounded.eventually_forall_matrix_mul_mem`: the same for all `N` near zero, for
  matrices `N` of a fixed finite size.
* `TauCeti.Huber.IsBounded.tendsto_matrix_pow_smul`: if `ϖ` is topologically nilpotent and the
  matrices `s k` have entries in a bounded set, then `ϖ ^ k • s k` tends to zero.

## References

* [S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert],
  §3.7.2/1, where this is the algebraic engine behind closedness of finitely generated submodules.

## Provenance

AINTLIB (`github.com/CBirkbeck/AINTLIB` @ `37bbdaeb9`, Apache-2.0) has all three of the
topological statements in `projects/AdicSpaces/Adic spaces/Bounded.lean` —
`IsTopologicallyNilpotent.one_sub_det_one_sub_matrix` (:666),
`IsTopologicallyNilpotent.isUnit_one_sub_matrix` (:704) and
`eq_zero_of_forall_eq_sum_topNilp_smul` (:740) — and takes **the same route**: lift to the
power-bounded subring, reduce modulo the topologically nilpotent ideal, apply `RingHom.map_det`,
then `Matrix.isUnit_iff_isUnit_det`. This module was written against this repository's own API and
compared afterwards; since the routes coincide it should be read as a re-derivation of that
argument rather than an independent one. Nothing was copied: the names differ throughout, the
hypotheses here are the plain nonarchimedean bundle rather than AINTLIB's section variables, the
vanishing step goes through Mathlib's `Matrix.Module` action, and the algebraic core is split out,
which AINTLIB does not do.
-/

public section

open scoped Matrix.Module

namespace TauCeti.Huber

/-! ### The determinant modulo topologically nilpotent entries -/

section Topological

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The entries of `B`, viewed in `A°`. Topologically nilpotent elements are power-bounded, so
this is well defined, and it is what puts `B` inside the ideal `A°°` where the determinant
computation happens. -/
private def toPowerBoundedMatrix (B : Matrix n n A)
    (hB : ∀ i j, IsTopologicallyNilpotent (B i j)) : Matrix n n (powerBoundedSubring A) :=
  Matrix.of fun i j ↦ ⟨B i j, mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent (hB i j))⟩

/-- **The determinant of `1 - B` is `1` up to a topologically nilpotent error.** Every entry of
`B` lies in the ideal `A°°` of `A°`, so `1 - B` reduces to the identity modulo that ideal and its
determinant reduces to `1`. -/
theorem isTopologicallyNilpotent_one_sub_det_one_sub {B : Matrix n n A}
    (hB : ∀ i j, IsTopologicallyNilpotent (B i j)) :
    IsTopologicallyNilpotent (1 - (1 - B).det) := by
  set I := topologicallyNilpotentIdeal A with _
  set B' := toPowerBoundedMatrix B hB with hB'
  have hmap : (Ideal.Quotient.mk I).mapMatrix (1 - B') = 1 := by
    ext i j
    have hzero : Ideal.Quotient.mk I (B' i j) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_topologicallyNilpotentIdeal.mpr (hB i j))
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, hzero,
      Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)]
  have hmod : Ideal.Quotient.mk I (1 - B').det = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  have hmem : (1 : powerBoundedSubring A) - (1 - B').det ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmod, map_one, sub_self]
  have hcoemap : (powerBoundedSubring A).subtype.mapMatrix (1 - B') = 1 - B := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      hB', toPowerBoundedMatrix, apply_ite ((↑) : powerBoundedSubring A → A)]
  have hcoe : ((1 - B').det : A) = (1 - B).det := by
    simpa only [← RingHom.map_det, Subring.coe_subtype] using
      congrArg Matrix.det hcoemap
  simpa [hcoe] using (mem_topologicallyNilpotentIdeal.mp hmem)

end Topological

/-! ### Bounded determinants -/

section Bounded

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

end Bounded

/-! ### Matrices with entries in a bounded set -/

section BoundedEntries

open Filter Topology

variable {A : Type*} [TopologicalSpace A] {S : Set A}

section CommSemiring

variable [CommSemiring A] {C : Type*} [SetLike C A] [AddSubmonoidClass C A] {H : C}

/-- If `S` is bounded and the additive submonoid `H` is a neighbourhood of zero, then there is a
neighbourhood `V` of zero such that `M * N` has entries in `H` for all matrices `M` with entries in
`S` and `N` with entries in `V`. The same `V` serves all sizes of the matrices. -/
theorem IsBounded.exists_mem_nhds_forall_matrix_mul_mem (hS : IsBounded S)
    (hH : (H : Set A) ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : A), ∀ {l m n : Type*} [Fintype m] (M : Matrix l m A) (N : Matrix m n A),
      (∀ i j, M i j ∈ S) → (∀ i j, N i j ∈ V) → ∀ i j, (M * N) i j ∈ H := by
  obtain ⟨V, hV, hVS⟩ := isBounded_iff.mp hS H hH
  refine ⟨V, hV, fun M N hM hN i j ↦ ?_⟩
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_comm (M i k) _ ▸ hVS (Set.mul_mem_mul (hN k j) (hM i k))

/-- If `S` is bounded and the additive submonoid `H` is a neighbourhood of zero, then for all `N`
near zero the product `M * N` has entries in `H` for every matrix `M` with entries in `S`. -/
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

/-- If the image of `ϖ` in `A` is topologically nilpotent and the matrices `s k` have entries in a
bounded set, then `ϖ ^ k • s k` tends to zero. -/
theorem IsBounded.tendsto_matrix_pow_smul [Semiring A] {m n R : Type*} [CommSemiring R]
    [Algebra R A] (hS : IsBounded S) {ϖ : R} (hϖ : IsTopologicallyNilpotent (algebraMap R A ϖ))
    {s : ℕ → Matrix m n A} (hs : ∀ k i j, s k i j ∈ S) :
    Tendsto (fun k ↦ ϖ ^ k • s k) atTop (𝓝 0) := by
  -- The topology of matrices is by definition the product topology on the entries.
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa [Algebra.smul_def (A := A)] using hS.tendsto_mul hϖ (.of_forall fun k ↦ hs k i j)

end BoundedEntries

/-! ### Invertibility, and Nakayama -/

section Complete

variable {A : Type*} [CommRing A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsUniformAddGroup A] [NonarchimedeanRing A] {n : Type*} [Fintype n] [DecidableEq n]

/-- **`1 - B` is invertible when every entry of `B` is topologically nilpotent.** The determinant
is `1` minus a topologically nilpotent element, hence a unit by the geometric series, and a square
matrix over a commutative ring is a unit exactly when its determinant is. -/
theorem isUnit_one_sub_of_isTopologicallyNilpotent_entries {B : Matrix n n A}
    (hB : ∀ i j, IsTopologicallyNilpotent (B i j)) : IsUnit (1 - B) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simpa using (isTopologicallyNilpotent_one_sub_det_one_sub hB).isUnit_one_sub

omit [DecidableEq n] in
/-- **Nakayama for topologically nilpotent entries.** If every entry of `B` is topologically
nilpotent and `yᵢ = ∑ⱼ Bᵢⱼ • yⱼ` for every `i`, then the whole family vanishes. This is
`TauCeti.eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul` with its hypothesis discharged; a
consumer wanting a single coordinate applies `congrFun`. -/
theorem eq_zero_of_isTopologicallyNilpotent_entries_of_forall_eq_sum_smul {P : Type*}
    [AddCommGroup P] [Module A P] {B : Matrix n n A} (hB : ∀ i j, IsTopologicallyNilpotent (B i j))
    {y : n → P} (hy : ∀ i, y i = ∑ j, B i j • y j) : y = 0 := by
  classical
  exact eq_zero_of_isUnit_one_sub_of_forall_eq_sum_smul
    (isUnit_one_sub_of_isTopologicallyNilpotent_entries hB) hy

end Complete

end TauCeti.Huber
