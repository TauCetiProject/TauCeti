/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual

/-!
# Maximal minors and kernel lengths over discrete valuation rings

Let `A` be a matrix over a discrete valuation ring `O` with columns indexed by a finite type `k`,
and let `a ≠ 0` in `O`. The length of the kernel of `A` acting on `(O ⧸ Ideal.span {a}) ^ k`
equals the least additive valuation of a maximal minor of the matrix formed by stacking the rows
of `A` and of `a • 1`.

The proof has two steps:
1. The kernel of `A` on `(O ⧸ Ideal.span {a}) ^ k` is the orthogonal of `A.rowLattice a`, hence
   isomorphic via `Submodule.orthogonalPiEquiv` to
   `Hom_O((k → O) ⧸ A.rowLattice a, O ⧸ Ideal.span {a})`. Since `(k → O) ⧸ A.rowLattice a` is
   annihilated by `a ≠ 0`, `TauCeti.length_linearMap_quotient_span_singleton_right`
   shows this Hom module has the same length as `(k → O) ⧸ A.rowLattice a`.
2. For any matrix `M : Matrix ι k O` with `Nonempty (k → ι)`, the quotient
   `(k → O) ⧸ Submodule.span O (Set.range M.row)` has length equal to the least valuation of a
   maximal minor `(M.submatrix f id).det` (`Matrix.isLeast_length_quotient_span_range_row`): every
   choice of `k` rows spans a sublattice whose colength is the valuation of the corresponding minor
   (`Matrix.length_quotient_span_range_eq_addVal_det`), while if the quotient has finite length
   the row submodule is spanned by the rows of a square matrix
   (`IsDiscreteValuationRing.exists_matrix_span_range_row_eq`) whose determinant is divisible by
   any common divisor of those minors (`Matrix.dvd_det_of_forall_row_mem_span`).

The general matrix definitions and the kernel/Hom length identity live in
`TauCeti.LinearAlgebra.Matrix.RowLattice`; the general row-span colength theorem lives in
`TauCeti.RingTheory.DiscreteValuationRing.Length`.

## Main results

* `Matrix.isLeast_length_quotient_rowLattice`: specialization to `M = A.fromRows (a • 1)`.
* `Matrix.isLeast_length_ker`: for a ring homomorphism `ev : Λ →+* O` into a discrete
  valuation ring with `ev a ≠ 0`, the length of `(A.map ev).ker (O ⧸ Ideal.span {ev a})`
  is the least `addVal O (ev P)` for `P ∈ A.rowLatticeMinors a`.
* `Matrix.length_ker_le_addVal_det`: for a square matrix `M` over a discrete valuation ring `O`
  and any `a : O` (including `a = 0`), the kernel of `M` on `(O ⧸ Ideal.span {a}) ^ k` has
  length at most `addVal O M.det`.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `src/Lib/General/Algebra/SharpMinors.lean` (`Matrix.isLeast_length_quotient_rowLattice`,
  `Matrix.isLeast_length_ker`) and `src/Lib/General/Algebra/FittingIdealsAndLengths.lean`
  (`New.length_ker_le_addVal_det`, generalized here to arbitrary `a : O` including `a = 0`).

## References

* N. Bourbaki, *Algebra*, Chapter VII, §4 (Elementary divisors).
* S. Lang, *Algebra*, Chapter III, §7 (Modules over principal ideal domains).
-/

public section

noncomputable section

open Matrix Module Submodule IsDiscreteValuationRing

namespace Matrix

section DVR

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Fintype k] [DecidableEq k]

/-- Over a discrete valuation ring `O`, the quotient of `k → O` by `A.rowLattice a` has length
equal to the least valuation of a maximal minor in `A.rowLatticeMinors a`. -/
theorem isLeast_length_quotient_rowLattice (A : Matrix r k O) (a : O) :
    IsLeast (addVal O '' A.rowLatticeMinors a) (length O ((k → O) ⧸ A.rowLattice a)) := by
  have : Nonempty (k → r ⊕ k) := ⟨.inr⟩
  rw [rowLatticeMinors_eq_range, rowLattice_eq_span]
  exact isLeast_length_quotient_span_range_row (A.fromRows (a • (1 : Matrix k k O)))

/-- For a matrix `A` over a commutative ring `Λ` with columns indexed by a finite type `k`, and a
ring homomorphism `ev : Λ →+* O` into a discrete valuation ring with `ev a ≠ 0`, the length of
`(A.map ev).ker (O ⧸ Ideal.span {ev a})` is the least `addVal O (ev P)` as `P` ranges
over `A.rowLatticeMinors a`. -/
theorem isLeast_length_ker (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' A.rowLatticeMinors a)
      (length O ((A.map ev).ker (O ⧸ Ideal.span {ev a}))) := by
  have h_kill (x : (k → O) ⧸ (A.map ev).rowLattice (ev a)) : ev a • x = 0 := by
    obtain ⟨v, rfl⟩ := mkQ_surjective _ x
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (A.map ev).smul_mem_rowLattice (ev a) v
  rw [length_ker_eq_length_linearMap,
    TauCeti.length_linearMap_quotient_span_singleton_right ha h_kill,
    ← Set.image_image (addVal O) ev, image_rowLatticeMinors]
  exact (A.map ev).isLeast_length_quotient_rowLattice (ev a)

/-- For a square matrix `M` over a discrete valuation ring `O` and any `a : O`, the length of
the kernel of `M` on `(O ⧸ Ideal.span {a}) ^ k` is at most `addVal O M.det`. -/
theorem length_ker_le_addVal_det (M : Matrix k k O) (a : O) :
    length O (M.ker (O ⧸ Ideal.span {a})) ≤ addVal O M.det := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne M.det 0 with hdet | hdet
    · simp [hdet]
    · have hker_bot : M.ker (O ⧸ Ideal.span {(0 : O)}) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        let f := Ideal.Quotient.mk (Ideal.span {(0 : O)})
        have hMu : (M.map f).mulVec u = 0 := by
          ext r
          simpa [Matrix.mulVec, dotProduct, Algebra.smul_def, f] using (Matrix.mem_ker.1 hu) r
        have hdet_u : M.det • u = 0 := by
          have h0 : (M.adjugate.map f).mulVec ((M.map f).mulVec u) = 0 := by rw [hMu, mulVec_zero]
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.adjugate_mul] at h0
          rw [Matrix.map_smul _ _ (fun a ↦ by simp [f, Algebra.smul_def]),
            Matrix.map_one _ (map_zero f) (map_one f), smul_mulVec, one_mulVec] at h0
          exact h0
        ext j
        obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u j)
        have hv0 : f (M.det * v) = 0 := by
          rw [map_mul, hv]
          simpa [f, Algebra.smul_def] using congrFun hdet_u j
        have hmul0 : M.det * v = 0 := by simpa [f] using Ideal.Quotient.eq_zero_iff_mem.1 hv0
        rw [← hv, (mul_eq_zero.1 hmul0).resolve_left hdet, map_zero, Pi.zero_apply]
      rw [hker_bot]
      simp
  · have hdet_mem : M.det ∈ M.rowLatticeMinors a := by
      rw [rowLatticeMinors_eq_range]
      exact ⟨Sum.inl, congrArg Matrix.det (by ext r c; simp)⟩
    have hleast := M.isLeast_length_ker a (RingHom.id O) ha
    have hmap : M.map (RingHom.id O) = M := Matrix.map_id M
    rw [hmap] at hleast
    exact hleast.2 ⟨M.det, hdet_mem, rfl⟩

end DVR

end Matrix

end
