/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Grading
import TauCeti.RepresentationTheory.KLR.Content.Grading

/-!
# Grading of fixed-content cyclotomic presentations

Content projectors preserve degree on partial cyclotomic modules. The projection onto a
fixed-content cyclotomic induction module admits homogeneous lifts of the same degree.
These results supply the graded content summands in cyclotomic induction presentations.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11)–(4.15).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) [Fact P.IsHomogeneous]

/-- The content projector preserves homogeneous degree on any partial cyclotomic module. -/
theorem blockContentProjection_mem_grading_piece (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (ν : I →₀ ℕ) {d : ℤ} {x : BlockCyclotomicModule P Λ a n m h}
    (hx : x ∈ (grading P Λ a n m h).piece d) :
    blockContentProjection P Λ a n m h β h' hab ν x ∈
      (grading P Λ a n m h).piece d := by
  simpa only [blockContentProjection_def, mul_apply_eq_comp, rightAction_apply, add_zero] using
    op_smul_mem_grading_piece P Λ a n m h
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom_mem_gradedPiece
        (contentIdempotent_mem_gradedPiece P β))
      (disjointBlockRight_mem_grading_piece P Λ a n m h h' hab
        (contentIdempotent_mem_gradedPiece P ν) hx)

/-- Every homogeneous element of the cyclotomic induction module `R^Λ e(β,ν)` has a
homogeneous lift of the same degree in the selected partial cyclotomic module. -/
theorem exists_homogeneous_toCyclotomic_eq_iff (n l : ℕ) (β ν : I →₀ ℕ) {d : ℤ}
    (z : CyclotomicQuiverHeckeAlgebra P (n + l) Λ)
    (hz : z ∈ CyclotomicQuiverHeckeAlgebra.gradedPiece P (n + l) Λ d) :
    (∃ x : BlockCyclotomicModule P Λ 0 n (n + l) (by omega),
      x ∈ (grading P Λ 0 n (n + l) (by omega)).piece d ∧
      blockContentProjection P Λ 0 n (n + l) (by omega) β
        (b := n) (l := l) (by omega) (.inl (by omega)) ν x = x ∧
      toCyclotomic P Λ (by omega) x = z) ↔
      z * CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n l β ν = z := by
  constructor
  · rintro ⟨x, -, hx, rfl⟩
    rw [← toCyclotomic_blockContentProjection, hx]
  · intro hproj
    obtain ⟨x, hx, rfl⟩ :=
      exists_homogeneous_toCyclotomic_eq P Λ (n := n) (m := n + l) (by omega) hz
    refine ⟨blockContentProjection P Λ 0 n (n + l) (by omega) β
      (b := n) (l := l) (by omega) (.inl (by omega)) ν x,
      blockContentProjection_mem_grading_piece P Λ _ _ _ _ _ _ _ _ hx,
      blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _, ?_⟩
    rw [toCyclotomic_blockContentProjection, hproj]

end TauCeti.KLR.BlockCyclotomicModule
