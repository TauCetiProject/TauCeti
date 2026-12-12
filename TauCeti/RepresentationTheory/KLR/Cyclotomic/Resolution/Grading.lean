/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Modules
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Graded partial cyclotomic quotients

For homogeneous parameters, imposing the cyclotomic relations on a consecutive block gives
a graded left module over the full quiver Hecke algebra. Its grading is the image of the
coloured-word grading. Right multiplication by the block's cyclotomic algebra and by disjoint
blocks adds degrees. The projection from the initial-block quotient to the full cyclotomic
quotient preserves degrees and is surjective in each degree.

These are the graded presenting modules for the cyclotomic induction resolution. They are
modules rather than quotient algebras: the partial relations form only a left ideal.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, especially (4.11).
-/

public section

noncomputable section

open DirectSum

namespace TauCeti.KLR

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (a n m : ℕ) (h : a + n ≤ m) [Fact P.IsHomogeneous]

namespace QuiverHeckeAlgebra

/-- Relations imposed on a consecutive block form a homogeneous left ideal. -/
theorem isHomogeneous_blockCyclotomicRelations :
    SetLike.IsHomogeneous (gradedPiece P m) (blockCyclotomicRelations P Λ a n m h) := by
  let J : Ideal (QuiverHeckeAlgebra P m) := blockCyclotomicRelations P Λ a n m h
  have hc : ∀ x ∈ J, ∀ d,
      (DirectSum.decompose (gradedPiece P m) x d : QuiverHeckeAlgebra P m) ∈ J := by
    intro x hx
    simp only [J, blockCyclotomicRelations_def] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      intro d
      have hd := DirectSum.map_decompose_shift (gradedPiece P n) (gradedPiece P m)
        (blockMap P a n m h : _ →+ _) id Function.injective_id
        (fun _ _ hx => blockMap_mem_gradedPiece h hx) d z
      simp only [AlgHom.coe_toAddMonoidHom, id_eq] at hd
      rw [← hd]
      exact blockMap_mem_blockCyclotomicRelations P Λ a n m h
        (isHomogeneous_cyclotomicIdeal (P := P) (Λ := Λ) d hz)
    | zero => simp [J]
    | add x y _ _ hx hy =>
      intro d
      simpa using J.add_mem (hx d) (hy d)
    | smul r x _ hx =>
      intro d
      exact Ideal.proj_mul_mem_left (gradedPiece P m) hx r d
  exact fun d _ hx => hc _ hx d

end QuiverHeckeAlgebra

namespace BlockCyclotomicModule

open QuiverHeckeAlgebra

/-- The image grading on the partial cyclotomic quotient. -/
def grading : InternalGrading k (BlockCyclotomicModule P Λ a n m h) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece P m)).quotient
    (blockCyclotomicRelations P Λ a n m h)
    (by
      intro d x hx
      simpa only [Submodule.restrictScalars_mem] using
        ((InternalGrading.isHomogeneous_ofDecomposition_piece_iff (gradedPiece P m)
        ((blockCyclotomicRelations P Λ a n m h).restrictScalars k)).2
        (isHomogeneous_blockCyclotomicRelations P Λ a n m h)) d hx)

/-- The partial degree piece is the image of the ambient degree piece. -/
theorem grading_piece (d : ℤ) :
    (grading P Λ a n m h).piece d =
      (gradedPiece P m d).map ((mk P Λ a n m h).restrictScalars k) := by
  simpa only [grading, mk_def, InternalGrading.ofDecomposition_piece] using
    (InternalGrading.ofDecomposition (gradedPiece P m)).quotient_piece
    (blockCyclotomicRelations P Λ a n m h) _ d

/-- A homogeneous partial class has a representative of the same degree. -/
@[simp]
theorem mem_grading_piece_iff {d : ℤ} {x : BlockCyclotomicModule P Λ a n m h} :
    x ∈ (grading P Λ a n m h).piece d ↔
      ∃ z ∈ gradedPiece P m d, mk P Λ a n m h z = x := by
  rw [grading, mk_def]
  refine (InternalGrading.mem_quotient_piece_iff (InternalGrading.ofDecomposition (gradedPiece P m))
    (blockCyclotomicRelations P Λ a n m h) _).trans ?_
  simp only [InternalGrading.ofDecomposition_piece, Submodule.mkQ_apply]

/-- Passing to a partial class preserves degree. -/
theorem mk_mem_grading_piece {d : ℤ} {z : QuiverHeckeAlgebra P m}
    (hz : z ∈ gradedPiece P m d) :
    mk P Λ a n m h z ∈ (grading P Λ a n m h).piece d := by
  rw [grading, mk_def]
  exact InternalGrading.mk_mem_quotient_piece (InternalGrading.ofDecomposition (gradedPiece P m))
    (blockCyclotomicRelations P Λ a n m h) _ (by rwa [InternalGrading.ofDecomposition_piece])

/-- The full algebra acts on partial classes by adding degrees. -/
instance : SetLike.GradedSMul (gradedPiece P m) (grading P Λ a n m h).piece where
  smul_mem {p q} r x hr hx := by
    obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ a n m h).mp hx
    simpa only [← map_smul, smul_eq_mul, vadd_eq_add] using
      mk_mem_grading_piece P Λ a n m h (SetLike.mul_mem_graded hr hz)

/-- The partial cyclotomic quotient as a graded module over the full algebra. -/
abbrev gradedModule : GradedModuleCat (gradedPiece P m) where
  carrier := BlockCyclotomicModule P Λ a n m h
  grading := grading P Λ a n m h

/-- The projection to the partial quotient is a morphism of graded modules. -/
def mkGraded : GradedModuleCat.regular (𝒜 := gradedPiece P m) ⟶
    gradedModule P Λ a n m h :=
  GradedModuleCat.ofHom (mk P Λ a n m h) <| by
    rw [mk_def]
    exact InternalGrading.isHomogeneous_mkQ (InternalGrading.ofDecomposition (gradedPiece P m))
      (blockCyclotomicRelations P Λ a n m h) _

/-- The graded quotient projection agrees with the underlying quotient projection. -/
@[simp]
theorem mkGraded_hom : (mkGraded P Λ a n m h).hom = mk P Λ a n m h := (rfl)

/-- Homogeneous projection of a partial class is the class of the homogeneous projection. -/
@[simp]
theorem decompose_mk (d : ℤ) (z : QuiverHeckeAlgebra P m) :
    (DirectSum.decompose (grading P Λ a n m h).piece (mk P Λ a n m h z) d :
      BlockCyclotomicModule P Λ a n m h) =
        mk P Λ a n m h (DirectSum.decompose (gradedPiece P m) z d) := by
  rw [grading, mk_def]
  refine (InternalGrading.decompose_quotient_mk (InternalGrading.ofDecomposition (gradedPiece P m))
    (blockCyclotomicRelations P Λ a n m h) _ d z).trans ?_
  rw [InternalGrading.coe_decompose_ofDecomposition_piece_apply, Submodule.mkQ_apply]

/-- Right action by a homogeneous cyclotomic block element adds its degree. -/
theorem op_smul_mem_grading_piece {p q : ℤ}
    {z : CyclotomicQuiverHeckeAlgebra P n Λ} {x : BlockCyclotomicModule P Λ a n m h}
    (hz : z ∈ CyclotomicQuiverHeckeAlgebra.gradedPiece P n Λ p)
    (hx : x ∈ (grading P Λ a n m h).piece q) :
    MulOpposite.op z • x ∈ (grading P Λ a n m h).piece (q + p) := by
  obtain ⟨w, hw, rfl⟩ := CyclotomicQuiverHeckeAlgebra.mem_gradedPiece_iff.mp hz
  obtain ⟨v, hv, rfl⟩ := (mem_grading_piece_iff P Λ a n m h).mp hx
  rw [op_mkAlgHom_smul_mk]
  exact mk_mem_grading_piece P Λ a n m h
    (SetLike.mul_mem_graded hv (blockMap_mem_gradedPiece h hw))

/-- A homogeneous disjoint-block operator adds its degree on partial classes. -/
theorem disjointBlockRight_mem_grading_piece {b l : ℕ} (h' : b + l ≤ m)
    (hab : a + n ≤ b ∨ b + l ≤ a) {p q : ℤ} {z : QuiverHeckeAlgebra P l}
    {x : BlockCyclotomicModule P Λ a n m h} (hz : z ∈ gradedPiece P l p)
    (hx : x ∈ (grading P Λ a n m h).piece q) :
    disjointBlockRight P Λ a n m h h' hab z x ∈ (grading P Λ a n m h).piece (q + p) := by
  obtain ⟨v, hv, rfl⟩ := (mem_grading_piece_iff P Λ a n m h).mp hx
  rw [disjointBlockRight_mk]
  exact mk_mem_grading_piece P Λ a n m h
    (SetLike.mul_mem_graded hv (blockMap_mem_gradedPiece h' hz))

section Projection

variable {n m : ℕ} (h : 0 + n ≤ m)

/-- The projection to the full cyclotomic quotient preserves degrees. -/
theorem toCyclotomic_mem_gradedPiece {d : ℤ}
    {x : BlockCyclotomicModule P Λ 0 n m h}
    (hx : x ∈ (grading P Λ 0 n m h).piece d) :
    toCyclotomic P Λ h x ∈ CyclotomicQuiverHeckeAlgebra.gradedPiece P m Λ d := by
  obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ 0 n m h).mp hx
  rw [toCyclotomic_mk]
  exact CyclotomicQuiverHeckeAlgebra.mkAlgHom_mem_gradedPiece hz

/-- Every homogeneous full cyclotomic class lifts to a partial class of the same degree. -/
theorem exists_homogeneous_toCyclotomic_eq {d : ℤ}
    {y : CyclotomicQuiverHeckeAlgebra P m Λ}
    (hy : y ∈ CyclotomicQuiverHeckeAlgebra.gradedPiece P m Λ d) :
    ∃ x ∈ (grading P Λ 0 n m h).piece d, toCyclotomic P Λ h x = y := by
  obtain ⟨z, hz, rfl⟩ := CyclotomicQuiverHeckeAlgebra.mem_gradedPiece_iff.mp hy
  exact ⟨mk P Λ 0 n m h z, mk_mem_grading_piece P Λ 0 n m h hz, toCyclotomic_mk P Λ h z⟩

end Projection

end BlockCyclotomicModule
end TauCeti.KLR
