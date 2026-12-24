/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map
public import TauCeti.RingTheory.Idempotents.Corner.Grading

/-!
# Associated gradeds of central corners

A central idempotent in filtration degree zero induces a projection of associated graded
algebras. Its kernel consists of the elements killed by the degree-zero symbol of that
idempotent. Thus the associated graded of the induced filtration on the corner is precisely the
block selected by this symbol.
-/

public section

noncomputable section

open TauCeti TauCeti.laurentCoeffSubalgebra

namespace IsIdempotentElem

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
  {e : B} (he : IsIdempotentElem e) (hc : IsMulCentral e)
  (F : ℤ → Submodule R B) [SetLike.GradedMonoid F]
  [Fact (e ∈ F 0)] (h₁ : (1 : B) ∈ F 1)

local instance : SetLike.GradedMonoid (he.grading F) := he.gradedMonoid F (Fact.out : e ∈ F 0)

include h₁ in
/-- The corner unit belongs to the first filtration stage. -/
theorem one_mem_grading_one : (1 : he.Corner) ∈ he.grading F 1 := by
  rw [mem_grading_iff, Corner.val_one]
  exact SetLike.GradedMonoid.monotone_of_one_mem_one F h₁ (by omega) (Fact.out : e ∈ F 0)

/-- Compression onto a central corner induces an algebra map on associated gradeds. -/
def associatedGradedCompress :
    AssociatedGraded F h₁ →ₐ[R]
      AssociatedGraded (he.grading F) (he.one_mem_grading_one F h₁) :=
  (he.compressAlgHom R hc).mapAssociatedGraded
    (fun _ _ hx ↦ by
      rw [compressAlgHom_apply]
      exact he.compress_mem_grading F Fact.out hx) h₁ (he.one_mem_grading_one F h₁)

/-- The map on associated gradeds sends a symbol to the symbol of its compression. -/
@[simp]
theorem associatedGradedCompress_symbol (d : ℤ) (b : F d) :
    he.associatedGradedCompress hc F h₁ (symbol F h₁ d b) =
      symbol (he.grading F) (he.one_mem_grading_one F h₁) d
        ⟨he.compress b, he.compress_mem_grading F (Fact.out : e ∈ F 0) b.property⟩ := by
  rw [associatedGradedCompress, AlgHom.mapAssociatedGraded_symbol]
  exact congrArg (symbol _ _ d) (Subtype.ext (he.compressAlgHom_apply R hc b))

/-- The projection to the associated graded of the corner is surjective. -/
theorem associatedGradedCompress_surjective :
    Function.Surjective (he.associatedGradedCompress hc F h₁) := by
  apply AlgHom.mapAssociatedGraded_surjective
  intro d x hx
  apply Submodule.mem_sup_left
  exact Submodule.mem_map.mpr
    ⟨x.val, (he.mem_grading_iff F d x).mp hx, he.compressAlgHom_val R hc x⟩

/-- An associated graded element vanishes after compression exactly when multiplication by
the degree-zero symbol of the central idempotent kills it. -/
theorem associatedGradedCompress_eq_zero_iff (x : AssociatedGraded F h₁) :
    he.associatedGradedCompress hc F h₁ x = 0 ↔
      symbol F h₁ 0 ⟨e, Fact.out⟩ * x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [associatedGradedCompress, AlgHom.mapAssociatedGraded_mk, symbol_apply, ← map_mul]
  rw [mk_eq_zero_iff, mk_eq_zero_iff]
  simp only [AlgHom.coeff_mapRees, mem_grading_iff, val_compressAlgHom,
    Subalgebra.coe_mul, coe_single, AddMonoidAlgebra.coeff_single_zero_mul]

/-- Compression preserves the degree of symbols. -/
theorem associatedGradedCompress_mem_gradedPiece {d : ℤ} {x : AssociatedGraded F h₁}
    (hx : x ∈ gradedPiece F h₁ d) :
    he.associatedGradedCompress hc F h₁ x ∈
      gradedPiece (he.grading F) (he.one_mem_grading_one F h₁) d :=
  AlgHom.mapAssociatedGraded_mem_gradedPiece _ _ _ _ hx

/-- The corner idempotent has symbol equal to the corner unit after compression. -/
theorem associatedGradedCompress_symbol_self :
    he.associatedGradedCompress hc F h₁ (symbol F h₁ 0 ⟨e, Fact.out⟩) = 1 := by
  rw [associatedGradedCompress_symbol, ← symbol_zero_one (he.one_mem_grading_one F h₁)]
  congr 1
  exact Subtype.ext (by simpa only [compressAlgHom_apply] using he.compressAlgHom_self R hc)

end IsIdempotentElem
