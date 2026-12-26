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
block selected by this symbol; `IsIdempotentElem.associatedGradedCornerEquiv` is the resulting
algebra isomorphism.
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

include he in
/-- The degree-zero symbol of an idempotent in filtration degree zero is idempotent. -/
theorem isIdempotentElem_symbol :
    IsIdempotentElem (symbol F h₁ 0 ⟨e, Fact.out⟩) := by
  have h : e ∈ F 0 := Fact.out
  rw [IsIdempotentElem, ← totalSymbol_of_mem h₁ h, totalSymbol_mul_totalSymbol h₁ h h, he.eq,
    add_zero]

private theorem restrictCorner_associatedGradedCompress_bijective :
    Function.Bijective ((he.isIdempotentElem_symbol F h₁).restrictCorner
      (he.associatedGradedCompress hc F h₁)
      (he.associatedGradedCompress_symbol_self hc F h₁)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [restrictCorner_apply, associatedGradedCompress_eq_zero_iff, mul_corner_val] at hx
    exact Subtype.ext hx
  · obtain ⟨x, rfl⟩ := he.associatedGradedCompress_surjective hc F h₁ y
    refine ⟨(he.isIdempotentElem_symbol F h₁).compress x, ?_⟩
    rw [restrictCorner_apply, val_compress, map_mul, map_mul,
      associatedGradedCompress_symbol_self, one_mul, mul_one]

/-- **The associated graded of a central corner is a corner of the associated graded.** For a
central idempotent `e` in filtration degree zero, compression identifies the corner at the
degree-zero symbol of `e` with the associated graded of the induced filtration on `eBe`. -/
def associatedGradedCornerEquiv :
    (he.isIdempotentElem_symbol F h₁).Corner ≃ₐ[R]
      AssociatedGraded (he.grading F) (he.one_mem_grading_one F h₁) :=
  AlgEquiv.ofBijective _ (he.restrictCorner_associatedGradedCompress_bijective hc F h₁)

/-- The corner isomorphism is compression of the underlying associated graded element. -/
theorem associatedGradedCornerEquiv_apply (x : (he.isIdempotentElem_symbol F h₁).Corner) :
    he.associatedGradedCornerEquiv hc F h₁ x = he.associatedGradedCompress hc F h₁ x.val := by
  rw [associatedGradedCornerEquiv, AlgEquiv.ofBijective_apply, restrictCorner_apply]

/-- The corner isomorphism sends the block component of `x` to the compression of `x`. -/
@[simp]
theorem associatedGradedCornerEquiv_compress (x : AssociatedGraded F h₁) :
    he.associatedGradedCornerEquiv hc F h₁ ((he.isIdempotentElem_symbol F h₁).compress x) =
      he.associatedGradedCompress hc F h₁ x := by
  rw [associatedGradedCornerEquiv_apply, val_compress, map_mul, map_mul,
    associatedGradedCompress_symbol_self, one_mul, mul_one]

/-- The inverse corner isomorphism sends the compression of `x` to the block component of `x`. -/
@[simp]
theorem associatedGradedCornerEquiv_symm_associatedGradedCompress (x : AssociatedGraded F h₁) :
    (he.associatedGradedCornerEquiv hc F h₁).symm (he.associatedGradedCompress hc F h₁ x) =
      (he.isIdempotentElem_symbol F h₁).compress x := by
  rw [AlgEquiv.symm_apply_eq, associatedGradedCornerEquiv_compress]

end IsIdempotentElem
