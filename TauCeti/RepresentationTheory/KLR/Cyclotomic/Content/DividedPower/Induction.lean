/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction

/-!
# Cyclotomic divided-power induction

The functor `Fᵢ^(m)` tensors with `R^Λ(β + mαᵢ)e(β,i^(m))`, then raises degrees by
`dᵢ choose(m,2)`. Its tensors therefore have degree `|b| + |x| + dᵢ choose(m,2)`.
The scalar map lands in the divided-power corner inside the fixed-content algebra,
so the output has precisely content `β + mαᵢ`.

Frobenius reciprocity relates this functor to the normalized divided-power restriction
`Eᵢ^(m)`. The right adjoint is `Eᵢ^(m)` followed by the shift
`-dᵢ (m (1 - ⟨hᵢ,Λ - β⟩) + 2 choose(m,2))`. In particular the two normalized functors
are not asserted to be adjoint without this correction.

The construction uses `IsIdempotentElem.gradedInductionFunctor` and its adjunction
`IsIdempotentElem.gradedInductionAdjunction` for the degree-zero divided-power corner.

These constructions work over any commutative ring, for homogeneous parameters.
They do not require projectivity of the cyclotomic induction bimodule.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the divided-power functors and their normalization.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open GradedModuleCat

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- The divided-power projection inside the fixed-content cyclotomic algebra. -/
def contentDividedPowerConcatIdempotent :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
    (dividedPowerConcatIdempotent P Λ β i m)

/-- The projection in the content corner has the original divided-power projection as its
ambient value: compression does not discard any part of it. -/
@[simp]
theorem val_contentDividedPowerConcatIdempotent :
    (contentDividedPowerConcatIdempotent P Λ β i m).val =
      dividedPowerConcatIdempotent P Λ β i m := by
  have hblock : concatIdempotent P Λ β.degree (Finsupp.single i m).degree β
      (Finsupp.single i m) * dividedPowerConcatIdempotent P Λ β i m =
        dividedPowerConcatIdempotent P Λ β i m := by
    rw [concatIdempotent_eq_concat, dividedPowerConcatIdempotent_eq_concat,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      (isIdempotentElem_mkAlgHom_contentIdempotent β).eq,
      QuiverHeckeAlgebra.contentIdempotent_single_of_eq i (Finsupp.degree_single i m).symm,
      QuiverHeckeAlgebra.e_mul_dividedPowerIdempotent]
  rw [contentDividedPowerConcatIdempotent, IsIdempotentElem.val_compressAlgHom]
  calc
    _ = mkAlgHom (QuiverHeckeAlgebra.contentIdempotent (β + Finsupp.single i m)) *
        (concatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) *
          dividedPowerConcatIdempotent P Λ β i m) := by rw [hblock]
    _ = dividedPowerConcatIdempotent P Λ β i m := by
      rw [← mul_assoc, mkAlgHom_contentIdempotent_mul_concatIdempotent, hblock]

/-- Central compression preserves idempotency of the divided-power projection. -/
theorem isIdempotentElem_contentDividedPowerConcatIdempotent :
    IsIdempotentElem (contentDividedPowerConcatIdempotent P Λ β i m) :=
  (isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).map
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))

/-- The divided-power projection has degree zero inside its content block. -/
theorem contentDividedPowerConcatIdempotent_mem_contentGradedPiece :
    contentDividedPowerConcatIdempotent P Λ β i m ∈
      contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
        (β + Finsupp.single i m) 0 :=
  compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _
    (dividedPowerConcatIdempotent_mem_gradedPiece P Λ β i m)

/-- The initial-block action with target the divided-power corner of `R^Λ(β + mαᵢ)`. -/
def contentDividedPowerInductionMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).Corner :=
  ((isIdempotentElem_dividedPowerConcatIdempotent P Λ β i m).cornerAlgHom
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m)))
    rfl).comp (dividedPowerInitialBlockMap P Λ β i m)

/-- Initial-block scalars in the nested corner are their central compressions. -/
@[simp]
theorem val_contentDividedPowerInductionMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (contentDividedPowerInductionMap P Λ β i m x).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + Finsupp.single i m)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
        (dividedPowerInitialBlockMap P Λ β i m x).val :=
  IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ _

/-- The scalar map for divided-power induction preserves degrees. -/
theorem contentDividedPowerInductionMap_mem_grading {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (hx : x ∈ contentGradedPiece P Λ β d) :
    contentDividedPowerInductionMap P Λ β i m x ∈
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).grading
        (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
          (β + Finsupp.single i m)) d := by
  rw [IsIdempotentElem.mem_grading_iff, val_contentDividedPowerInductionMap_apply]
  exact compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _
    ((IsIdempotentElem.mem_grading_iff _ _ _ _).1
      (dividedPowerInitialBlockMap_mem_grading P Λ β i m hx))

/-- Ungraded cyclotomic divided-power induction, tensoring with the divided-power block ideal. -/
abbrev dividedPowerInductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner :=
  IsIdempotentElem.Induction.functor
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m))

variable [Fact P.IsHomogeneous]

/-- **Cyclotomic divided-power induction `Fᵢ^(m)`**: tensor with
`R^Λ(β + mαᵢ)e(β,i^(m))` and shift by `dᵢ choose(m,2)`. -/
abbrev gradedDividedPowerInductionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ
        (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)) :=
  (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedInductionFunctor
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) ⋙
    shiftFunctor ((A.symmetrizer i : ℤ) * m.choose 2)

/-- A homogeneous tensor in `Fᵢ^(m)M` has its total degree raised by `dᵢ choose(m,2)`. -/
theorem tmul_mem_gradedDividedPowerInductionFunctor_obj_piece
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β))
    {p q : ℤ}
    {b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner}
    {x : M} (hb : b ∈ contentGradedPiece P Λ (β + Finsupp.single i m) p)
    (hx : x ∈ M.grading.piece q) :
    (IsIdempotentElem.Induction.tmul
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m)) b x :
        (gradedDividedPowerInductionFunctor P Λ β i m).obj M) ∈
      ((gradedDividedPowerInductionFunctor P Λ β i m).obj M).grading.piece
        (p + q + (A.symmetrizer i : ℤ) * m.choose 2) := by
  have ht := IsIdempotentElem.tmul_mem_gradedInductionObj_piece
    (𝒜 := contentGradedPiece P Λ (n := β.degree) β)
    (ℬ := contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
      (β + Finsupp.single i m))
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) M hb hx
  -- Rewrite the functor's object before inspecting the shifted grading.
  dsimp only [gradedDividedPowerInductionFunctor, Functor.comp_obj,
    IsIdempotentElem.gradedInductionFunctor]
  exact (mem_shiftObj_piece_iff _ _ _ _).2 (by
    simpa only [add_sub_cancel_right] using ht)

/-- Forgetting degrees, normalized divided-power induction is ungraded divided-power induction.
The normalization changes only the grading. -/
def gradedDividedPowerInductionFunctorCompToModuleCatIso :
    gradedDividedPowerInductionFunctor P Λ β i m ⋙ toModuleCat.{max u₁ u₂ v} ≅
      toModuleCat.{v} ⋙ dividedPowerInductionFunctor P Λ β i m :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorCompToModuleCatIso _) ≪≫
      IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso _ _ _ _

instance : (gradedDividedPowerInductionFunctor.{u₁, u₂, v} P Λ β i m).Additive := by
  unfold gradedDividedPowerInductionFunctor
  infer_instance

/-! ### Frobenius reciprocity with normalized restriction -/

/-- The right adjoint of shifted corner induction, as normalized divided-power restriction
with the compensating shift. The underlying vectors are unchanged. -/
private def dividedPowerRightAdjointObjLinearEquiv
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    (restrictScalars (𝒜 := contentGradedPiece P Λ (n := β.degree) β)
      (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).obj
      ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerObj
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
        (M.shiftObj (-((A.symmetrizer i : ℤ) * m.choose 2)))) ≃ₗ[
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
        (-((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) where
  toFun x := gradedDividedPowerRestrictionMk P Λ β i m M x.val
    ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      |>.smul_eq_self_of_mem_smul_top x.property)
  invFun y := ⟨gradedDividedPowerRestrictionInclusion P Λ β i m M y,
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).mem_smul_top_iff_smul_eq_self.2
        (dividedPowerConcatIdempotent_smul_gradedDividedPowerRestrictionInclusion P Λ β i m M y)⟩
  -- Both scalar restrictions act through the same compressed initial-block map;
  -- shifting changes the grading only, and the equivalence keeps subtype values.
  map_add' x y := gradedDividedPowerRestriction_ext P Λ β i m M (by
    calc
      _ = (x + y).val := gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk
        P Λ β i m M _ _
      _ = x.val + y.val := rfl
      _ = _ := (map_add (gradedDividedPowerRestrictionInclusion P Λ β i m M) _ _).trans
        (congrArg₂ (· + ·)
          (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _)
          (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _))
          |>.symm)
  map_smul' a x := gradedDividedPowerRestriction_ext P Λ β i m M (by
    calc
      _ = (a • x).val := gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk
        P Λ β i m M _ _
      _ = (contentDividedPowerInductionMap P Λ β i m a).val • x.val := rfl
      _ = _ := congrArg (· • x.val) (val_contentDividedPowerInductionMap_apply P Λ β i m a)
      _ = _ := ((gradedDividedPowerRestrictionInclusion_smul P Λ β i m M a _).trans
        (congrArg (_ • ·)
          (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _)))
          |>.symm)
  left_inv x := Subtype.ext
    (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _)
  right_inv y := gradedDividedPowerRestriction_ext P Λ β i m M
    (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _)

omit [Fact P.IsHomogeneous] in
private theorem dividedPowerRightAdjointObjLinearEquiv_coe
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) (x) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M
      (dividedPowerRightAdjointObjLinearEquiv P Λ β i m M x) = x.val := by
  dsimp only [dividedPowerRightAdjointObjLinearEquiv, LinearEquiv.coe_mk]
  exact gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionMk P Λ β i m M _ _

private def dividedPowerRightAdjointIso :
    (shiftFunctor (-((A.symmetrizer i : ℤ) * m.choose 2)) ⋙
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerFunctor
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)) ⋙
      restrictScalars (contentDividedPowerInductionMap P Λ β i m)
        (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) ≅
    gradedDividedPowerRestriction.{v} P Λ β i m ⋙
      shiftFunctor (-((A.symmetrizer i : ℤ) *
        (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) :=
  NatIso.ofComponents (fun M ↦ isoMk (dividedPowerRightAdjointObjLinearEquiv P Λ β i m M)
    fun p x ↦ by
      have hsource := (IsIdempotentElem.mem_gradedCornerObj_piece_iff
        (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
        (M.shiftObj (-((A.symmetrizer i : ℤ) * m.choose 2))) (p := p) (x := x)).trans
          (mem_shiftObj_piece_iff M _ p _)
      have htarget := (mem_shiftObj_piece_iff
        ((gradedDividedPowerRestriction P Λ β i m).obj M)
        (-((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) p
        (dividedPowerRightAdjointObjLinearEquiv P Λ β i m M x)).trans
          (mem_gradedDividedPowerRestriction_obj_piece_iff P Λ β i m M _)
      -- The comparison keeps vectors, and the two normalizations cancel in the degree.
      have heq (d : ℤ) := congrArg (fun y : M ↦ y ∈ M.grading.piece d)
        (dividedPowerRightAdjointObjLinearEquiv_coe P Λ β i m M x)
      refine hsource.trans ((htarget.trans (Iff.of_eq (heq _))).trans ?_).symm
      convert Iff.rfl using 3
      ring) fun {X Y} f ↦ by
        ext x
        apply gradedDividedPowerRestriction_ext P Λ β i m Y
        simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, Functor.comp_map,
          hom_shiftFunctor_map, isoMk]
        calc
          _ = _ := dividedPowerRightAdjointObjLinearEquiv_coe P Λ β i m Y _
          _ = f.hom x.val := IsIdempotentElem.coe_gradedCornerFunctor_map_hom_apply
            (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
            (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
            ((shiftFunctor (-((A.symmetrizer i : ℤ) * m.choose 2))).map f) x
          _ = _ := congrArg f.hom
            (dividedPowerRightAdjointObjLinearEquiv_coe P Λ β i m X x).symm
          _ = _ := (gradedDividedPowerRestrictionInclusion_map P Λ β i m X f _).symm

/-- **Normalized divided-power Frobenius reciprocity.** The right adjoint of `Fᵢ^(m)` is
`Eᵢ^(m)` shifted by `-dᵢ (m (1 - ⟨hᵢ,Λ - β⟩) + m(m-1))`. -/
def gradedDividedPowerInductionAdjunction :
    gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β i m ⊣
      gradedDividedPowerRestriction P Λ β i m ⋙
        shiftFunctor (-((A.symmetrizer i : ℤ) *
          (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) :=
  ((IsIdempotentElem.gradedInductionAdjunction
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).comp
      (shiftFunctorAdjunction _ ((A.symmetrizer i : ℤ) * m.choose 2))).ofNatIsoRight
        ((Functor.associator _ _ _).symm ≪≫ dividedPowerRightAdjointIso P Λ β i m)

/-- Divided-power induction is a left adjoint, hence is right exact. -/
instance : (gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β i m).IsLeftAdjoint :=
  ⟨_, ⟨gradedDividedPowerInductionAdjunction P Λ β i m⟩⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
