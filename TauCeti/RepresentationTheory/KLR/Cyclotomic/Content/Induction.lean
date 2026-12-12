/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# Cyclotomic induction and Frobenius reciprocity

Cyclotomic induction from content `β` to content `β + ν` is tensoring with
`R^Λ(β + ν)e(β,ν)` over `R^Λ(β)`. The final block has prescribed content `ν`, but its
algebra does not act on the input. In particular, taking `ν` to be a simple root gives
the unshifted functor `Fᵢ`.

The initial-block scalar map takes values in the corner at `e(β,ν)` inside the
fixed-content algebra. Induction along this map is left adjoint to the existing
cyclotomic restriction functor. Frobenius reciprocity sends a map `f` out of an
induced module to `m ↦ f(e(β,ν) ⊗ m)`.

These constructions require neither a field nor projectivity of the induction bimodule.
They hold for all parameters. Exactness of induction and its graded refinement are
separate results.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)

/-- Cyclotomic induction `R^Λ(β + ν)e(β,ν) ⊗_{R^Λ(β)} -`.
For `ν = Finsupp.single i 1`, this is the unshifted cyclotomic functor `Fᵢ`. -/
abbrev induction :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)

/-- The tensor `b e(β,ν) ⊗ m` in cyclotomic induction. -/
def inductionTmul
    (M : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    (induction P Λ β ν).obj M :=
  IsIdempotentElem.Induction.tmul
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν) b m

/-- The cyclotomic tensor is the pure tensor of induction along the nested corner map. -/
theorem inductionTmul_def
    (M : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    inductionTmul P Λ β ν M b m = IsIdempotentElem.Induction.tmul
      (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
      (contentInductionMap P Λ β.degree ν.degree β ν) b m := (rfl)

section Tensors

variable {P Λ β ν}
  {M N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree) (Λ := Λ) β).Corner}

/-- Induction sends module homomorphisms to the identity on the bimodule factor tensored
with that homomorphism. This is not a simp lemma: the generic functor map rule first
rewrites its left-hand side to `IsIdempotentElem.Induction.map`. -/
theorem induction_map_tmul (f : M ⟶ N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    (induction P Λ β ν).map f (inductionTmul P Λ β ν M b m) =
      inductionTmul P Λ β ν N b (f m) :=
  IsIdempotentElem.Induction.map_tmul f.hom b m

end Tensors

/-- The two realizations of the block piece have identical underlying vectors. -/
private def restrictionIsoApp
    (M : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) :
    ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor ⋙
      ModuleCat.restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)).obj M ≅
        (restriction P Λ β ν).obj M := by
  let S := ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor ⋙
    ModuleCat.restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)).obj M
  let T := (restriction P Λ β ν).obj M
  exact
  { hom := ModuleCat.ofHom (X := S) (Y := T)
      { toFun := fun x => restrictionMk P Λ β ν M x.val
          (by
            simpa only [← contentConcatIdempotent_def] using
              (IsIdempotentElem.mem_smul_top_iff_smul_eq_self
                (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)).mp
                  x.property)
        map_add' := fun _ _ => by
          apply restriction_ext P Λ β ν M
          simp
          -- The source's addition is the addition of the underlying idempotent image.
          rfl
        map_smul' := fun a x => by
          apply restriction_ext P Λ β ν M
          rw [restrictionInclusion_smul, restrictionInclusion_restrictionMk,
            restrictionInclusion_restrictionMk]
          -- Both scalar restrictions act through total-content compression.
          exact congrArg (fun c => c • x.val)
            (val_contentInductionMap_apply P Λ β.degree ν.degree β ν a) }
    inv := ModuleCat.ofHom (X := T) (Y := S)
      { toFun := fun x => ⟨restrictionInclusion P Λ β ν M x,
          (IsIdempotentElem.mem_smul_top_iff_smul_eq_self
            (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)).mpr
              (by
                simpa only [contentConcatIdempotent_def] using
                  concatIdempotent_smul_restrictionInclusion P Λ β ν M x)⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun a x => by
          apply Subtype.ext
          -- The nested corner action is the compressed ambient corner action.
          exact (restrictionInclusion_smul P Λ β ν M a x).trans
            (congrArg (fun c => c • restrictionInclusion P Λ β ν M x)
              (val_contentInductionMap_apply P Λ β.degree ν.degree β ν a).symm) }
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (restrictionInclusion_restrictionMk P Λ β ν M x.val _))
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
      restriction_ext P Λ β ν M (restrictionInclusion_restrictionMk P Λ β ν M _ _)) }

/-- The comparison with the ambient-inflation definition of restriction is natural. -/
private def restrictionIso :
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor.{v} ⋙
      ModuleCat.restrictScalars
        (contentInductionMap P Λ β.degree ν.degree β ν) ≅ restriction P Λ β ν :=
  NatIso.ofComponents (restrictionIsoApp P Λ β ν)
    (by
      intro M N f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply restriction_ext P Λ β ν N
      exact (restrictionInclusion_restrictionMk P Λ β ν N _ _).trans
        ((IsIdempotentElem.coe_cornerFunctor_map_hom_apply
          (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν) f x).trans
            ((congrArg f.hom (restrictionInclusion_restrictionMk P Λ β ν M _ _)).symm.trans
              (restrictionInclusion_map P Λ β ν M f _).symm)))

/-- Frobenius reciprocity for cyclotomic induction and unshifted restriction. -/
def inductionAdjunction : induction.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⊣ restriction P Λ β ν :=
  (IsIdempotentElem.Induction.adjunction
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)).ofNatIsoRight
      (restrictionIso P Λ β ν)

section Reciprocity

variable {P Λ β ν}
  {M : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree) (Λ := Λ) β).Corner}
  {N : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner}

/-- Frobenius reciprocity evaluates a map on the tensors `e(β,ν) ⊗ m`, read in the
original module by the restriction inclusion. This is not a simp lemma: simplification
unfolds the composite restriction functor in its left-hand side. -/
theorem restrictionInclusion_inductionAdjunction_homEquiv_apply
    (f : (induction P Λ β ν).obj M ⟶ N) (m : M) :
    restrictionInclusion P Λ β ν N ((inductionAdjunction P Λ β ν).homEquiv M N f m) =
      f (inductionTmul P Λ β ν M 1 m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply]
  exact (restrictionInclusion_restrictionMk P Λ β ν N _ _).trans
    (IsIdempotentElem.Induction.coe_adjunction_homEquiv_apply _ _ f m)

/-- The inverse of Frobenius reciprocity extends `g : M → e(β,ν)N` by left multiplication
on the tensor factor. This is not a simp lemma, for the same reason as the forward formula. -/
theorem inductionAdjunction_homEquiv_symm_apply_tmul
    (g : M ⟶ (restriction P Λ β ν).obj N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    ((inductionAdjunction P Λ β ν).homEquiv M N).symm g
        (inductionTmul P Λ β ν M b m) = b • restrictionInclusion P Λ β ν N (g m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply]
  exact IsIdempotentElem.Induction.adjunction_homEquiv_symm_apply_tmul _ _ _ b m

end Reciprocity

/-- Cyclotomic induction is right exact, without a projectivity assumption. -/
instance : Limits.PreservesFiniteColimits (induction.{u₁, u₂, max u₁ u₂ v} P Λ β ν) := by
  let : Limits.PreservesColimitsOfSize.{0, 0}
      (induction.{u₁, u₂, max u₁ u₂ v} P Λ β ν) :=
    (inductionAdjunction P Λ β ν).leftAdjoint_preservesColimits
  infer_instance

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
