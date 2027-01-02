/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.RingTheory.Pullback.Branch
public import TauCeti.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Base change of an affine pinching algebra

For two augmented algebras `A` and `B` over `R`, their affine pinching algebra is the pullback of
`A → R ← B`. For a commutative semiring extension `R → S`, there is a canonical comparison from
the scalar extension of this pullback to the pullback of the scalar-extended augmentations. When
`S` is a commutative ring, the comparison is an equivalence without a flatness assumption. The
induced ring pushout records the compatibility needed for affine clutching under base change.

Adapted from the GromovWitten contributors' [affine clutching base-change
module](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BaseChange.lean) (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgHom

universe u

noncomputable section

section BaseChangedFiberProduct

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R S] [Algebra R A] [Algebra R B]

/-- The scalar-extended fibre product of two augmented algebras. -/
abbrev baseChangedPullback (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    Subalgebra S ((S ⊗[R] A) × (S ⊗[R] B)) :=
  AlgHom.pullback (εA.sectionBaseChange S) (εB.sectionBaseChange S)

end BaseChangedFiberProduct

section Comparison

variable {R S A B : Type*}
variable [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra R S] [Algebra R A] [Algebra R B]

variable (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "P" => AlgHom.pullback εA εB
local notation "AS" => S ⊗[R] A
local notation "BS" => S ⊗[R] B
local notation "PS" => S ⊗[R] P

private def branchSectionA_s : AS →ₐ[S] PS :=
  Algebra.TensorProduct.lTensor (S := S) S (AlgHom.branchContractionAlgHom εA εB)

private def branchSectionB_s : BS →ₐ[S] PS :=
  Algebra.TensorProduct.lTensor (S := S) S (branchSectionB εA εB)

private theorem branchSectionA_s_fst :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)).comp (branchSectionA_s εA εB) =
      AlgHom.id S AS := by
  unfold branchSectionA_s Algebra.TensorProduct.lTensor
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [AlgHom.pullbackFst_comp_branchContractionAlgHom]
  simp

private theorem branchSectionA_s_snd :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)).comp (branchSectionA_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := B)).comp
        (εA.sectionBaseChange S) := by
  unfold branchSectionA_s Algebra.TensorProduct.lTensor
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [AlgHom.pullbackSnd_comp_branchContractionAlgHom]
  exact Algebra.TensorProduct.lTensor_comp_ofId_comp_sectionBaseChange (S := S) εA

private theorem branchSectionB_s_fst :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)).comp (branchSectionB_s εA εB) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := S) (A := S) (B := A)).comp
        (εB.sectionBaseChange S) := by
  unfold branchSectionB_s Algebra.TensorProduct.lTensor
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [pullbackFst_comp_branchSectionB]
  exact Algebra.TensorProduct.lTensor_comp_ofId_comp_sectionBaseChange (S := S) εB

private theorem branchSectionB_s_snd :
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)).comp (branchSectionB_s εA εB) =
      AlgHom.id S BS := by
  unfold branchSectionB_s Algebra.TensorProduct.lTensor
  rw [← Algebra.TensorProduct.map_id_comp]
  rw [pullbackSnd_comp_branchSectionB]
  simp

private theorem baseChange_condition :
    (εA.sectionBaseChange S).comp
        (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB)) =
      (εB.sectionBaseChange S).comp
        (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB)) := by
  calc
    _ = (εA.comp (εA.pullbackFst εB)).sectionBaseChange S :=
      AlgHom.sectionBaseChange_comp_lTensor εA (εA.pullbackFst εB) S
    _ = (εB.comp (εA.pullbackSnd εB)).sectionBaseChange S :=
      congrArg (fun f => f.sectionBaseChange S) (AlgHom.pullback_comm_sq εA εB)
    _ = _ := (AlgHom.sectionBaseChange_comp_lTensor εB (εA.pullbackSnd εB) S).symm

local notation "P'" => baseChangedPullback (S := S) εA εB

/-- The canonical comparison map from the scalar extension of the pinching algebra. -/
def pullbackBaseChangeComparison : PS →ₐ[S] P' :=
  (εA.sectionBaseChange S).pullbackLift
    (εB.sectionBaseChange S)
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB))
    (Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB))
    (baseChange_condition (S := S) εA εB)

@[simp]
theorem pullbackFst_comp_pullbackBaseChangeComparison :
    ((εA.sectionBaseChange S).pullbackFst
      (εB.sectionBaseChange S)).comp (pullbackBaseChangeComparison (S := S) εA εB) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB) := by
  simp only [pullbackBaseChangeComparison, AlgHom.pullbackFst_comp_pullbackLift]

@[simp]
theorem pullbackSnd_comp_pullbackBaseChangeComparison :
    ((εA.sectionBaseChange S).pullbackSnd
      (εB.sectionBaseChange S)).comp (pullbackBaseChangeComparison (S := S) εA εB) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB) := by
  simp only [pullbackBaseChangeComparison, AlgHom.pullbackSnd_comp_pullbackLift]

/-- The first projection of the comparison is scalar extension of the first projection. -/
@[simp]
theorem pullbackFst_pullbackBaseChangeComparison_apply (z : PS) :
    (εA.sectionBaseChange S).pullbackFst (εB.sectionBaseChange S)
        (pullbackBaseChangeComparison εA εB z) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackFst εB) z :=
  AlgHom.congr_fun (pullbackFst_comp_pullbackBaseChangeComparison (S := S) εA εB) z

/-- The second projection of the comparison is scalar extension of the second projection. -/
@[simp]
theorem pullbackSnd_pullbackBaseChangeComparison_apply (z : PS) :
    (εA.sectionBaseChange S).pullbackSnd (εB.sectionBaseChange S)
        (pullbackBaseChangeComparison εA εB z) =
      Algebra.TensorProduct.lTensor (S := S) S (εA.pullbackSnd εB) z :=
  AlgHom.congr_fun (pullbackSnd_comp_pullbackBaseChangeComparison (S := S) εA εB) z

@[simp]
theorem pullbackBaseChangeComparison_tmul (s : S) (p : P) :
    pullbackBaseChangeComparison (S := S) εA εB (s ⊗ₜ[R] p) =
      ⟨(s ⊗ₜ[R] p.val.1, s ⊗ₜ[R] p.val.2), by
        apply mem_pullback_iff.mpr
        have h := AlgHom.congr_fun (baseChange_condition (S := S) εA εB) (s ⊗ₜ[R] p)
        simpa only [AlgHom.comp_apply, Algebra.TensorProduct.lTensor,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, pullbackFst_apply, pullbackSnd_apply,
          AlgHom.fst_apply, AlgHom.snd_apply] using! h⟩ := by
  apply Subtype.ext
  simp only [pullbackBaseChangeComparison, AlgHom.coe_pullbackLift_apply,
    Algebra.TensorProduct.lTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.pullbackFst_apply,
    AlgHom.pullbackSnd_apply]

theorem pullbackBaseChangeComparison_comp_branchContractionAlgHom :
    (pullbackBaseChangeComparison (S := S) εA εB).comp
        (Algebra.TensorProduct.lTensor (S := S) S (branchContractionAlgHom εA εB)) =
      AlgHom.branchContractionAlgHom (εA.sectionBaseChange S) (εB.sectionBaseChange S) := by
  change (pullbackBaseChangeComparison (S := S) εA εB).comp (branchSectionA_s εA εB) = _
  apply AlgHom.pullback_hom_ext
  · rw [← AlgHom.comp_assoc, pullbackFst_comp_pullbackBaseChangeComparison, branchSectionA_s_fst,
      AlgHom.pullbackFst_comp_branchContractionAlgHom]
  · rw [← AlgHom.comp_assoc, pullbackSnd_comp_pullbackBaseChangeComparison, branchSectionA_s_snd,
      AlgHom.pullbackSnd_comp_branchContractionAlgHom]
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]

theorem pullbackBaseChangeComparison_comp_branchSectionB :
    (pullbackBaseChangeComparison (S := S) εA εB).comp
        (Algebra.TensorProduct.lTensor (S := S) S (branchSectionB εA εB)) =
      branchSectionB (εA.sectionBaseChange S) (εB.sectionBaseChange S) := by
  change (pullbackBaseChangeComparison (S := S) εA εB).comp (branchSectionB_s εA εB) = _
  apply AlgHom.pullback_hom_ext
  · rw [← AlgHom.comp_assoc, pullbackFst_comp_pullbackBaseChangeComparison, branchSectionB_s_fst,
      pullbackFst_comp_branchSectionB]
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]
  · rw [← AlgHom.comp_assoc, pullbackSnd_comp_pullbackBaseChangeComparison, branchSectionB_s_snd,
      pullbackSnd_comp_branchSectionB]

end Comparison

section Equivalence

variable {R S A B : Type*}
variable [CommSemiring R] [CommRing S] [Semiring A] [Semiring B]
variable [Algebra R S] [Algebra R A] [Algebra R B]

variable (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "P" => AlgHom.pullback εA εB
local notation "AS" => S ⊗[R] A
local notation "BS" => S ⊗[R] B
local notation "PS" => S ⊗[R] P
local notation "P'" => baseChangedPullback (S := S) εA εB

private def comparisonInvFun : P' → PS := fun x =>
  branchSectionA_s εA εB x.val.1 + branchSectionB_s εA εB x.val.2 -
    algebraMap S PS (εA.sectionBaseChange S x.val.1)

private theorem comparisonInvFun_add (x y : P') :
    comparisonInvFun (S := S) εA εB (x + y) =
      comparisonInvFun (S := S) εA εB x + comparisonInvFun (S := S) εA εB y := by
  simp only [comparisonInvFun, map_add, Subalgebra.coe_add, Prod.fst_add, Prod.snd_add]
  abel

private theorem comparisonInvFun_tmul (s : S) (p : P) :
    comparisonInvFun (S := S) εA εB
        (pullbackBaseChangeComparison (S := S) εA εB (s ⊗ₜ[R] p)) = s ⊗ₜ[R] p := by
  rw [pullbackBaseChangeComparison_tmul]
  simp only [comparisonInvFun, branchSectionA_s, branchSectionB_s, Algebra.TensorProduct.lTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.sectionBaseChange_tmul,
    ← Algebra.TensorProduct.tmul_algebraMap (C := P)]
  rw [← TensorProduct.tmul_add, branch_decomposition, TensorProduct.tmul_add]
  exact add_sub_cancel_right _ _

private theorem comparisonInvFun_comparison (z : PS) :
    comparisonInvFun (S := S) εA εB (pullbackBaseChangeComparison (S := S) εA εB z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul s p => exact comparisonInvFun_tmul (S := S) εA εB s p
  | add x y hx hy =>
      rw [map_add, comparisonInvFun_add, hx, hy]

private theorem pullbackBaseChangeComparison_comparisonInvFun (x : P') :
    pullbackBaseChangeComparison (S := S) εA εB (comparisonInvFun (S := S) εA εB x) = x := by
  simp only [comparisonInvFun, branchSectionA_s, branchSectionB_s, map_add, map_sub,
    AlgHom.commutes]
  have hA := AlgHom.congr_fun
    (pullbackBaseChangeComparison_comp_branchContractionAlgHom (S := S) εA εB) x.val.1
  have hB := AlgHom.congr_fun
    (pullbackBaseChangeComparison_comp_branchSectionB (S := S) εA εB) x.val.2
  simp only [AlgHom.comp_apply] at hA hB
  rw [hA, hB, branch_decomposition, add_sub_cancel_right]

/-- A commutative ring coefficient extension preserves the affine pinching algebra. -/
def pullbackBaseChangeEquiv : PS ≃ₐ[S] P' :=
  AlgEquiv.ofBijective (pullbackBaseChangeComparison (S := S) εA εB)
    (Function.bijective_iff_has_inverse.mpr
      ⟨comparisonInvFun (S := S) εA εB,
        comparisonInvFun_comparison (S := S) εA εB,
        pullbackBaseChangeComparison_comparisonInvFun (S := S) εA εB⟩)

@[simp]
theorem pullbackBaseChangeEquiv_toAlgHom :
    (pullbackBaseChangeEquiv (S := S) εA εB).toAlgHom =
      pullbackBaseChangeComparison (S := S) εA εB := by
  unfold pullbackBaseChangeEquiv
  exact AlgEquiv.toAlgHom_ofBijective _ _

@[simp]
theorem pullbackBaseChangeEquiv_apply (z : PS) :
    pullbackBaseChangeEquiv (S := S) εA εB z = pullbackBaseChangeComparison (S := S) εA εB z := by
  unfold pullbackBaseChangeEquiv
  exact AlgEquiv.ofBijective_apply _ _ _

/-- The inverse comparison adds the two branch sections and removes the common scalar. -/
theorem pullbackBaseChangeEquiv_symm_apply (x : P') :
    (pullbackBaseChangeEquiv (S := S) εA εB).symm x =
      Algebra.TensorProduct.lTensor (S := S) S (branchContractionAlgHom εA εB) x.val.1 +
      Algebra.TensorProduct.lTensor (S := S) S (branchSectionB εA εB) x.val.2 -
      algebraMap S PS (εA.sectionBaseChange S x.val.1) := by
  apply (pullbackBaseChangeEquiv (S := S) εA εB).injective
  rw [AlgEquiv.apply_symm_apply, pullbackBaseChangeEquiv_apply]
  exact (pullbackBaseChangeComparison_comparisonInvFun (S := S) εA εB x).symm

end Equivalence

section RingPushout

/-- Any algebra equivalence from a scalar extension transports the tensor-product square to a
pushout square of commutative rings. -/
theorem isPushout_baseChangeAlgEquiv {R S A C : Type u} [CommRing R] [CommRing S] [CommRing A]
    [CommRing C] [Algebra R S] [Algebra R A] [Algebra S C]
    (e : S ⊗[R] A ≃ₐ[S] C) :
    IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom e.toAlgHom.baseChangeRingHom)
      (CommRingCat.ofHom (algebraMap S C)) := by
  refine (CommRingCat.isPushout_tensorProduct R S A).flip.of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    simp [AlgHom.baseChangeRingHom_apply]
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    have hs := e.commutes s
    rw [Algebra.TensorProduct.algebraMap_apply] at hs
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      RingEquiv.toCommRingCatIso_hom, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.algebraMap_self, RingHom.id_apply]
      using hs

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B]
  (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

local notation "Q" => AlgHom.pullback εA εB
local notation "Q'" => baseChangedPullback (S := S) εA εB

/-- The affine base-change square is a genuine pushout square of commutative rings. -/
theorem isPushout_pullbackBaseChange :
    IsPushout (CommRingCat.ofHom (algebraMap R Q))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom
        (pullbackBaseChangeComparison (S := S) εA εB).baseChangeRingHom)
      (CommRingCat.ofHom (algebraMap S Q')) := by
  simpa only [pullbackBaseChangeEquiv_toAlgHom] using
    isPushout_baseChangeAlgEquiv (pullbackBaseChangeEquiv (S := S) εA εB)

end RingPushout
end
end AlgHom
