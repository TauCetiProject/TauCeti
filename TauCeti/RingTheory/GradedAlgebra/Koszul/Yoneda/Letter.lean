/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Strand

/-!
# Dual letters in the right Koszul tower

The initial coefficient of a tensor word is the regular right module over the degree-zero
ring. Absorbing it into the first letter identifies the generators of the first syzygy
with the degree-one piece. The induced presentation and the regular augmentation
sequence give the same degree-one Yoneda class for each dual letter.

Adapted from the unpublished KoszulInducedUnits and KoszulReverseWordYoneda by
The Tau Ceti contributors. For the Yoneda convention see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1. We use right modules.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory CategoryTheory.Abelian GradedModuleCat BalancedTensorProduct MulOpposite
open scoped DegreeZeroRight BimoduleRightDual

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "H" => G.rightAugmentationModule
local notation "R" => G.rightHeadSequence
local notation "U" => presentation G H 0

private theorem comparison_unit (hn : ∀ i < 0, G.piece i = ⊥)
    (l : R ⟶ U) (hl : l.τ₃ = 𝟙 H) :
    l.τ₂.hom (⟨1, by simp⟩ : (R).X₂) = tmul k S₀ (baseGenerator G hn 1) (1 : A) := by
  let x : (R).X₂ := ⟨1, by simp⟩
  have hx : x ∈ (R).X₂.grading.piece 0 :=
    (mem_ofIdeal_piece_iff (Ideal.isHomogeneous_span_singleton G.opposite.piece
      ⟨0, SetLike.one_mem_graded _⟩)).2 (SetLike.one_mem_graded G.opposite.piece)
  apply cover_injOn G H 0 (GradedModuleCat.map_mem l.τ₂ hx) (tmul_one_mem G _ _ _)
  have he := l.comm₂₃
  rw [hl, Category.comp_id] at he
  have hπ := congrArg (fun f : (R).X₂ ⟶ H => f.hom x) he
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  rw [cover_tmul, op_one, one_smul, baseGenerator_val, rightHeadCoordinate_apply]
  exact hπ.trans (LinearMap.congr_fun
    (gradedPositiveMulQuotientπ_hom (SetLike.one_mem_graded G.opposite.piece)) x)

private theorem comparison_letter (hn : ∀ i < 0, G.piece i = ⊥)
    (l : R ⟶ U) (hl : l.τ₃ = 𝟙 H) (v : V) :
    l.τ₁.hom (G.firstPresentationMap.hom (atUnit G V 1 v)) =
      ((oneGenerator G hn).symm v).val := by
  let x : (R).X₂ := ⟨1, by simp⟩
  let y := G.firstPresentationMap.hom (atUnit G V 1 v)
  have hy : y.val = op v.val • x := by
    apply Subtype.ext
    apply unop_injective
    simp only [y, atUnit_apply G V 1, G.firstPresentationMap_tmul, x, Submodule.coe_smul,
      smul_eq_mul, mul_one, unop_op]
  have he := congrArg (fun f : (R).X₁ ⟶ (U).X₂ => f.hom y) l.comm₁₂
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_kernelι,
    Submodule.subtype_apply] at he
  apply Subtype.ext
  refine he.trans ?_
  rw [hy, map_smul, comparison_unit G hn l hl, smul_tmul_right,
    MulOpposite.smul_eq_mul_unop, unop_op, one_mul]
  have h := inclusion_kernelStrandEquiv_symm G H 0 1 ((oneGenerator G hn).symm v)
  rw [kernelStrandEquiv_symm_oneGenerator_symm, inclusion_tmul] at h
  exact h

private theorem exists_comparison (hs : (U).ShortExact) : ∃ l : R ⟶ U, l.τ₃ = 𝟙 H := by
  let _ : Epi (cover G H 0) := hs.epi_g
  let a := Projective.factorThru (R).g (cover G H 0)
  have ha : a ≫ (U).g = (R).g := Projective.factorThru_comp _ _
  have hb : ((R).f ≫ a) ≫ (U).g = 0 := by rw [Category.assoc, ha, (R).zero]
  let _ : Mono (U).f := hs.mono_f
  exact ⟨ShortComplex.homMk (hs.exact.lift _ hb) a (𝟙 H) (hs.exact.lift_f _ hb)
    (by rw [ha, Category.comp_id]), rfl⟩

private theorem comparison_representative (hn : ∀ i < 0, G.piece i = ⊥)
    (l : R ⟶ U) (hl : l.τ₃ = 𝟙 H) (ψ : BimoduleRightDual S₀ V)
    (f : (U).X₁ ⟶ (H).shiftObj 1)
    (hf : ∀ v : V, f.hom ((oneGenerator G hn).symm v).val = G.rightHeadCoordinate hn (ψ v)) :
    l.τ₁ ≫ f = G.letterRepresentative hn ψ := by
  apply (G.firstPresentationHomEquiv hn _
    (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1)).injective
  rw [G.firstPresentationHomEquiv_apply, G.firstPresentationHomEquiv_apply,
    G.firstPresentationMap_letterRepresentative]
  apply evalAtUnit_injective G V 1
  refine LinearMap.ext fun v => ?_
  simp only [evalAtUnit_apply G V 1, GradedModuleCat.hom_comp, LinearMap.comp_apply]
  refine ((congrArg f.hom (comparison_letter G hn l hl v)).trans (hf v)).trans ?_
  rw [atUnit_apply G V 1, G.firstLetterHomEquivRightDual_symm_tmul, op_one, one_smul]

private theorem boundary_one [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (hs : (U).ShortExact) (hp : Projective (U).X₂) (f : (U).X₁ ⟶ (H).shiftObj 1) :
    (ProjectivePresentationChain.snoc (S := U) (.nil H) hs hp).boundary f =
      hs.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  simp only [ProjectivePresentationChain.boundary_def, ProjectivePresentationChain.extension_snoc,
    ProjectivePresentationChain.extension_nil, Ext.mk₀_id_comp]

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]
local notation "T" => tower G h

private theorem representative_one_apply (ψ : BimoduleRightDual S₀ V) (v : V) :
    (representativeEquiv G h 1 (ψ.comp (oneGenerator G h.piece_eq_bot_of_neg).toLinearMap)).hom
      ((oneGenerator G h.piece_eq_bot_of_neg).symm v).val =
        G.rightHeadCoordinate h.piece_eq_bot_of_neg (ψ v) := by
  let e := oneGenerator G h.piece_eq_bot_of_neg
  let w : (T 1).generators G := e.symm v
  let φ : generatorDual G h 1 := ψ.comp e.toLinearMap
  have he : φ w = ψ v := congrArg ψ (e.apply_symm_apply v)
  exact (representativeEquiv_apply_val G h 1 φ w).trans
    (congrArg (G.rightHeadCoordinate h.piece_eq_bot_of_neg) he)

/-- Dual letters in the induced tower represent the regular augmentation boundary with the
same coefficient and the same internal shift. -/
theorem dualEquivExt_one [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (ψ : BimoduleRightDual S₀ V) :
    dualEquivExt G h 1 (ψ.comp (oneGenerator G h.piece_eq_bot_of_neg).toLinearMap) =
      G.degreeOneRightDualEquivExt h.piece_eq_bot_of_neg ψ := by
  let hn := h.piece_eq_bot_of_neg
  let f : (U).X₁ ⟶ (H).shiftObj 1 :=
    representativeEquiv G h 1 (ψ.comp (oneGenerator G hn).toLinearMap)
  have hs : (U).ShortExact := (T 0).shortExact G
  obtain ⟨l, hl⟩ := exists_comparison G hs
  have he := G.rightHeadSequence_shortExact.mk₀_τ₃_comp_extClass_comp hs l (add_zero 1)
    (Ext.mk₀ f)
  rw [hl, Ext.mk₀_id_comp, Ext.mk₀_comp_mk₀] at he
  rw [comparison_representative G hn l hl ψ f (representative_one_apply G h ψ)] at he
  refine (dualEquivExt_apply G h 1 (ψ.comp (oneGenerator G hn).toLinearMap)).trans ?_
  -- The first chain is the head followed by its induced presentation.
  refine (boundary_one G hs ((T 0).projective_induced G) f).trans ?_
  rw [G.degreeOneRightDualEquivExt_apply, rightAugmentationBoundary, homBoundary_apply]
  exact he

end TauCeti.InternalGrading.RightInduced
