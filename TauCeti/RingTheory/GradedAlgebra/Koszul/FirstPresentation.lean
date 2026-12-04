/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Generators
public import TauCeti.RingTheory.GradedAlgebra.Koszul.MultiplicationStrand
import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Relations

/-!
# The canonical graded presentation of the positive right ideal

The first term is the right module obtained by inducing the degree-one generators from
degree zero. Its degree shift puts the generators in degree one. The degree pieces are the
images of the balanced multiplication strands.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat CategoryTheory

universe u v

variable {k : Type v} {A : Type u}

attribute [local instance] pieceRightModule pieceLeftModule

local notation "V₀[" 𝒢 "]" => ofDecomposition (trivialGrading k (InternalGrading.piece 𝒢 1))

section Semiring

variable [CommSemiring k] [Semiring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "T₀" => trivialGrading k S₀

/-- The base acts on the regular suffix by left multiplication. -/
local instance suffixBaseModule : Module S₀ A :=
  inferInstanceAs (Module (SetLike.GradeZero.subalgebra G.piece) A)

/-- The balancing and outer actions on a suffix commute. -/
local instance suffixActionsComm : SMulCommClass S₀ Aᵐᵒᵖ A :=
  inferInstanceAs (SMulCommClass (SetLike.GradeZero.subalgebra G.piece) Aᵐᵒᵖ A)

/-- The right base action preserves the generator factor. -/
local instance generatorGradedSMul : SetLike.GradedSMul (ofDecomposition T₀).opposite.piece
    V₀[G].piece := by
  rw [ofDecomposition_piece]
  exact instGradedSMulTrivialGradingOpposite k S₀ (M := G.piece 1)

/-- The left base action on the suffix preserves each piece. -/
local instance suffixBaseGradedSMul : SetLike.GradedSMul T₀ G.piece where
  smul_mem {i j s a} hs ha := by
    rcases (mem_trivialGrading_iff k S₀).1 hs with rfl | rfl
    · -- The restricted scalar action computes to multiplication in the ambient algebra.
      change s.val * a ∈ G.piece (0 + j)
      exact SetLike.mul_mem_graded s.prop ha
    · -- The restricted zero scalar is ambient zero multiplication, independently of its degree.
      change (0 : A) * a ∈ _
      simp

/-- The suffix's right action respects its grading. -/
local instance suffixGradedSMul : SetLike.GradedSMul G.opposite.piece G.piece := by
  simpa only [ofDecomposition_piece_eq] using instGradedSMulOppositeSelf G.piece

end Semiring

variable [CommRing k] [Ring A] [Algebra k A] (G : InternalGrading k A ℤ)

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "T₀" => trivialGrading k S₀

attribute [local instance] suffixBaseModule suffixActionsComm generatorGradedSMul
  suffixBaseGradedSMul suffixGradedSMul

section

variable [SetLike.GradedMonoid G.piece]

/-- The induced right module of generators, before its internal shift. -/
abbrev firstLetterModuleCarrier := BalancedTensorProduct k S₀ V₁ A

local notation "P" => G.firstLetterModuleCarrier

/-- Total grading before shifting the generating factor. -/
abbrev unshiftedFirstLetterGrading :=
  BalancedTensorProduct.grading (𝒜 := T₀) V₀[G] G

/-- The outer right action multiplies the suffix. -/
local instance firstLetterRightModule : Module Aᵐᵒᵖ P := BalancedTensorProduct.rightModule Aᵐᵒᵖ
/-- The outer action extends the ground scalars. -/
local instance firstLetterRightTower : IsScalarTower k Aᵐᵒᵖ P :=
  BalancedTensorProduct.rightIsScalarTower Aᵐᵒᵖ
/-- The outer right action adds degrees before the shift. -/
local instance firstLetterGradedSMul :
    SetLike.GradedSMul G.opposite.piece (unshiftedFirstLetterGrading G).piece :=
  BalancedTensorProduct.gradedSMul_right V₀[G] G Aᵐᵒᵖ G.opposite.piece

/-- The underlying graded module before shifting. -/
abbrev unshiftedFirstLetterModule : GradedModuleCat G.opposite.piece where
  carrier := P
  grading := unshiftedFirstLetterGrading G

/-- The graded right module freely induced over the base ring from the degree-one bimodule. -/
abbrev firstLetterModule : GradedModuleCat G.opposite.piece :=
  (unshiftedFirstLetterModule G).shiftObj 1

/-- A tensor with an arbitrary suffix in the algebra. -/
abbrev firstLetterTensor (x : V₁) (a : A) : G.firstLetterModule :=
  BalancedTensorProduct.tmul k S₀ x a

/-- Include a strand into the whole induced module. -/
def firstLetterInclusion (p : ℤ) : G.firstLetterStrand p →ₗ[k] G.firstLetterModule :=
  BalancedTensorProduct.map LinearMap.id (G.piece p).subtype (fun _ _ => rfl) (fun _ _ => rfl)

/-- Inclusion forgets only the assigned degree of the suffix. -/
@[simp] theorem firstLetterInclusion_tmul (p : ℤ) (x : V₁) (y : G.piece p) :
    G.firstLetterInclusion p (G.firstLetterTmul x y) = G.firstLetterTensor x y.val :=
  BalancedTensorProduct.map_tmul ..

/-- Every homogeneous tensor is represented by a strand of one smaller suffix degree. -/
theorem firstLetterModule_piece (p : ℤ) :
    G.firstLetterModule.grading.piece (p + 1) = LinearMap.range (G.firstLetterInclusion p) := by
  have h : G.firstLetterModule.grading.piece (p + 1) = (unshiftedFirstLetterGrading G).piece p := by
    refine Submodule.ext fun z => ?_
    simpa only [add_sub_cancel_right] using (unshiftedFirstLetterModule G).mem_shiftObj_piece_iff
      1 (p + 1) z
  rw [h, unshiftedFirstLetterGrading, BalancedTensorProduct.grading_piece_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun q => Submodule.map₂_le.2 fun x hx y hy => ?_
    rw [ofDecomposition_piece, mem_trivialGrading_iff] at hx
    rcases hx with rfl | rfl
    · rw [sub_zero] at hy
      rw [BalancedTensorProduct.mk_apply]
      exact ⟨G.firstLetterTmul x ⟨y, hy⟩, G.firstLetterInclusion_tmul p x ⟨y, hy⟩⟩
    · simp
  · rintro _ ⟨z, rfl⟩
    induction z using BalancedTensorProduct.induction_on with
    | ht x y =>
      rw [G.firstLetterInclusion_tmul]
      apply (le_iSup (fun q : ℤ => Submodule.map₂ (BalancedTensorProduct.mk k S₀)
        (V₀[G].piece q) (G.piece (p - q))) 0 : _ ≤ _)
      rw [firstLetterTensor, ← BalancedTensorProduct.mk_apply]
      apply Submodule.apply_mem_map₂
      · simp [ofDecomposition_piece]
      · simp
    | ha x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

/-- The induced module is generated by its degree-one piece as a right module over the algebra. -/
theorem firstLetterModule_generated : G.firstLetterModule.grading.IsGeneratedInDegree Aᵐᵒᵖ 1 := by
  apply (isGeneratedInDegree_iff _ _).2
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht v a =>
    have hv : G.firstLetterTensor v 1 ∈ G.firstLetterModule.grading.piece 1 := by
      rw [← zero_add (1 : ℤ), G.firstLetterModule_piece]
      exact ⟨G.firstLetterTmul v (1 : S₀), G.firstLetterInclusion_tmul 0 v 1⟩
    have he : op a • G.firstLetterTensor v 1 = G.firstLetterTensor v a := by
      rw [firstLetterTensor, BalancedTensorProduct.smul_tmul_right]
      simp
    -- The induction principle uses raw balanced tensors; expose the presentation abbreviation.
    change G.firstLetterTensor v a ∈ _
    rw [← he]
    exact Submodule.smul_mem _ (op a) (Submodule.subset_span hv)
  | ha x y hx hy => exact Submodule.add_mem _ hx hy

private def wholeMul : P →ₗ[k] A :=
  BalancedTensorProduct.lift ((LinearMap.mul k A).comp (G.piece 1).subtype)
    (fun s v a => mul_assoc v.val s.val a)

private theorem wholeMul_tmul (v : V₁) (a : A) :
    wholeMul G (G.firstLetterTensor v a) = v.val * a :=
  BalancedTensorProduct.lift_tmul ..

private def wholeMulOp : G.firstLetterModule →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun z := op (wholeMul G z)
  map_add' x y := by simp
  map_smul' s z := by
    -- Scalar multiplication on the left regular opposite module is opposite multiplication.
    change op (wholeMul G (s • z)) = s * op (wholeMul G z)
    apply unop_injective
    exact BalancedTensorProduct.lift_smul_right Aᵐᵒᵖ _ _
      (fun t v a => (mul_assoc v.val a t.unop).symm) s z

private theorem wholeMul_inclusion (p : ℤ) (z : G.firstLetterStrand p) :
    wholeMul G (G.firstLetterInclusion p z) = (G.firstLetterMul p z).val := by
  have he : (wholeMul G).comp (G.firstLetterInclusion p) =
      (G.piece (p + 1)).subtype.comp (G.firstLetterMul p) := by
    apply BalancedTensorProduct.hom_ext
    intro v a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, G.firstLetterInclusion_tmul,
      wholeMul_tmul, G.firstLetterMul_tmul]
  exact LinearMap.congr_fun he z

end

variable [SetLike.GradedMonoid G.piece]

attribute [local instance] firstLetterRightModule firstLetterRightTower firstLetterGradedSMul

private theorem wholeMulOp_mem (z : G.firstLetterModule) :
    wholeMulOp G z ∈ gradedPositiveMulIdeal G.opposite.piece 1 := by
  induction z using BalancedTensorProduct.induction_on with
  | ht v a =>
    have hv : op v.val ∈ gradedPositiveMulIdeal G.opposite.piece 1 := by
      simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1) zero_lt_one
        ((G.op_mem_opposite_piece_iff _ _).2 v.prop)
    have hx := (gradedPositiveMulIdeal G.opposite.piece 1).smul_mem (op a) hv
    -- Unfold the opposite-valued linear map to apply the pure tensor formula in A.
    change op (wholeMul G (G.firstLetterTensor v a)) ∈ _
    rw [wholeMul_tmul]
    exact hx
  | ha x y hx hy => simpa only [map_add] using
      (gradedPositiveMulIdeal G.opposite.piece 1).add_mem hx hy

/-- The positive right ideal as the kernel of the projection to the regular head. -/
abbrev rightAugmentationIdealModule :=
  kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece))

local notation "K₁" => G.rightAugmentationIdealModule

/-- Multiplication onto the augmentation kernel, with the right action encoded by the opposite. -/
def firstPresentationMap : G.firstLetterModule ⟶ K₁ := by
  let f := (wholeMulOp G).codRestrict (Ideal.span {(1 : Aᵐᵒᵖ)}) (fun _ => by simp)
  let d := f.codRestrict (LinearMap.ker
    (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)).hom) (fun z => by
      rw [LinearMap.mem_ker, gradedPositiveMulQuotientπ_hom,
        gradedPositiveMulQuotientMk_eq_zero_iff]
      exact wholeMulOp_mem G z)
  refine ofHom d (LinearMap.isHomogeneous_def.2 fun p z hz => ?_)
  rw [add_zero]
  apply (mem_ker_piece _ _).2
  apply (mem_ofIdeal_piece_iff _).2
  -- Forget the two codomain restrictions to test degree in the ambient opposite algebra.
  change op (wholeMul G z) ∈ G.opposite.piece p
  apply (G.op_mem_opposite_piece_iff _ _).2
  have hz' : z ∈ G.firstLetterModule.grading.piece ((p - 1) + 1) := by simpa using hz
  rw [G.firstLetterModule_piece] at hz'
  obtain ⟨w, rfl⟩ := hz'
  rw [wholeMul_inclusion]
  simpa using (G.firstLetterMul (p - 1) w).prop

/-- The presentation sends a pure tensor to the product with the suffix on the right. -/
@[simp] theorem firstPresentationMap_tensor (v : V₁) (a : A) :
    (G.firstPresentationMap.hom (G.firstLetterTensor v a)).val.val.unop = v.val * a :=
  wholeMul_tmul G v a

/-- Multiplication on the induced module restricts to the balanced strand maps. -/
theorem firstPresentationMap_inclusion (p : ℤ) (z : G.firstLetterStrand p) :
    (G.firstPresentationMap.hom (G.firstLetterInclusion p z)).val.val.unop =
      (G.firstLetterMul p z).val := wholeMul_inclusion G p z

/-- The presentation has no kernel in degree one. -/
theorem firstPresentationMap_injOn :
    Set.InjOn G.firstPresentationMap.hom (G.firstLetterModule.grading.piece 1) := by
  intro x hx y hy he
  rw [← zero_add (1 : ℤ), G.firstLetterModule_piece] at hx hy
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨y', rfl⟩ := hy
  congr 1
  apply G.firstLetterMul_zero_injective
  apply Subtype.ext
  exact (G.firstPresentationMap_inclusion 0 x').symm.trans
    ((congrArg (fun t : K₁ => t.val.val.unop) he).trans (G.firstPresentationMap_inclusion 0 y'))

/-- A right Koszul algebra has all of its positive right ideal in the image of multiplication. -/
theorem IsRightKoszul.firstPresentationMap_epi {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) : Epi G.firstPresentationMap := by
  apply (GradedModuleCat.epi_iff_surjective _).2
  intro t
  have ht := (gradedPositiveMulQuotientMk_eq_zero_iff
    (SetLike.one_mem_graded G.opposite.piece) t.val).1
    (by simpa only [LinearMap.mem_ker, gradedPositiveMulQuotientπ_hom] using t.prop)
  rw [h.gradedPositiveMulIdeal_one_eq_span] at ht
  have hr : Ideal.span (G.opposite.piece 1 : Set Aᵐᵒᵖ) ≤ LinearMap.range (wholeMulOp G) := by
    apply Submodule.span_le.2
    intro x hx
    let v : G.piece 1 := ⟨x.unop, (G.mem_opposite_piece_iff _ _).1 hx⟩
    refine ⟨G.firstLetterTensor v 1, ?_⟩
    -- Unfold the opposite-valued map so that the tensor with unit suffix evaluates in A.
    change op (wholeMul G (G.firstLetterTensor v 1)) = x
    rw [wholeMul_tmul, mul_one]
    exact op_unop x
  obtain ⟨z, hz⟩ := hr ht
  exact ⟨z, Subtype.ext (Subtype.ext hz)⟩

/-- The balanced strand multiplication of a right Koszul algebra surjects in positive degrees. -/
theorem IsRightKoszul.firstLetterMul_surjective {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) (p : ℕ) :
    Function.Surjective (G.firstLetterMul p) := by
  intro a
  let π := gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)
  let t : G.rightAugmentationIdealModule := ⟨⟨op a.val, by simp⟩, by
    rw [LinearMap.mem_ker, gradedPositiveMulQuotientπ_hom, gradedPositiveMulQuotientMk_eq_zero_iff]
    simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1)
      (by positivity : (0 : ℤ) < (p : ℤ) + 1) ((G.op_mem_opposite_piece_iff _ _).2 a.prop)⟩
  have ht : t ∈ (kernelObj π).grading.piece ((p : ℤ) + 1) :=
    (mem_ker_piece _ _).2 ((mem_ofIdeal_piece_iff _).2 ((G.op_mem_opposite_piece_iff _ _).2 a.prop))
  obtain ⟨z, hz, he⟩ := GradedModuleCat.exists_mem_piece_of_surjective G.firstPresentationMap
    ((GradedModuleCat.epi_iff_surjective _).1 h.firstPresentationMap_epi) _ ht
  rw [G.firstLetterModule_piece] at hz
  obtain ⟨w, rfl⟩ := hz
  exact ⟨w, Subtype.ext ((G.firstPresentationMap_inclusion p w).symm.trans
    (congrArg (fun y : G.rightAugmentationIdealModule => y.val.val.unop) he))⟩

/-- The actual first-letter syzygies of a right Koszul algebra are generated
in degree two as a right module. -/
theorem IsRightKoszul.firstPresentationKernel_generated {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    (kernelObj G.firstPresentationMap).grading.IsGeneratedInDegree Aᵐᵒᵖ 2 := by
  let := h.firstPresentationMap_epi
  obtain ⟨r, hr⟩ := h.exists_isLinear
  exact hr.isGeneratedInDegree_two_kernelObj
    G.firstLetterModule_generated G.firstPresentationMap G.firstPresentationMap_injOn

/-- The kernel of the induced multiplication map is spanned, over the whole right algebra,
by the images of the actual quadratic relations in the balanced square. -/
theorem IsRightKoszul.firstPresentationKer_eq_span {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    LinearMap.ker G.firstPresentationMap.hom =
      Submodule.span Aᵐᵒᵖ
        (G.firstLetterInclusion 1 '' (LinearMap.ker (G.firstLetterMul 1) : Set _)) := by
  let L := kernelObj G.firstPresentationMap
  have hL := h.firstPresentationKernel_generated
  have he (w : G.firstLetterStrand 1) :
      G.firstLetterInclusion 1 w ∈ LinearMap.ker G.firstPresentationMap.hom ↔
        w ∈ LinearMap.ker (G.firstLetterMul 1) := by
    simp only [LinearMap.mem_ker]
    constructor
    · intro hw
      apply Subtype.ext
      exact (G.firstPresentationMap_inclusion 1 w).symm.trans
        (congrArg (fun t : G.rightAugmentationIdealModule => t.val.val.unop) hw)
    · intro hw
      apply Subtype.ext
      apply Subtype.ext
      apply unop_injective
      exact (G.firstPresentationMap_inclusion 1 w).trans (congrArg Subtype.val hw)
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · let x : L := ⟨z, hz⟩
    have hx := (isGeneratedInDegree_iff _ _).1 hL x
    apply Submodule.span_mono _ (Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.ker G.firstPresentationMap.hom).subtype hx)
    rintro _ ⟨t, ht, rfl⟩
    have ht' := (mem_ker_piece _ _).1 ht
    -- Internal degree two is suffix degree one plus the generator shift by one.
    change t.val ∈ G.firstLetterModule.grading.piece (1 + 1) at ht'
    rw [G.firstLetterModule_piece] at ht'
    obtain ⟨w, hw⟩ := ht'
    exact ⟨w, (he w).1 (hw ▸ t.prop), hw⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (he w).2 hw

end TauCeti.InternalGrading
