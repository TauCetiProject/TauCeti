/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Generated
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.RingTheory.GradedAlgebra.PieceActions

/-!
# Graded right modules induced from degree zero

For a right module `W` over `A₀`, place the generators of `W ⊗_{A₀} A` in weight `d`.
The piece in degree `p + d` identifies with `W ⊗_{A₀} Aₚ` since projection onto
the homogeneous suffix splits its inclusion. This requires no flatness assumption.
The case `W = A₁`, `d = 1` gives the first-letter module of the positive ideal.

The scope `DegreeZeroRight` supplies the bimodule structures on homogeneous components
and the restriction of a graded right module to the degree-zero algebra.

This module generalizes the first-letter presentation and adapts an unpublished
formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite GradedModuleCat BalancedTensorProduct CategoryTheory

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (W : Type w) [AddCommGroup W] [Module k W] [Module (G.piece 0)ᵐᵒᵖ W]

local notation "S₀" => G.piece 0
local notation "P" => BalancedTensorProduct k S₀ W A
local notation "T₀" => trivialGrading k S₀
local notation "D" => ofDecomposition (trivialGrading k W)

attribute [local instance] pieceLeftModule degreeZeroModule degreeZeroActionsComm
  degreeZeroGradedSMul oppositeGradedSMul

/-- The trivial gradings on the coefficient ring and the generators are compatible. -/
local instance : SetLike.GradedSMul (ofDecomposition T₀).opposite.piece (D).piece := by
  rw [ofDecomposition_piece]
  exact instGradedSMulTrivialGradingOpposite k S₀ (M := W)

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

/-- The unshifted induction has total degree equal to the suffix degree. -/
abbrev unshifted : GradedModuleCat G.opposite.piece where
  carrier := P
  grading := BalancedTensorProduct.grading (𝒜 := T₀) D G
  gradedSMul := BalancedTensorProduct.gradedSMul_right D G Aᵐᵒᵖ G.opposite.piece

/-- Induction from the degree-zero algebra with generators placed in internal degree `d`. -/
abbrev term (d : ℤ) : GradedModuleCat G.opposite.piece :=
  (unshifted G W).shiftObj d

/-- Graded maps out of an induced module agree if they agree on all pure tensors. -/
@[ext] theorem term_hom_ext (d : ℤ) {N : GradedModuleCat.{max u w} G.opposite.piece}
    {f g : term G W d ⟶ N} (h : ∀ w a, f.hom (tmul k S₀ w a) = g.hom (tmul k S₀ w a)) :
    f = g :=
  GradedModuleCat.hom_ext
    (LinearMap.restrictScalars_injective k (BalancedTensorProduct.hom_ext h))

/-- Include the tensors with suffix of degree `p` in the whole induced module. -/
def inclusion (p : ℤ) : BalancedTensorProduct k S₀ W (G.piece p) →ₗ[k] P :=
  BalancedTensorProduct.map LinearMap.id (G.piece p).subtype (fun _ _ => rfl) (fun _ _ => rfl)

/-- Inclusion forgets only the degree annotation on the suffix. -/
@[simp] theorem inclusion_tmul (p : ℤ) (w : W) (a : G.piece p) :
    inclusion G W p (tmul k S₀ w a) = tmul k S₀ w a.val :=
  BalancedTensorProduct.map_tmul ..

/-- Inclusion of a homogeneous suffix commutes with changing the coefficient module. -/
theorem rTensor_inclusion {U : Type*} [AddCommGroup U] [Module k U] [Module S₀ᵐᵒᵖ U]
    [LinearMap.CompatibleSMul W U k S₀ᵐᵒᵖ] (f : W →ₗ[S₀ᵐᵒᵖ] U) (t : ℤ)
    (z : BalancedTensorProduct k S₀ W (G.piece t)) :
    rTensor k A f (inclusion G W t z) = inclusion G U t (rTensor k (G.piece t) f z) := by
  have he : (rTensor k A f).comp (inclusion G W t) =
      (inclusion G U t).comp (rTensor k (G.piece t) f) := by
    refine BalancedTensorProduct.hom_ext fun w a => ?_
    simp only [LinearMap.comp_apply, inclusion_tmul, rTensor_tmul]
  exact LinearMap.congr_fun he z

attribute [local instance] pieceRightModule pieceActionsComm pieceRightTower in
/-- Inclusion intertwines the right degree-zero action on a strand with the outer
right action on the induced module. -/
theorem inclusion_op_smul {p : ℤ} (b : S₀ᵐᵒᵖ) (z : BalancedTensorProduct k S₀ W (G.piece p)) :
    inclusion G W p (b • z) = op b.unop.val • inclusion G W p z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w a =>
    rw [smul_tmul_right, inclusion_tmul, inclusion_tmul, smul_tmul_right]
    exact congrArg (tmul k S₀ w) (G.coe_pieceRightModule_smul b.unop a)
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Projection of the suffix onto its degree-`p` component. -/
def projection (p : ℤ) : P →ₗ[k] BalancedTensorProduct k S₀ W (G.piece p) :=
  BalancedTensorProduct.map LinearMap.id (homogeneousProj G.piece p) (fun _ _ => rfl)
    (fun s a => by
      let : GradedAlgebra G.piece := G.isInternal.gradedAlgebra
      simp only [homogeneousProj_apply]
      exact Subtype.ext (DirectSum.coe_decompose_mul_of_left_mem_zero G.piece s.prop))

/-- The projection only changes the suffix on a pure tensor. -/
@[simp] theorem projection_tmul (p : ℤ) (w : W) (a : A) :
    projection G W p (tmul k S₀ w a) = tmul k S₀ w (homogeneousProj G.piece p a) :=
  BalancedTensorProduct.map_tmul ..

/-- The homogeneous suffix projection retracts the inclusion. -/
@[simp] theorem projection_inclusion (p : ℤ) (z : BalancedTensorProduct k S₀ W (G.piece p)) :
    projection G W p (inclusion G W p z) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w a => rw [inclusion_tmul, projection_tmul, homogeneousProj_apply_of_mem G.piece a.prop]
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The suffix inclusion is injective even when the inducing module is not flat. -/
theorem inclusion_injective (p : ℤ) : Function.Injective (inclusion G W p) :=
  Function.LeftInverse.injective (projection_inclusion G W p)

/-- The component of degree `p + d` consists of tensors with suffix in degree `p`. -/
theorem term_piece (d p : ℤ) :
    (term G W d).grading.piece (p + d) = LinearMap.range (inclusion G W p) := by
  have he : (term G W d).grading.piece (p + d) = (unshifted G W).grading.piece p := by
    refine Submodule.ext fun z => ?_
    simpa only [add_sub_cancel_right] using (unshifted G W).mem_shiftObj_piece_iff d (p + d) z
  rw [he]
  apply le_antisymm
  · simp only [unshifted, BalancedTensorProduct.grading_piece_eq_iSup]
    refine iSup_le fun q => Submodule.map₂_le.2 fun x hx y hy => ?_
    rw [ofDecomposition_piece, mem_trivialGrading_iff] at hx
    rcases hx with rfl | rfl
    · rw [sub_zero] at hy
      rw [BalancedTensorProduct.mk_apply]
      exact ⟨tmul k S₀ x ⟨y, hy⟩, inclusion_tmul G W p x ⟨y, hy⟩⟩
    · simp
  · rintro _ ⟨z, rfl⟩
    induction z using BalancedTensorProduct.induction_on with
    | ht w a =>
      rw [inclusion_tmul]
      have hw : w ∈ (D).piece 0 := by simp [ofDecomposition_piece]
      simpa only [zero_add] using tmul_mem_grading (𝒜 := T₀) D G hw a.prop
    | ha x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

/-- Identify the homogeneous component with its balanced tensor strand. -/
def pieceEquiv (d p : ℤ) :
    BalancedTensorProduct k S₀ W (G.piece p) ≃ₗ[k] (term G W d).grading.piece (p + d) :=
  (LinearEquiv.ofInjective (inclusion G W p) (inclusion_injective G W p)).trans
    (LinearEquiv.ofEq _ _ (term_piece G W d p).symm)

-- Exclude the bundled codomain from simp lookup so evaluation survives across imports.
/-- The strand equivalence acts by the inclusion on underlying elements. -/
@[simp] theorem pieceEquiv_val (d p : ℤ) (z : BalancedTensorProduct k S₀ W (G.piece p)) :
    (DFunLike.coe (F := no_index _) (β := no_index _) (pieceEquiv G W d p) z).val =
      inclusion G W p z := (rfl)

/-- The unit suffix places each generator in its specified degree. -/
@[simp↓] theorem tmul_one_mem (d : ℤ) (w : W) :
    tmul k S₀ w (1 : A) ∈ (term G W d).grading.piece d := by
  have hp := term_piece G W d 0
  rw [zero_add] at hp
  rw [hp]
  exact ⟨tmul k S₀ w (1 : S₀), inclusion_tmul G W 0 w 1⟩

/-- Induction places all generators in degree `d`. -/
theorem isGeneratedInDegree_term (d : ℤ) : (term G W d).grading.IsGeneratedInDegree Aᵐᵒᵖ d := by
  apply (isGeneratedInDegree_iff _ _).2
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht w a =>
    have he : op a • tmul k S₀ w (1 : A) = tmul k S₀ w a := by
      rw [smul_tmul_right, MulOpposite.smul_eq_mul_unop, unop_op, one_mul]
    rw [← he]
    exact Submodule.smul_mem _ (op a) (Submodule.subset_span (tmul_one_mem G W d w))
  | ha x y hx hy => exact Submodule.add_mem _ hx hy

variable [IsScalarTower k (G.piece 0)ᵐᵒᵖ W]

/-- The degree-`d` component recovers the module from which the term was induced. -/
def bottomEquiv (d : ℤ) : W ≃ₗ[k] (term G W d).grading.piece d :=
  (rid k S₀ W).symm.trans ((pieceEquiv G W d 0).trans (LinearEquiv.ofEq _ _ (by rw [zero_add])))

/-- The degree-`d` identification appends a unit suffix. -/
@[simp] theorem bottomEquiv_val (d : ℤ) (w : W) :
    (DFunLike.coe (F := no_index _) (β := no_index _) (bottomEquiv G W d) w).val =
      tmul k S₀ w (1 : A) := by
  -- Transport along `0 + d = d` preserves the underlying tensor.
  exact (pieceEquiv_val G W d 0 _).trans <| (congrArg (inclusion G W 0)
    (rid_symm_apply k S₀ W w)).trans (inclusion_tmul G W 0 w 1)

end TauCeti.InternalGrading.RightInduced

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

namespace DegreeZeroRight

-- Prefer Mathlib's regular right action in degree zero, as used by the canonical right dual.
attribute [scoped instance 900] pieceRightModule
attribute [scoped instance] pieceLeftModule pieceLeftTower pieceRightTower pieceActionsComm
  gradedAlgebra gradeZeroLeftTower gradeZeroRightTower

/-- Restriction of a graded right module to the opposite of the degree-zero algebra. -/
scoped instance rightBaseModule (N : GradedModuleCat G.opposite.piece) : Module S₀ᵐᵒᵖ N :=
  Module.compHom N (SetLike.GradeZero.subalgebra G.piece).val.toRingHom.op

/-- A restricted scalar acts through its image in the opposite algebra. -/
@[simp] theorem rightBaseModule_smul (N : GradedModuleCat G.opposite.piece)
    (s : S₀ᵐᵒᵖ) (x : N) : s • x = op s.unop.val • x := (rfl)

/-- Restriction to degree zero preserves the ground-scalar tower. -/
scoped instance rightBaseTower (N : GradedModuleCat G.opposite.piece) :
    IsScalarTower k S₀ᵐᵒᵖ N where
  smul_assoc c b x := smul_assoc c (op b.unop.val) x

end DegreeZeroRight

end TauCeti.InternalGrading
