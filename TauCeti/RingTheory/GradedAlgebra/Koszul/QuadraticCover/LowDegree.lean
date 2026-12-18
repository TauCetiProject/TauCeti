/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Square

/-!
# The first three components of the canonical quadratic cover

Evaluation identifies lengths zero and one with the original homogeneous components.
In length two its image is the submodule spanned by products of two degree-one elements.
It is injective there because the defining relations kill precisely the kernel of
balanced multiplication. No generation or Koszul hypothesis is required.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open RelativeQuadraticAlgebra

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "R" => G.degreeTwoRelations
local notation "μ" => eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R)

/-- Evaluation of a quadratic word agrees with balanced multiplication in the algebra. -/
theorem quadraticCoverEval_eval₂ (z : G.firstLetterStrand 1) :
    G.quadraticCoverEval (μ z) = (G.firstLetterMul 1 z).val := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [eval₂_tmul, map_mul, G.firstLetterMul_tmul]
    exact congrArg₂ (· * ·) (G.quadraticCoverEval_generator x) (G.quadraticCoverEval_generator y)
  | ha x y hx hy => rw [map_add, map_add, map_add, Submodule.coe_add, hx, hy]

/-- Evaluation is injective in length zero. -/
theorem quadraticCoverEval_injOn_zero :
    Set.InjOn G.quadraticCoverEval (lengthPiece R 0 : Set G.quadraticCover) := by
  rw [← range_base]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact congrArg _ (Subtype.ext ((G.quadraticCoverEval_base x).symm.trans
    (h.trans (G.quadraticCoverEval_base y))))

/-- Evaluation is injective in length one. -/
theorem quadraticCoverEval_injOn_one :
    Set.InjOn G.quadraticCoverEval (lengthPiece R 1 : Set G.quadraticCover) := by
  rw [← range_ι]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact congrArg _ (Subtype.ext ((G.quadraticCoverEval_generator x).symm.trans
    (h.trans (G.quadraticCoverEval_generator y))))

/-- Evaluation is injective in length two by the choice of the relation bimodule. -/
theorem quadraticCoverEval_injOn_two :
    Set.InjOn G.quadraticCoverEval (lengthPiece R 2 : Set G.quadraticCover) := by
  rw [← range_eval₂_base_ι]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [quadraticCoverEval_eval₂, quadraticCoverEval_eval₂] at h
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply eval₂_base_ι_eq_zero
  rw [mem_degreeTwoRelations_iff, map_sub, sub_eq_zero]
  exact Subtype.ext h

/-- The length-zero image is the whole degree-zero component. -/
theorem map_quadraticCoverEval_lengthPiece_zero :
    (lengthPiece R 0).map G.quadraticCoverEval.toLinearMap = G.piece 0 := by
  rw [← range_base, ← LinearMap.range_comp]
  have h : G.quadraticCoverEval.toLinearMap.comp G.quadraticCoverBase.toLinearMap =
      (G.piece 0).subtype := LinearMap.ext (G.quadraticCoverEval_base)
  rw [h, Submodule.range_subtype]

/-- The length-one image is the whole degree-one component. -/
theorem map_quadraticCoverEval_lengthPiece_one :
    (lengthPiece R 1).map G.quadraticCoverEval.toLinearMap = G.piece 1 := by
  rw [← range_ι, ← LinearMap.range_comp]
  have h : G.quadraticCoverEval.toLinearMap.comp G.quadraticCoverGenerator =
      (G.piece 1).subtype := LinearMap.ext (G.quadraticCoverEval_generator)
  rw [h, Submodule.range_subtype]

/-- The length-two image is the submodule spanned by products in degree one. -/
theorem map_quadraticCoverEval_lengthPiece_two :
    (lengthPiece R 2).map G.quadraticCoverEval.toLinearMap = G.piece 1 * G.piece 1 := by
  rw [← range_eval₂_base_ι, ← LinearMap.range_comp]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, quadraticCoverEval_eval₂]
    induction z using BalancedTensorProduct.induction_on with
    | ht x y =>
      rw [G.firstLetterMul_tmul]
      exact Submodule.mul_mem_mul x.prop y.prop
    | ha x y hx hy => rw [map_add, Submodule.coe_add]; exact Submodule.add_mem _ hx hy
  · refine Submodule.mul_le.mpr fun x hx y hy => ?_
    refine ⟨G.firstLetterTmul ⟨x, hx⟩ ⟨y, hy⟩, ?_⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, quadraticCoverEval_eval₂,
      firstLetterMul_tmul]

private def lengthEquiv (n : ℕ) (M : Submodule k A)
    (hi : Set.InjOn G.quadraticCoverEval (lengthPiece R n : Set G.quadraticCover))
    (hm : (lengthPiece R n).map G.quadraticCoverEval.toLinearMap = M) :
    lengthPiece R n ≃ₗ[k] M :=
  (LinearEquiv.ofInjective (G.quadraticCoverEval.toLinearMap.domRestrict (lengthPiece R n))
    hi.injective).trans (LinearEquiv.ofEq _ _ ((LinearMap.range_domRestrict _ _).trans hm))

private theorem lengthEquiv_apply (n : ℕ) (M : Submodule k A)
    (hi : Set.InjOn G.quadraticCoverEval (lengthPiece R n : Set G.quadraticCover))
    (hm : (lengthPiece R n).map G.quadraticCoverEval.toLinearMap = M) (x : lengthPiece R n) :
    (G.lengthEquiv n M hi hm x).val = G.quadraticCoverEval x.val := by
  rw [lengthEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact LinearEquiv.ofInjective_apply
    (G.quadraticCoverEval.toLinearMap.domRestrict (lengthPiece R n)) x

/-- The length-zero component of the cover identifies with degree zero. -/
def quadraticCoverZeroEquiv : lengthPiece R 0 ≃ₗ[k] G.piece 0 :=
  G.lengthEquiv 0 _ G.quadraticCoverEval_injOn_zero G.map_quadraticCoverEval_lengthPiece_zero

/-- The length-one component of the cover identifies with degree one. -/
def quadraticCoverOneEquiv : lengthPiece R 1 ≃ₗ[k] G.piece 1 :=
  G.lengthEquiv 1 _ G.quadraticCoverEval_injOn_one G.map_quadraticCoverEval_lengthPiece_one

/-- The length-two component identifies with the product of degree one with itself. -/
def quadraticCoverTwoEquiv : lengthPiece R 2 ≃ₗ[k] (G.piece 1 * G.piece 1 : Submodule k A) :=
  G.lengthEquiv 2 _ G.quadraticCoverEval_injOn_two G.map_quadraticCoverEval_lengthPiece_two

/-- The length-zero identification acts by evaluation. -/
@[simp] theorem coe_quadraticCoverZeroEquiv_apply (x : lengthPiece R 0) :
    (G.quadraticCoverZeroEquiv x).val = G.quadraticCoverEval x.val :=
  G.lengthEquiv_apply 0 _ G.quadraticCoverEval_injOn_zero
    G.map_quadraticCoverEval_lengthPiece_zero x

/-- The length-one identification acts by evaluation. -/
@[simp] theorem coe_quadraticCoverOneEquiv_apply (x : lengthPiece R 1) :
    (G.quadraticCoverOneEquiv x).val = G.quadraticCoverEval x.val :=
  G.lengthEquiv_apply 1 _ G.quadraticCoverEval_injOn_one
    G.map_quadraticCoverEval_lengthPiece_one x

/-- The length-two identification acts by evaluation. -/
@[simp] theorem coe_quadraticCoverTwoEquiv_apply (x : lengthPiece R 2) :
    (G.quadraticCoverTwoEquiv x).val = G.quadraticCoverEval x.val :=
  G.lengthEquiv_apply 2 _ G.quadraticCoverEval_injOn_two
    G.map_quadraticCoverEval_lengthPiece_two x

end TauCeti.InternalGrading
