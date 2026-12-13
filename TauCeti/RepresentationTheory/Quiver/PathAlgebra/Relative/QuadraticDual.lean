/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted from The Tau Ceti contributors' unpublished DGAInfinity-11.1-remaining-milestones
formalisation, stage 12 (12-native-quiver-dual.patch). -/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.Pairing

/-!
# The relative right quadratic dual as a quotient of the opposite path algebra

Reversal on the finite arrow basis identifies the free dual algebra with the
opposite path algebra. Under this isomorphism the two-sided ideals are generated
by the same quadratic elements.
-/

public section

noncomputable section

open MulOpposite
open scoped TauCeti.BimoduleRightDual

namespace TauCeti.PathAlgebra.ArrowBimodule

universe w u v

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q]

local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q
local notation "D" => BimoduleRightDual S V
local notation "U" => BalancedTensorProduct k S D D
local notation "T" => BalancedTensorProduct k S V V
local notation "P" => pathAlgebra k Q
local notation "F" => RelativeTensorAlgebra k S D
local notation "A" => RelativeTensorAlgebra k S V
local notation "e" => dualCoordEquiv k Q

section ReversedFree

variable [Finite (Σ a b : Q, a ⟶ b)]

private def reversedFree : F ≃ₐ[k] Aᵐᵒᵖ := by
  let m := RelativeTensorAlgebra.flipLift (e).toLinearMap (dualCoordEquiv_smul k Q)
    (dualCoordEquiv_op_smul k Q)
  let n := RelativeTensorAlgebra.flipLift (e).symm.toLinearMap (dualCoordEquiv_symm_smul k Q)
    (dualCoordEquiv_symm_op_smul k Q)
  apply AlgEquiv.ofAlgHom m (AlgHom.opComm n)
  · have h : (AlgHom.opComm m).comp n = AlgHom.id k A := by
      apply RelativeTensorAlgebra.hom_ext <;> ext x <;> simp [m, n]
    ext x
    exact congrArg op (AlgHom.congr_fun h x.unop)
  · apply RelativeTensorAlgebra.hom_ext <;> ext x <;> simp [m, n]

end ReversedFree

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- The tensor algebra of the reversed arrows is the opposite of the native path algebra. -/
def dualPathAlgebraEquiv : F ≃ₐ[k] Pᵐᵒᵖ :=
  (reversedFree k Q).trans (pathAlgebraEquiv k Q).op

/-- The reversed free comparison preserves the vertex coefficients. -/
@[simp] theorem dualPathAlgebraEquiv_base (s : S) :
    dualPathAlgebraEquiv k Q (RelativeTensorAlgebra.base k S D s) =
      op (pathAlgebraEquiv k Q (RelativeTensorAlgebra.base k S V s)) := by
  simp [dualPathAlgebraEquiv, reversedFree]

/-- A dual generator maps to its reversed arrow vector in the opposite path algebra. -/
@[simp] theorem dualPathAlgebraEquiv_ι (f : D) :
    dualPathAlgebraEquiv k Q (RelativeTensorAlgebra.ι k S D f) =
      op (pathAlgebraEquiv k Q (RelativeTensorAlgebra.ι k S V (e f))) := by
  simp [dualPathAlgebraEquiv, reversedFree]

/-- The inverse free comparison reverses a native path through the inverse arrow coordinates. -/
theorem dualPathAlgebraEquiv_symm_op (x : P) :
    (dualPathAlgebraEquiv k Q).symm (op x) =
      (RelativeTensorAlgebra.flipLift (e).symm.toLinearMap
        (dualCoordEquiv_symm_smul k Q) (dualCoordEquiv_symm_op_smul k Q)
        ((pathAlgebraEquiv k Q).symm x)).unop := by
  simp [dualPathAlgebraEquiv, reversedFree]

-- Match the base before its forward image expands into a sum of vertex idempotents.
/-- The inverse free comparison preserves vertex coefficients. -/
@[simp↓ 1100] theorem dualPathAlgebraEquiv_symm_op_base (s : S) :
    (dualPathAlgebraEquiv k Q).symm
        (op (pathAlgebraEquiv k Q (RelativeTensorAlgebra.base k S V s))) =
      RelativeTensorAlgebra.base k S D s := by
  apply (dualPathAlgebraEquiv k Q).injective
  simp only [AlgEquiv.apply_symm_apply, dualPathAlgebraEquiv_base]

/-- The inverse free comparison sends an arrow vector to its dual-coordinate generator. -/
@[simp] theorem dualPathAlgebraEquiv_symm_op_arrowToPathAlgebra (x : V) :
    (dualPathAlgebraEquiv k Q).symm (op (arrowToPathAlgebra k Q x)) =
      RelativeTensorAlgebra.ι k S D ((e).symm x) := by
  apply (dualPathAlgebraEquiv k Q).injective
  simp only [AlgEquiv.apply_symm_apply, dualPathAlgebraEquiv_ι, LinearEquiv.apply_symm_apply,
    pathAlgebraEquiv_ι_apply]

/-- The inverse free comparison sends a native arrow to its reversed dual generator. -/
@[simp↓ 1100] theorem dualPathAlgebraEquiv_symm_op_ofArrow {i j : Q} (a : i ⟶ j) :
    (dualPathAlgebraEquiv k Q).symm (op (ofArrow a : P)) =
      RelativeTensorAlgebra.ι k S D (dualArrow k Q ⟨i, j, a⟩) := by
  rw [dualPathAlgebraEquiv_symm_op]
  simp

/-- The inverse free comparison sends a native vertex idempotent to its base coefficient. -/
@[simp] theorem dualPathAlgebraEquiv_symm_op_vertexIdempotent [DecidableEq Q] (i : Q) :
    (dualPathAlgebraEquiv k Q).symm (op (vertexIdempotent k i)) =
      RelativeTensorAlgebra.base k S D (Pi.single i 1) := by
  rw [dualPathAlgebraEquiv_symm_op]
  simp

/-- The free comparison reverses the order of every quadratic tensor. -/
@[simp] theorem dualPathAlgebraEquiv_ι₂ (z : U) :
    dualPathAlgebraEquiv k Q (RelativeTensorAlgebra.ι₂ k S D z) =
      op (degreeTwoPathEquiv k Q (dualReverse k Q z) : P) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [RelativeTensorAlgebra.ι₂_tmul_eq_mul, map_mul, dualPathAlgebraEquiv_ι,
      dualPathAlgebraEquiv_ι, dualReverse_tmul, ← op_mul]
    apply congrArg op
    rw [coe_degreeTwoPathEquiv_apply, RelativeTensorAlgebra.ι₂_tmul_eq_mul, map_mul]
  | ha x y hx hy => simp [hx, hy]

private def toNativeDual (R : RelativeQuadraticAlgebra.Relations k S V) :
    { f : RelativeQuadraticAlgebra.rightQuadraticDual R →ₐ[k]
        quadraticDual k Q (pathRelations k Q R) //
      ∀ x : F, f (RelativeQuadraticAlgebra.mk _ x) =
        quadraticDualMk k Q (pathRelations k Q R) (dualPathAlgebraEquiv k Q x) } := by
  let f := (quadraticDualMk k Q (pathRelations k Q R)).comp
    (dualPathAlgebraEquiv k Q).toAlgHom
  let j := f.comp (RelativeTensorAlgebra.base k S D)
  let g := f.toLinearMap.comp (RelativeTensorAlgebra.ι k S D)
  have hl (s : S) (x : D) : g (s • x) = j s * g x := by
    simp [g, j, RelativeTensorAlgebra.ι_smul]
  have hr (s : S) (x : D) : g (op s • x) = g x * j s := by
    simp [g, j, RelativeTensorAlgebra.ι_op_smul]
  have hf : RelativeTensorAlgebra.lift j g hl hr = f :=
    RelativeTensorAlgebra.hom_ext (by simp [j]) (by simp [g])
  have hR (z : U) (hz : z ∈ RelativeQuadraticAlgebra.orthogonal R) :
      RelativeQuadraticAlgebra.eval₂ j g hl hr z = 0 := by
    rw [← RelativeTensorAlgebra.lift_ι₂, hf]
    simp only [f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, dualPathAlgebraEquiv_ι₂]
    exact quadraticDualMk_op_eq_zero ((dualReverse_mem_quadraticOrthogonal_iff k Q R z).2 hz)
  refine ⟨RelativeQuadraticAlgebra.lift (RelativeQuadraticAlgebra.orthogonal R) j g hl hr hR, ?_⟩
  intro x
  rw [RelativeQuadraticAlgebra.lift_mk, hf]
  simp only [f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]

private theorem toNativeDual_mk (R : RelativeQuadraticAlgebra.Relations k S V) (x : F) :
    (toNativeDual k Q R).val (RelativeQuadraticAlgebra.mk _ x) =
      quadraticDualMk k Q (pathRelations k Q R) (dualPathAlgebraEquiv k Q x) :=
  (toNativeDual k Q R).property x

private def fromNativeDual (R : RelativeQuadraticAlgebra.Relations k S V) :
    quadraticDual k Q (pathRelations k Q R) →ₐ[k]
      RelativeQuadraticAlgebra.rightQuadraticDual R := by
  let f := (RelativeQuadraticAlgebra.mk (RelativeQuadraticAlgebra.orthogonal R)).comp
    (dualPathAlgebraEquiv k Q).symm.toAlgHom
  apply quadraticDualLift f
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (Set.ext_iff.mp (image_orthogonal k Q R) x).mpr hx
  simp only [f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ← dualPathAlgebraEquiv_ι₂,
    AlgEquiv.symm_apply_apply]
  exact RelativeQuadraticAlgebra.mk_ι₂_eq_zero _ hz

private theorem fromNativeDual_mk (R : RelativeQuadraticAlgebra.Relations k S V) (x : Pᵐᵒᵖ) :
    fromNativeDual k Q R (quadraticDualMk k Q (pathRelations k Q R) x) =
      RelativeQuadraticAlgebra.mk _ ((dualPathAlgebraEquiv k Q).symm x) := by
  simp [fromNativeDual]

/-- The ordinary relative right quadratic dual of a finite arrow bimodule is the native
quadratic dual of its path presentation. -/
def quadraticDualEquiv (R : RelativeQuadraticAlgebra.Relations k S V) :
    RelativeQuadraticAlgebra.rightQuadraticDual R ≃ₐ[k]
      quadraticDual k Q (pathRelations k Q R) := by
  apply AlgEquiv.ofAlgHom (toNativeDual k Q R).val (fromNativeDual k Q R)
  · apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := quadraticDualMk_surjective k Q (pathRelations k Q R) y
    simp [fromNativeDual_mk, toNativeDual_mk]
  · apply RelativeQuadraticAlgebra.hom_ext
    · intro s
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← RelativeQuadraticAlgebra.mk_base,
        toNativeDual_mk, fromNativeDual_mk, AlgEquiv.symm_apply_apply]
    · intro v
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← RelativeQuadraticAlgebra.mk_ι,
        toNativeDual_mk, fromNativeDual_mk, AlgEquiv.symm_apply_apply]

/-- The quotient comparison is induced by the reversed free path algebra map. -/
@[simp] theorem quadraticDualEquiv_mk (R : RelativeQuadraticAlgebra.Relations k S V) (x : F) :
    quadraticDualEquiv k Q R (RelativeQuadraticAlgebra.mk _ x) =
      quadraticDualMk k Q (pathRelations k Q R) (dualPathAlgebraEquiv k Q x) :=
  toNativeDual_mk k Q R x

/-- The quotient comparison sends base coefficients to their classes in the opposite path algebra
quotient. -/
@[simp] theorem quadraticDualEquiv_base (R : RelativeQuadraticAlgebra.Relations k S V) (s : S) :
    quadraticDualEquiv k Q R
        (RelativeQuadraticAlgebra.base (RelativeQuadraticAlgebra.orthogonal R) s) =
      quadraticDualMk k Q (pathRelations k Q R)
        (op (pathAlgebraEquiv k Q (RelativeTensorAlgebra.base k S V s))) := by
  rw [← RelativeQuadraticAlgebra.mk_base, quadraticDualEquiv_mk, dualPathAlgebraEquiv_base]

/-- The quotient comparison sends a dual generator to the class of its reversed arrow vector. -/
@[simp] theorem quadraticDualEquiv_ι (R : RelativeQuadraticAlgebra.Relations k S V) (f : D) :
    quadraticDualEquiv k Q R
        (RelativeQuadraticAlgebra.ι (RelativeQuadraticAlgebra.orthogonal R) f) =
      quadraticDualMk k Q (pathRelations k Q R) (op (arrowToPathAlgebra k Q (e f))) := by
  rw [← RelativeQuadraticAlgebra.mk_ι, quadraticDualEquiv_mk, dualPathAlgebraEquiv_ι,
    pathAlgebraEquiv_ι_apply]

/-- The inverse quotient comparison is induced by the inverse reversed free path map. -/
@[simp↓] theorem quadraticDualEquiv_symm_mk (R : RelativeQuadraticAlgebra.Relations k S V)
    (x : Pᵐᵒᵖ) :
    (quadraticDualEquiv k Q R).symm (quadraticDualMk k Q (pathRelations k Q R) x) =
      RelativeQuadraticAlgebra.mk _ ((dualPathAlgebraEquiv k Q).symm x) :=
  fromNativeDual_mk k Q R x

end TauCeti.PathAlgebra.ArrowBimodule
