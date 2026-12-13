/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duals of arrow bimodules over division rings

The endpoints of an arrow may be different division rings. Each dual exchanges
them. Taking the rings and the carrier in one universe lets us iterate both
duals without identifying the endpoint rings.

For an `(E,D)`-bimodule, the left dual takes values in `E` and the right dual
in `D`. Evaluation into the right dual of the left dual is an isomorphism
under left finiteness alone. The other mixed evaluation uses right finiteness.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 232–233.
-/

public section

open MulOpposite

namespace TauCeti.Species

universe u

/-- A bimodule with its two endpoint division rings. Finiteness on either side
is a separate property, since an iterated dual may have infinite dimension. -/
structure Arrow where
  /-- The target division ring. -/
  left : Type u
  /-- The source division ring. -/
  right : Type u
  /-- The additive group of the bimodule. -/
  carrier : Type u
  [leftDivisionRing : DivisionRing left]
  [rightDivisionRing : DivisionRing right]
  [addCommGroup : AddCommGroup carrier]
  [leftModule : Module left carrier]
  [rightModule : Module rightᵐᵒᵖ carrier]
  [commute : SMulCommClass left rightᵐᵒᵖ carrier]

attribute [instance] Arrow.leftDivisionRing Arrow.rightDivisionRing Arrow.addCommGroup
  Arrow.leftModule Arrow.rightModule Arrow.commute

namespace Arrow

/-- Finite dimension over the target division ring. -/
def FiniteLeft (X : Arrow) : Prop := Module.Finite X.left X.carrier

/-- Finite dimension over the source division ring, acting on the right. -/
def FiniteRight (X : Arrow) : Prop := Module.Finite X.rightᵐᵒᵖ X.carrier

/-- Left finiteness uses the left module structure on the carrier. -/
theorem finiteLeft_def (X : Arrow) : X.FiniteLeft ↔ Module.Finite X.left X.carrier := Iff.rfl

/-- Right finiteness uses the opposite of the source ring. -/
theorem finiteRight_def (X : Arrow) :
    X.FiniteRight ↔ Module.Finite X.rightᵐᵒᵖ X.carrier := Iff.rfl

/-- A semilinear bimodule isomorphism. In a period of odd length the two
ring isomorphisms identify the exchanged endpoints. -/
@[ext]
structure Iso (X Y : Arrow) where
  /-- Transport on the left scalars. -/
  left : X.left ≃+* Y.left
  /-- Transport on the right scalars. -/
  right : X.right ≃+* Y.right
  /-- Transport on the underlying additive groups. -/
  map : X.carrier ≃+ Y.carrier
  /-- Semilinearity for the left action. -/
  map_left (a : X.left) (x : X.carrier) : map (a • x) = left a • map x
  /-- Semilinearity for the right action. -/
  map_right (b : X.right) (x : X.carrier) : map (op b • x) = op (right b) • map x

namespace Iso

variable {X Y Z : Arrow}

/-- The identity on a bimodule and its endpoints. -/
def refl (X : Arrow) : X.Iso X where
  left := .refl _
  right := .refl _
  map := .refl _
  map_left _ _ := rfl
  map_right _ _ := rfl

@[simp]
theorem refl_left (X : Arrow) : (refl X).left = RingEquiv.refl X.left := (rfl)

@[simp]
theorem refl_right (X : Arrow) : (refl X).right = RingEquiv.refl X.right := (rfl)

@[simp]
theorem refl_map (X : Arrow) : (refl X).map = AddEquiv.refl X.carrier := (rfl)

/-- Invert the additive map and both ring isomorphisms. -/
def symm (e : X.Iso Y) : Y.Iso X where
  left := e.left.symm
  right := e.right.symm
  map := e.map.symm
  map_left a x := e.map.injective (by simp [e.map_left])
  map_right b x := e.map.injective (by simp [e.map_right])

@[simp]
theorem symm_left (e : X.Iso Y) : e.symm.left = e.left.symm := (rfl)

@[simp]
theorem symm_right (e : X.Iso Y) : e.symm.right = e.right.symm := (rfl)

@[simp]
theorem symm_map (e : X.Iso Y) : e.symm.map = e.map.symm := (rfl)

/-- Compose two semilinear bimodule isomorphisms in diagram order. -/
def trans (e : X.Iso Y) (f : Y.Iso Z) : X.Iso Z where
  left := e.left.trans f.left
  right := e.right.trans f.right
  map := e.map.trans f.map
  map_left a x := by simp [e.map_left, f.map_left]
  map_right b x := by simp [e.map_right, f.map_right]

@[simp]
theorem trans_left (e : X.Iso Y) (f : Y.Iso Z) : (e.trans f).left = e.left.trans f.left := (rfl)

@[simp]
theorem trans_right (e : X.Iso Y) (f : Y.Iso Z) :
    (e.trans f).right = e.right.trans f.right := (rfl)

@[simp]
theorem trans_map (e : X.Iso Y) (f : Y.Iso Z) : (e.trans f).map = e.map.trans f.map := (rfl)

@[simp]
theorem refl_symm (X : Arrow) : (refl X).symm = refl X := by
  ext <;> simp

@[simp]
theorem symm_symm (e : X.Iso Y) : e.symm.symm = e := by
  ext <;> simp

@[simp]
theorem refl_trans (e : X.Iso Y) : (refl X).trans e = e := by
  ext <;> simp

@[simp]
theorem trans_refl (e : X.Iso Y) : e.trans (refl Y) = e := by
  ext <;> simp

@[simp]
theorem self_trans_symm (e : X.Iso Y) : e.trans e.symm = refl X := by
  ext <;> simp

@[simp]
theorem symm_trans_self (e : X.Iso Y) : e.symm.trans e = refl Y := by
  ext <;> simp

/-- Inverting a composite reverses the order of the two isomorphisms. -/
theorem symm_trans (e : X.Iso Y) (f : Y.Iso Z) :
    (e.trans f).symm = f.symm.trans e.symm := by
  ext <;> simp

/-- Composition of semilinear bimodule isomorphisms is associative. -/
theorem trans_assoc {W : Arrow} (e : X.Iso Y) (f : Y.Iso Z) (g : Z.Iso W) :
    (e.trans f).trans g = e.trans (f.trans g) := by
  ext <;> simp

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- View the isomorphism as semilinear over the left scalars. -/
def toLeft (e : X.Iso Y) : X.carrier ≃ₛₗ[RingHomClass.toRingHom e.left] Y.carrier where
  __ := e.map
  map_smul' := e.map_left

/-- View the isomorphism as semilinear over the opposite of the right scalars. -/
def toRight (e : X.Iso Y) :
    X.carrier ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.op e.right)] Y.carrier where
  __ := e.map
  map_smul' b := e.map_right b.unop

@[simp]
theorem toLeft_apply (e : X.Iso Y) (x : X.carrier) : e.toLeft x = e.map x := (rfl)

@[simp]
theorem toLeft_symm_apply (e : X.Iso Y) (y : Y.carrier) :
    e.toLeft.symm y = e.map.symm y := (rfl)

@[simp]
theorem toRight_apply (e : X.Iso Y) (x : X.carrier) : e.toRight x = e.map x := (rfl)

@[simp]
theorem toRight_symm_apply (e : X.Iso Y) (y : Y.carrier) :
    e.toRight.symm y = e.map.symm y := (rfl)

/-- Left finiteness is invariant under simultaneous change of endpoints. -/
theorem finiteLeft_iff (e : X.Iso Y) : X.FiniteLeft ↔ Y.FiniteLeft :=
  LinearMap.finite_iff_of_bijective e.toLeft.toLinearMap e.toLeft.bijective

/-- Right finiteness is invariant under simultaneous change of endpoints. -/
theorem finiteRight_iff (e : X.Iso Y) : X.FiniteRight ↔ Y.FiniteRight :=
  LinearMap.finite_iff_of_bijective e.toRight.toLinearMap e.toRight.bijective

end Iso

/-- The left dual of `X` has left action by precomposition with the right
action on `X`, and right action by multiplication on the values. -/
abbrev leftDual (X : Arrow.{u}) : Arrow.{u} := by
  letI : Module X.rightᵐᵒᵖᵐᵒᵖ (Module.Dual X.left X.carrier) :=
    inferInstanceAs (Module (DomMulAct X.rightᵐᵒᵖ) (X.carrier →ₗ[X.left] X.left))
  letI : Module X.right (Module.Dual X.left X.carrier) :=
    Module.compHom _ (RingEquiv.opOp X.right).toRingHom
  exact
    { left := X.right
      right := X.left
      carrier := Module.Dual X.left X.carrier
      commute := ⟨fun _ _ _ ↦ rfl⟩ }

/-- The right dual of `X` has left action by multiplication on the values,
and right action by precomposition with the left action on `X`. -/
abbrev rightDual (X : Arrow.{u}) : Arrow.{u} := by
  letI : SMulCommClass X.rightᵐᵒᵖ X.left X.carrier := SMulCommClass.symm ..
  letI : Module X.leftᵐᵒᵖ (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :=
    inferInstanceAs (Module (DomMulAct X.left) (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right))
  exact
    { left := X.right
      right := X.left
      carrier := X.carrier →ₗ[X.rightᵐᵒᵖ] X.right
      commute := ⟨fun _ _ _ ↦ rfl⟩ }

-- Use the bundled module only for precomposition. The other two actions are
-- pointwise and already simplify by Mathlib's linear map API.
/-- Left scalars act on left-linear forms by precomposition with the right action. -/
@[simp↓]
theorem leftDual_smul_apply (X : Arrow) (b : X.right)
    (φ : Module.Dual X.left X.carrier) (x : X.carrier) :
    letI := X.leftDual.leftModule
    (b • φ : Module.Dual X.left X.carrier) x = φ (op b • x) := (rfl)

/-- Right scalars act on right-linear forms by precomposition with the left action. -/
@[simp↓]
theorem rightDual_op_smul_apply (X : Arrow) (a : X.left)
    (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) (x : X.carrier) :
    letI := X.rightDual.rightModule
    (op a • ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) x = ψ (a • x) := (rfl)

namespace Iso

variable {X Y : Arrow.{u}}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Transport on the left dual, using the inverse map on arguments and the
left endpoint isomorphism on values. -/
def leftDual (e : X.Iso Y) : X.leftDual.Iso Y.leftDual where
  left := e.right
  right := e.left
  map := e.toLeft.arrowCongrAddEquiv e.left.toSemilinearEquiv
  map_left b φ := by
    apply LinearMap.ext
    intro y
    have h := e.symm.map_right (e.right b) y
    simp at h
    simp [h]
  map_right a φ := by
    apply LinearMap.ext
    intro y
    simp

/-- Transport on the right dual uses the right endpoint isomorphism on values. -/
def rightDual (e : X.Iso Y) : X.rightDual.Iso Y.rightDual where
  left := e.right
  right := e.left
  map :=
    let v : X.right ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.op e.right)] Y.right :=
      { __ := e.right.toAddEquiv, map_smul' := fun b x ↦ map_mul e.right x b.unop }
    e.toRight.arrowCongrAddEquiv v
  map_left b ψ := by
    apply LinearMap.ext
    intro y
    simp
  map_right a ψ := by
    apply LinearMap.ext
    intro y
    have h := e.symm.map_left (e.left a) y
    simp at h
    simp [h]

@[simp]
theorem leftDual_left (e : X.Iso Y) : e.leftDual.left = e.right := (rfl)

@[simp]
theorem leftDual_right (e : X.Iso Y) : e.leftDual.right = e.left := (rfl)

@[simp]
theorem rightDual_left (e : X.Iso Y) : e.rightDual.left = e.right := (rfl)

@[simp]
theorem rightDual_right (e : X.Iso Y) : e.rightDual.right = e.left := (rfl)

end Iso

variable (X : Arrow.{u})

/-- The left dual is finite on the right exactly when the arrow is finite on the left. -/
@[simp]
theorem finiteRight_leftDual_iff : X.leftDual.FiniteRight ↔ X.FiniteLeft := by
  rw [finiteRight_def, finiteLeft_def]
  -- Separation by linear forms gives injectivity before we know that the arrow is finite.
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  apply Module.Finite.of_injective (opDualEval X.left X.carrier)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact (Module.forall_dual_apply_eq_zero_iff X.left x).mp fun φ ↦ by
    simpa using LinearMap.congr_fun hx φ

/-- Evaluation into the right dual of the left dual is a bimodule
isomorphism for a left-finite arrow. -/
noncomputable def leftRightIso (h : X.FiniteLeft) : X.Iso X.leftDual.rightDual := by
  letI : Module.Finite X.left X.carrier := h
  exact
    { left := .refl _
      right := .refl _
      map := (opDualEvalEquiv X.left X.carrier).toAddEquiv
      map_left := (opDualEvalEquiv X.left X.carrier).map_smul
      map_right := by
        intro b x
        apply LinearMap.ext
        intro φ
        rw [X.leftDual.rightDual_op_smul_apply]
        simp }

/-- Evaluation into the left dual of the right dual is a bimodule
isomorphism for a right-finite arrow. -/
noncomputable def rightLeftIso (h : X.FiniteRight) : X.Iso X.rightDual.leftDual := by
  letI : Module.Finite X.rightᵐᵒᵖ X.carrier := h
  exact
    { left := .refl _
      right := .refl _
      map := (unopDualEvalEquiv X.right X.carrier).toAddEquiv
      map_left := by
        intro a x
        apply LinearMap.ext
        intro ψ
        rw [X.rightDual.leftDual_smul_apply]
        simp
      map_right := fun b ↦ (unopDualEvalEquiv X.right X.carrier).map_smul (op b) }

@[simp]
theorem leftRightIso_left (h : X.FiniteLeft) :
    (X.leftRightIso h).left = RingEquiv.refl X.left := (rfl)

@[simp]
theorem leftRightIso_right (h : X.FiniteLeft) :
    (X.leftRightIso h).right = RingEquiv.refl X.right := (rfl)

@[simp]
theorem rightLeftIso_left (h : X.FiniteRight) :
    (X.rightLeftIso h).left = RingEquiv.refl X.left := (rfl)

@[simp]
theorem rightLeftIso_right (h : X.FiniteRight) :
    (X.rightLeftIso h).right = RingEquiv.refl X.right := (rfl)

variable {X}
variable {Y : Arrow.{u}}

-- Simplify before the coercions on the bundled duals are reduced.

/-- Evaluate a transported left-linear form. -/
@[simp↓]
theorem Iso.leftDual_map_apply (e : X.Iso Y) (φ : Module.Dual X.left X.carrier)
    (y : Y.carrier) : e.leftDual.map φ y = e.left (φ (e.map.symm y)) := (rfl)

/-- Evaluate a transported right-linear form. -/
@[simp↓]
theorem Iso.rightDual_map_apply (e : X.Iso Y) (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right)
    (y : Y.carrier) : e.rightDual.map ψ y = e.right (ψ (e.map.symm y)) := (rfl)

/-- The image in the mixed bidual acts by evaluating left-linear forms. -/
@[simp↓]
theorem leftRightIso_map_apply (h : X.FiniteLeft) (x : X.carrier)
    (φ : Module.Dual X.left X.carrier) :
    (X.leftRightIso h).map x φ = φ x := by
  have : Module.Finite X.left X.carrier := h
  exact opDualEvalEquiv_apply X.left X.carrier x φ

/-- The image in the other mixed bidual evaluates right-linear forms. -/
@[simp↓]
theorem rightLeftIso_map_apply (h : X.FiniteRight) (x : X.carrier)
    (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :
    (X.rightLeftIso h).map x ψ = ψ x := by
  have : Module.Finite X.rightᵐᵒᵖ X.carrier := h
  exact unopDualEvalEquiv_apply X.right X.carrier x ψ

end Arrow

end TauCeti.Species
