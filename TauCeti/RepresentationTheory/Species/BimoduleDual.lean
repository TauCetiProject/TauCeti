/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions
public import TauCeti.LinearAlgebra.Dual.Opposite.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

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

attribute [simp] Iso.map_left Iso.map_right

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

/-- Transport a bimodule along an equality, for instance when reindexing a dual iterate. -/
def ofEq (h : X = Y) : X.Iso Y where
  left := RingEquiv.cast (R := Arrow.left) h
  right := RingEquiv.cast (R := Arrow.right) h
  map := AddEquiv.cast (M := Arrow.carrier) h
  map_left _ _ := by cases h; rfl
  map_right _ _ := by cases h; rfl

@[simp]
theorem ofEq_left (h : X = Y) :
    (ofEq h).left = RingEquiv.cast (R := Arrow.left) h := (rfl)

@[simp]
theorem ofEq_right (h : X = Y) :
    (ofEq h).right = RingEquiv.cast (R := Arrow.right) h := (rfl)

@[simp]
theorem ofEq_map (h : X = Y) :
    (ofEq h).map = AddEquiv.cast (M := Arrow.carrier) h := (rfl)

@[simp]
theorem ofEq_rfl (X : Arrow) : ofEq (rfl : X = X) = refl X := by
  ext <;> simp

/-- Invert the additive map and both ring isomorphisms. -/
def symm (e : X.Iso Y) : Y.Iso X where
  left := e.left.symm
  right := e.right.symm
  map := e.map.symm
  map_left a x := e.map.injective (by simp)
  map_right b x := e.map.injective (by simp)

@[simp]
theorem symm_left (e : X.Iso Y) : e.symm.left = e.left.symm := (rfl)

@[simp]
theorem symm_right (e : X.Iso Y) : e.symm.right = e.right.symm := (rfl)

@[simp]
theorem symm_map (e : X.Iso Y) : e.symm.map = e.map.symm := (rfl)

/-- The inverse map is semilinear over the inverse left endpoint map. -/
@[simp]
theorem map_symm_smul (e : X.Iso Y) (a : Y.left) (y : Y.carrier) :
    e.map.symm (a • y) = e.left.symm a • e.map.symm y :=
  e.symm.map_left a y

/-- The inverse map is semilinear over the inverse right endpoint map. -/
@[simp]
theorem map_symm_op_smul (e : X.Iso Y) (b : Y.right) (y : Y.carrier) :
    e.map.symm (op b • y) = op (e.right.symm b) • e.map.symm y :=
  e.symm.map_right b y

/-- Compose two semilinear bimodule isomorphisms in diagram order. -/
def trans (e : X.Iso Y) (f : Y.Iso Z) : X.Iso Z where
  left := e.left.trans f.left
  right := e.right.trans f.right
  map := e.map.trans f.map
  map_left a x := by simp
  map_right b x := by simp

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

/-- Composing two changes of index transports along the composite equality. -/
@[simp]
theorem ofEq_trans_ofEq (h : X = Y) (h' : Y = Z) :
    (ofEq h).trans (ofEq h') = ofEq (h.trans h') := by
  cases h
  simp

/-- Inverting a change of index transports along the reverse equality. -/
@[simp]
theorem ofEq_symm (h : X = Y) : (ofEq h).symm = ofEq h.symm := by
  cases h
  simp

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
theorem finiteLeft_iff (e : X.Iso Y) : X.FiniteLeft ↔ Y.FiniteLeft := by
  rw [finiteLeft_def, finiteLeft_def]
  exact LinearMap.finite_iff_of_bijective e.toLeft.toLinearMap e.toLeft.bijective

/-- Right finiteness is invariant under simultaneous change of endpoints. -/
theorem finiteRight_iff (e : X.Iso Y) : X.FiniteRight ↔ Y.FiniteRight := by
  rw [finiteRight_def, finiteRight_def]
  exact LinearMap.finite_iff_of_bijective e.toRight.toLinearMap e.toRight.bijective

end Iso

/-- The left dual of `X` has left action by precomposition with the right
action on `X`, and right action by multiplication on the values. -/
abbrev leftDual (X : Arrow.{u}) : Arrow.{u} where
  left := X.right
  right := X.left
  carrier := Module.Dual X.left X.carrier
  leftModule := OppositeDual.homModule X.right X.left X.carrier X.left
  commute := OppositeDual.homModule_smulCommClass X.right X.left X.carrier X.left X.leftᵐᵒᵖ

/-- The right dual of `X` has left action by multiplication on the values,
and right action by precomposition with the left action on `X`. -/
abbrev rightDual (X : Arrow.{u}) : Arrow.{u} where
  left := X.right
  right := X.left
  carrier := X.carrier →ₗ[X.rightᵐᵒᵖ] X.right
  rightModule := OppositeDual.rightDualModule X.left X.right X.carrier
  commute := OppositeDual.rightDualModule_smulCommClass X.left X.right X.carrier

/-- The bundled right action on the dual precomposes with the original left action.
The general `OppositeDual.rightDualModule_op_smul_apply` already supplies the simp rule. -/
theorem rightDual_op_smul_apply (X : Arrow) (a : X.left) (ψ : X.rightDual.carrier)
    (x : X.carrier) :
    letI := X.rightDual.rightModule
    (op a • ψ) x = ψ (a • x) :=
  OppositeDual.rightDualModule_op_smul_apply X.left X.right X.carrier a ψ x

namespace Iso

variable {X Y : Arrow}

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
    simp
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
    simp

/-- Left dual transport takes the identity isomorphism to the identity. -/
@[simp]
theorem leftDual_refl (X : Arrow) : (refl X).leftDual = refl X.leftDual := (rfl)

/-- Left dual transport preserves composition of isomorphisms. -/
@[simp]
theorem leftDual_trans {Z : Arrow} (e : X.Iso Y) (f : Y.Iso Z) :
    (e.trans f).leftDual = e.leftDual.trans f.leftDual := (rfl)

/-- Left dual transport takes the inverse isomorphism to the inverse transport. -/
@[simp]
theorem leftDual_symm (e : X.Iso Y) : e.symm.leftDual = e.leftDual.symm := (rfl)

/-- Right dual transport takes the identity isomorphism to the identity. -/
@[simp]
theorem rightDual_refl (X : Arrow) : (refl X).rightDual = refl X.rightDual := (rfl)

/-- Right dual transport preserves composition of isomorphisms. -/
@[simp]
theorem rightDual_trans {Z : Arrow} (e : X.Iso Y) (f : Y.Iso Z) :
    (e.trans f).rightDual = e.rightDual.trans f.rightDual := (rfl)

/-- Right dual transport takes the inverse isomorphism to the inverse transport. -/
@[simp]
theorem rightDual_symm (e : X.Iso Y) : e.symm.rightDual = e.rightDual.symm := (rfl)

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
  exact finite_oppositeDual_iff X.left X.carrier

/-- The right dual is finite on the left exactly when the arrow is finite on the right. -/
@[simp]
theorem finiteLeft_rightDual_iff : X.rightDual.FiniteLeft ↔ X.FiniteRight := by
  rw [finiteLeft_def, finiteRight_def]
  exact finite_unopDual_iff X.right X.carrier

/-- The right dimension of the left dual is the left dimension of the arrow. Both are zero by
convention if the arrow is infinite-dimensional on the left. -/
@[simp]
theorem finrank_leftDual :
    Module.finrank X.leftDual.rightᵐᵒᵖ X.leftDual.carrier = Module.finrank X.left X.carrier := by
  by_cases h : X.FiniteLeft
  · have : Module.Finite X.left X.carrier := X.finiteLeft_def.mp h
    let b := Module.finBasis X.left X.carrier
    let o := opLinearEquiv X.leftᵐᵒᵖ (M := X.left)
    have : Module.Finite X.leftᵐᵒᵖ X.left := .equiv o.symm
    have h₁ : Module.finrank X.leftᵐᵒᵖ X.left = 1 := o.finrank_eq.trans (Module.finrank_self _)
    exact (b.constr X.leftᵐᵒᵖ (M' := X.left)).finrank_eq.symm.trans
      (by rw [Module.finrank_pi_fintype]; simp [h₁])
  · rw [Module.finrank_of_not_finite (X.leftDual.finiteRight_def.not.mp
        (X.finiteRight_leftDual_iff.not.mpr h)),
      Module.finrank_of_not_finite (X.finiteLeft_def.not.mp h)]

/-- The left dimension of the right dual is the right dimension of the arrow. Both are zero by
convention if the arrow is infinite-dimensional on the right. -/
@[simp]
theorem finrank_rightDual :
    Module.finrank X.rightDual.left X.rightDual.carrier =
      Module.finrank X.rightᵐᵒᵖ X.carrier := by
  by_cases h : X.FiniteRight
  · have : Module.Finite X.rightᵐᵒᵖ X.carrier := X.finiteRight_def.mp h
    let b := Module.finBasis X.rightᵐᵒᵖ X.carrier
    exact (b.constr X.right (M' := X.right)).finrank_eq.symm.trans
      (by rw [Module.finrank_pi_fintype]; simp)
  · rw [Module.finrank_of_not_finite (X.rightDual.finiteLeft_def.not.mp
        (X.finiteLeft_rightDual_iff.not.mpr h)),
      Module.finrank_of_not_finite (X.finiteRight_def.not.mp h)]

/-- Evaluation into the right dual of the left dual is a bimodule
isomorphism for a left-finite arrow. -/
noncomputable def leftRightIso (h : X.FiniteLeft) : X.Iso X.leftDual.rightDual := by
  letI : Module.Finite X.left X.carrier := (finiteLeft_def X).mp h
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
  letI : Module.Finite X.rightᵐᵒᵖ X.carrier := (finiteRight_def X).mp h
  exact
    { left := .refl _
      right := .refl _
      map := (unopDualEvalEquiv X.right X.carrier).toAddEquiv
      map_left := by
        intro a x
        apply LinearMap.ext
        intro ψ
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
variable {Y : Arrow}

-- Simplify before the coercions on the bundled duals are reduced.

/-- Evaluate a transported left-linear form. -/
@[simp↓]
theorem Iso.leftDual_map_apply (e : X.Iso Y) (φ : Module.Dual X.left X.carrier)
    (y : Y.carrier) : e.leftDual.map φ y = e.left (φ (e.map.symm y)) := (rfl)

/-- Evaluate a transported right-linear form. -/
@[simp↓]
theorem Iso.rightDual_map_apply (e : X.Iso Y) (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right)
    (y : Y.carrier) : e.rightDual.map ψ y = e.right (ψ (e.map.symm y)) := (rfl)

/-- Evaluate the inverse transport of a left-linear form. -/
@[simp↓]
theorem Iso.leftDual_map_symm_apply (e : X.Iso Y) (φ : Module.Dual Y.left Y.carrier)
    (x : X.carrier) : e.leftDual.map.symm φ x = e.left.symm (φ (e.map x)) := (rfl)

/-- Evaluate the inverse transport of a right-linear form. -/
@[simp↓]
theorem Iso.rightDual_map_symm_apply (e : X.Iso Y) (ψ : Y.carrier →ₗ[Y.rightᵐᵒᵖ] Y.right)
    (x : X.carrier) : e.rightDual.map.symm ψ x = e.right.symm (ψ (e.map x)) := (rfl)

/-- The image in the mixed bidual acts by evaluating left-linear forms. -/
@[simp↓]
theorem leftRightIso_map_apply (h : X.FiniteLeft) (x : X.carrier)
    (φ : Module.Dual X.left X.carrier) :
    (X.leftRightIso h).map x φ = φ x := by
  have : Module.Finite X.left X.carrier := (finiteLeft_def X).mp h
  exact opDualEvalEquiv_apply X.left X.carrier x φ

/-- The image in the other mixed bidual evaluates right-linear forms. -/
@[simp↓]
theorem rightLeftIso_map_apply (h : X.FiniteRight) (x : X.carrier)
    (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :
    (X.rightLeftIso h).map x ψ = ψ x := by
  have : Module.Finite X.rightᵐᵒᵖ X.carrier := (finiteRight_def X).mp h
  exact unopDualEvalEquiv_apply X.right X.carrier x ψ

/-- A left-linear form applied to an inverse evaluation recovers the given bidual value. -/
@[simp↓]
theorem apply_leftRightIso_map_symm (h : X.FiniteLeft) (F : X.leftDual.rightDual.carrier)
    (φ : Module.Dual X.left X.carrier) :
    φ ((X.leftRightIso h).map.symm F) = F φ := by
  rw [← leftRightIso_map_apply h, AddEquiv.apply_symm_apply]

/-- A right-linear form applied to an inverse evaluation recovers the given bidual value. -/
@[simp↓]
theorem apply_rightLeftIso_map_symm (h : X.FiniteRight) (F : X.rightDual.leftDual.carrier)
    (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :
    ψ ((X.rightLeftIso h).map.symm F) = F ψ := by
  rw [← rightLeftIso_map_apply h, AddEquiv.apply_symm_apply]

end Arrow

end TauCeti.Species
