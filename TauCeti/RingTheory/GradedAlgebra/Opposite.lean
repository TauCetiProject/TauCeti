/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.Algebra.Module.GradedModule.Opposite

/-!
# The Koszul-signed opposite of an internally graded algebra

For an internally `ℤ`-graded algebra `A`, unital or not, its graded opposite has the same
underlying graded module and the multiplication

`op a * op b = (-1) ^ (p * q) • op (b * a)`

when `a` and `b` have degrees `p` and `q`.  The sign is essential for differentials and higher
graded operations; Mathlib's ordinary `MulOpposite` reverses multiplication without it.

The construction transports the ordinary opposite ring structure through the involution which
multiplies degree `p` by `(-1) ^ (p choose 2)`.  The binomial identity
`(p + q choose 2) = (p choose 2) + (q choose 2) + p*q` gives exactly the Koszul sign in the
transported product.  This avoids choosing degrees for nonhomogeneous elements and makes
associativity follow from transport.

## Main definitions

* `GradedOpposite G`: the Koszul-signed opposite algebra associated to an internal grading `G`.
* `GradedOpposite.op` and `GradedOpposite.unop`: the additive, degree-preserving passage between
  an algebra and its graded opposite.
* `GradedOpposite.transportRingEquiv`: the quadratic twist as a ring equivalence to the
  ordinary opposite, also for nonunital algebras.
* `GradedOpposite.map`: the induced homomorphism of signed opposites of graded algebras.
* `GradedOpposite.opAlgEquiv`: the algebra equivalence from the ordinary opposite of the
  graded opposite back to the original algebra.
* `GradedOpposite.differential`: the linear endomorphism induced on the graded opposite by a
  linear endomorphism of the algebra, unchanged on underlying elements.

## Main results

* `GradedOpposite.op_mul`: the signed reversed-product formula on homogeneous elements.
* `GradedOpposite.op_mem_piece_iff`: `op` preserves degree.
* `GradedOpposite.op_mul_op_of_even_right` and `GradedOpposite.op_mul_op_of_even_left`: a
  homogeneous factor of even degree reverses products without a Koszul sign.
* `GradedOpposite.map_id` and `GradedOpposite.map_comp`: functoriality of the signed opposite.
* `GradedOpposite.differential_map_mem` and `GradedOpposite.differential_leibniz`: the degree and
  graded Leibniz laws of a differential transport to the graded opposite, using only those two
  laws.

The convention follows B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3
and 7.
-/

public section

open scoped DirectSum

namespace TauCeti

universe uR uA

/-- The Koszul-signed opposite of the internally graded algebra `A`.

Its carrier is a copy of `A`; its multiplication below includes the Koszul sign. -/
inductive GradedOpposite {R : Type uR} {A : Type uA} [CommRing R] [NonUnitalRing A] [Module R A] :
    InternalGrading R A ℤ → Type uA where
  /-- Regard an element as an element of the graded opposite. -/
  | op (G : InternalGrading R A ℤ) (a : A) : GradedOpposite G

namespace GradedOpposite

variable {R : Type uR} {A : Type uA} [CommRing R]

section NonUnital

variable [NonUnitalRing A] [Module R A]

/-- Return an element of the graded opposite to the original algebra. -/
def unop : (_G : InternalGrading R A ℤ) → GradedOpposite _G → A
  | _, op _ a => a

@[simp]
theorem unop_op (G : InternalGrading R A ℤ) (a : A) : unop G (op G a) = a := by
  rfl

@[simp]
theorem op_unop (G : InternalGrading R A ℤ) (a : GradedOpposite G) : op G (unop G a) = a := by
  cases a
  rfl

/-- The equivalence used to transport the ordinary opposite algebra structure. It applies the
quadratic sign twist after forgetting that the source has graded-opposite multiplication.
Use `transportRingEquiv` for computations in the transported structure. -/
noncomputable def transportEquiv (G : InternalGrading R A ℤ) : GradedOpposite G ≃ Aᵐᵒᵖ :=
  ({
    toFun := fun x => MulOpposite.op (unop G x)
    invFun := fun x => op G x.unop
    left_inv := op_unop G
    right_inv := fun x => by simp
  } : GradedOpposite G ≃ Aᵐᵒᵖ).trans G.opposite.quadraticTwistEquiv.toEquiv

/-- The nonunital ring structure obtained by quadratic-twist transport. -/
noncomputable instance instNonUnitalRing (G : InternalGrading R A ℤ) :
    NonUnitalRing (GradedOpposite G) :=
  (transportEquiv G).nonUnitalRing

/-- The signed opposite is ring-equivalent to the ordinary opposite via the quadratic twist. -/
noncomputable def transportRingEquiv (G : InternalGrading R A ℤ) : GradedOpposite G ≃+* Aᵐᵒᵖ :=
  (transportEquiv G).ringEquiv

/-- Scalar multiplication on the graded opposite is transported by the quadratic twist. -/
noncomputable instance instModule (G : InternalGrading R A ℤ) : Module R (GradedOpposite G) :=
  { (transportEquiv G).ringEquiv.toAddEquiv.module R with
    smul := ((transportEquiv G).smul R).smul }

/-- Ring transport on an element represented by `a` is the quadratic twist of its opposite. -/
@[simp]
theorem transportRingEquiv_op (G : InternalGrading R A ℤ) (a : A) :
    transportRingEquiv G (op G a) = G.opposite.quadraticTwist (MulOpposite.op a) :=
  G.opposite.quadraticTwistEquiv_apply (MulOpposite.op a)

/-- Inverse ring transport applies the quadratic twist and then takes the graded opposite. -/
@[simp]
theorem transportRingEquiv_symm_apply (G : InternalGrading R A ℤ) (x : Aᵐᵒᵖ) :
    (transportRingEquiv G).symm x = op G (G.opposite.quadraticTwist x).unop :=
  congrArg (fun y : Aᵐᵒᵖ => op G y.unop) (G.opposite.quadraticTwistEquiv_symm_apply x)

/-- Ring transport preserves scalar multiplication for the transported module structure. -/
@[simp]
theorem transportRingEquiv_smul (G : InternalGrading R A ℤ) (r : R) (a : GradedOpposite G) :
    transportRingEquiv G (r • a) = r • transportRingEquiv G a :=
  ((transportRingEquiv G).toAddEquiv.linearEquiv R).map_smul r a

/-- Scalar multiplication can be moved out of the left factor of the signed product. -/
instance instIsScalarTower [SMulCommClass R A A]
    (G : InternalGrading R A ℤ) : IsScalarTower R (GradedOpposite G) (GradedOpposite G) where
  smul_assoc r x y := by
    apply (transportRingEquiv G).injective
    simp only [smul_eq_mul, map_mul, transportRingEquiv_smul]
    exact MulOpposite.unop_injective
      (mul_smul_comm r (transportRingEquiv G y).unop (transportRingEquiv G x).unop)

/-- Scalar multiplication can be moved out of the right factor of the signed product. -/
instance instSMulCommClass [IsScalarTower R A A]
    (G : InternalGrading R A ℤ) : SMulCommClass R (GradedOpposite G) (GradedOpposite G) where
  smul_comm r x y := by
    apply (transportRingEquiv G).injective
    simp only [smul_eq_mul, map_mul, transportRingEquiv_smul]
    exact MulOpposite.unop_injective
      (smul_mul_assoc r (transportRingEquiv G y).unop (transportRingEquiv G x).unop).symm

end NonUnital

section Unital

variable [Ring A] [Algebra R A]

/-- The transported ring extends the nonunital signed opposite when `A` has a unit. -/
noncomputable instance instRing (G : InternalGrading R A ℤ) : Ring (GradedOpposite G) :=
  { __ := instNonUnitalRing G
    __ := (transportEquiv G).ring }

/-- The algebra structure is transported from the ordinary opposite by `transportEquiv`. -/
noncomputable instance instAlgebra (G : InternalGrading R A ℤ) : Algebra R (GradedOpposite G) :=
  Equiv.algebra R (transportEquiv G)

/-- The transferred algebra map is inverse transport of the target algebra map. -/
private theorem algebraMap_eq_transport (G : InternalGrading R A ℤ) (r : R) :
    algebraMap R (GradedOpposite G) r =
      (transportRingEquiv G).symm (algebraMap R Aᵐᵒᵖ r) := rfl

/-- The transport equivalence is an algebra equivalence to the ordinary opposite. -/
private noncomputable def transportAlgEquiv (G : InternalGrading R A ℤ) :
    GradedOpposite G ≃ₐ[R] Aᵐᵒᵖ :=
  .ofCommutes (transportRingEquiv G) fun r ↦ by
    rw [algebraMap_eq_transport]
    exact (transportRingEquiv G).apply_symm_apply _

/-- The ordinary opposite of the Koszul-signed opposite is canonically equivalent to the
original algebra.  This is the scalar equivalence which identifies left modules over `A` with
right modules over its graded opposite. -/
noncomputable def opAlgEquiv (G : InternalGrading R A ℤ) :
    (GradedOpposite G)ᵐᵒᵖ ≃ₐ[R] A :=
  AlgEquiv.opComm (transportAlgEquiv G)

/-- On an element represented by `a : A`, the scalar equivalence from the ordinary opposite of
the graded opposite applies the quadratic twist. -/
@[simp]
theorem opAlgEquiv_op_op (G : InternalGrading R A ℤ) (a : A) :
    opAlgEquiv G (MulOpposite.op (op G a)) = G.quadraticTwist a := by
  calc
    opAlgEquiv G (MulOpposite.op (op G a)) =
        MulOpposite.unop (transportRingEquiv G (op G a)) := by
      rw [opAlgEquiv, AlgEquiv.opComm_apply_apply, transportAlgEquiv, AlgEquiv.ofCommutes_apply]
      rw [MulOpposite.unop_op]
    _ = G.quadraticTwist a := by
      rw [transportRingEquiv_op, G.unop_quadraticTwist, MulOpposite.unop_op]

/-- The inverse of the scalar equivalence represents `a` by the quadratic twist of `a`, since the
quadratic twist is an involution. -/
@[simp]
theorem opAlgEquiv_symm_apply (G : InternalGrading R A ℤ) (a : A) :
    (opAlgEquiv G).symm a = MulOpposite.op (op G (G.quadraticTwist a)) := by
  apply (opAlgEquiv G).injective
  rw [AlgEquiv.apply_symm_apply, opAlgEquiv_op_op]
  exact (G.quadraticTwist_involutive a).symm

end Unital

section NonUnital

variable [NonUnitalRing A] [Module R A]

/-- Two elements of a graded opposite are equal if their underlying elements are equal. -/
@[ext]
theorem ext (G : InternalGrading R A ℤ) {a b : GradedOpposite G}
    (h : unop G a = unop G b) : a = b := by
  rw [← op_unop G a, ← op_unop G b, h]

/-- Passage to the graded opposite is an `R`-linear equivalence. -/
noncomputable def opLinearEquiv (G : InternalGrading R A ℤ) : A ≃ₗ[R] GradedOpposite G where
  toFun := op G
  invFun := unop G
  left_inv := unop_op G
  right_inv := op_unop G
  map_add' x y := by
    apply (transportRingEquiv G).injective
    rw [map_add]
    simp only [transportRingEquiv_op, MulOpposite.op_add, map_add]
  map_smul' r x := by
    apply (transportRingEquiv G).injective
    simp only [transportRingEquiv_smul, transportRingEquiv_op, MulOpposite.op_smul, map_smul,
      RingHom.id_apply]

@[simp]
theorem opLinearEquiv_apply (G : InternalGrading R A ℤ) (a : A) :
    opLinearEquiv G a = op G a := (rfl)

@[simp]
theorem opLinearEquiv_symm_apply (G : InternalGrading R A ℤ) (a : GradedOpposite G) :
    (opLinearEquiv G).symm a = unop G a := (rfl)

/-- The grading on the signed opposite, transported degreewise by `op`. -/
noncomputable def grading (G : InternalGrading R A ℤ) : InternalGrading R (GradedOpposite G) ℤ :=
  G.map (opLinearEquiv G)

/-- An element belongs to degree `p` of the graded opposite exactly when its underlying element
belongs to degree `p` in the original algebra. -/
theorem op_mem_piece_iff (G : InternalGrading R A ℤ) (p : ℤ) (a : A) :
    op G a ∈ (grading G).piece p ↔ a ∈ G.piece p := by
  simp [grading]

/-- Membership in a graded-opposite piece can be tested after applying `unop`. -/
@[simp]
theorem mem_piece_iff (G : InternalGrading R A ℤ) (p : ℤ) (a : GradedOpposite G) :
    a ∈ (grading G).piece p ↔ unop G a ∈ G.piece p := by
  simpa only [op_unop G a] using op_mem_piece_iff G p (unop G a)

/-- A signed opposite `u • op a` of an element `a` of degree `p` lies in degree `p` of the graded
opposite. -/
theorem units_smul_op_mem_piece (G : InternalGrading R A ℤ) (u : ℤˣ) {p : ℤ} {a : A}
    (ha : a ∈ G.piece p) : u • op G a ∈ (grading G).piece p := by
  rw [Units.smul_def]
  exact zsmul_mem ((op_mem_piece_iff G p a).2 ha) _

@[simp]
theorem op_zero (G : InternalGrading R A ℤ) : op G (0 : A) = 0 :=
  (opLinearEquiv G).map_zero

@[simp]
theorem op_add (G : InternalGrading R A ℤ) (a b : A) : op G (a + b) = op G a + op G b :=
  (opLinearEquiv G).map_add a b

@[simp]
theorem op_neg (G : InternalGrading R A ℤ) (a : A) : op G (-a) = -op G a :=
  (opLinearEquiv G).map_neg a

@[simp]
theorem op_sub (G : InternalGrading R A ℤ) (a b : A) : op G (a - b) = op G a - op G b :=
  (opLinearEquiv G).map_sub a b

@[simp]
theorem op_smul (G : InternalGrading R A ℤ) (r : R) (a : A) : op G (r • a) = r • op G a :=
  (opLinearEquiv G).map_smul r a

@[simp]
theorem op_units_smul (G : InternalGrading R A ℤ) (u : ℤˣ) (a : A) : op G (u • a) = u • op G a :=
  map_zsmul_unit (opLinearEquiv G) u a

@[simp]
theorem op_sum (G : InternalGrading R A ℤ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    op G (∑ i ∈ s, f i) = ∑ i ∈ s, op G (f i) :=
  map_sum (opLinearEquiv G) f s

@[simp]
theorem unop_zero (G : InternalGrading R A ℤ) : unop G (0 : GradedOpposite G) = 0 :=
  (opLinearEquiv G).symm.map_zero

@[simp]
theorem unop_add (G : InternalGrading R A ℤ) (a b : GradedOpposite G) :
    unop G (a + b) = unop G a + unop G b :=
  (opLinearEquiv G).symm.map_add a b

@[simp]
theorem unop_neg (G : InternalGrading R A ℤ) (a : GradedOpposite G) :
    unop G (-a) = -unop G a :=
  (opLinearEquiv G).symm.map_neg a

@[simp]
theorem unop_sub (G : InternalGrading R A ℤ) (a b : GradedOpposite G) :
    unop G (a - b) = unop G a - unop G b :=
  (opLinearEquiv G).symm.map_sub a b

@[simp]
theorem unop_smul (G : InternalGrading R A ℤ) (r : R) (a : GradedOpposite G) :
    unop G (r • a) = r • unop G a :=
  (opLinearEquiv G).symm.map_smul r a

@[simp]
theorem unop_units_smul (G : InternalGrading R A ℤ) (u : ℤˣ) (a : GradedOpposite G) :
    unop G (u • a) = u • unop G a :=
  map_zsmul_unit (opLinearEquiv G).symm u a

@[simp]
theorem unop_sum (G : InternalGrading R A ℤ) {ι : Type*} (s : Finset ι)
    (f : ι → GradedOpposite G) : unop G (∑ i ∈ s, f i) = ∑ i ∈ s, unop G (f i) :=
  map_sum (opLinearEquiv G).symm f s

end NonUnital

section Unital

variable [Ring A] [Algebra R A]

section One

variable (G : InternalGrading R A ℤ) [SetLike.GradedOne G.piece]

/-- The unit of the graded opposite is the image of the original unit. -/
@[simp]
theorem op_one : op G (1 : A) = 1 := by
  apply (transportRingEquiv G).injective
  rw [map_one, transportRingEquiv_op,
    G.opposite.quadraticTwist_apply_of_mem (G.op_mem_opposite_piece_iff 0 1 |>.2
      (SetLike.one_mem_graded G.piece))]
  simp

@[simp]
theorem unop_one : unop G (1 : GradedOpposite G) = 1 := by
  rw [← op_one G, unop_op]

/-- The degree-zero piece of a graded opposite contains its unit. -/
instance instGradedOne : SetLike.GradedOne (grading G).piece where
  one_mem := by
    rw [← op_one G, op_mem_piece_iff]
    exact SetLike.one_mem_graded G.piece

end One

end Unital

section NonUnital

variable [NonUnitalRing A] [Module R A]

section Mul

variable (G : InternalGrading R A ℤ) [SetLike.GradedMul G.piece]

/-- Multiplication in the graded opposite reverses homogeneous factors and inserts their Koszul
sign. -/
theorem op_mul {p q : ℤ} {a b : A} (ha : a ∈ G.piece p) (hb : b ∈ G.piece q) :
    op G a * op G b = (p * q).negOnePow • op G (b * a) := by
  rw [Units.smul_def]
  apply (transportRingEquiv G).injective
  rw [map_mul, map_zsmul, transportRingEquiv_op, transportRingEquiv_op, transportRingEquiv_op]
  -- Evaluate the twists on the original homogeneous factors and their reversed product.
  rw [G.opposite.quadraticTwist_apply_of_mem (G.op_mem_opposite_piece_iff p a |>.2 ha),
    G.opposite.quadraticTwist_apply_of_mem (G.op_mem_opposite_piece_iff q b |>.2 hb)]
  have hba : b * a ∈ G.piece (p + q) := by
    rw [add_comm]
    exact SetLike.mul_mem_graded hb ha
  rw [G.opposite.quadraticTwist_apply_of_mem
    (G.op_mem_opposite_piece_iff (p + q) (b * a) |>.2 hba)]
  simp only [Int.cast_smul_eq_zsmul R, smul_mul_assoc, mul_smul_comm, ← MulOpposite.op_mul,
    smul_smul]
  apply congrArg (· • MulOpposite.op (b * a))
  simp only [← mul_assoc, ← Units.val_mul, InternalGrading.negOnePow_quadraticExponent_add]
  have hsign : (p * q).negOnePow * (p * q).negOnePow = (1 : ℤˣ) :=
    Int.units_mul_self _
  rw [hsign, one_mul]
  congr 1
  ac_rfl

variable [SMulCommClass R A A] in
/-- Multiplying on the right by the image of a homogeneous element of even degree in the graded
opposite reverses the factors without a Koszul sign. -/
theorem op_mul_op_of_even_right {q : ℤ} {b : A} (hb : b ∈ G.piece q) (hq : Even q) (a : A) :
    op G a * op G b = op G (b * a) := by
  have key : (LinearMap.mulRight R (op G b)).comp (opLinearEquiv G).toLinearMap =
      (opLinearEquiv G).toLinearMap.comp (LinearMap.mulLeft R b) := by
    refine G.linearMap_ext fun p a ha ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, opLinearEquiv_apply]
    rw [op_mul G ha hb, Int.negOnePow_even _ (hq.mul_left p), one_smul]
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, opLinearEquiv_apply] using
    LinearMap.congr_fun key a

variable [IsScalarTower R A A] in
/-- Multiplying on the left by the image of a homogeneous element of even degree in the graded
opposite reverses the factors without a Koszul sign. -/
theorem op_mul_op_of_even_left {q : ℤ} {b : A} (hb : b ∈ G.piece q) (hq : Even q) (a : A) :
    op G b * op G a = op G (a * b) := by
  have key : (LinearMap.mulLeft R (op G b)).comp (opLinearEquiv G).toLinearMap =
      (opLinearEquiv G).toLinearMap.comp (LinearMap.mulRight R b) := by
    refine G.linearMap_ext fun p a ha ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, opLinearEquiv_apply]
    rw [op_mul G hb ha, Int.negOnePow_even _ (hq.mul_right p), one_smul]
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, opLinearEquiv_apply] using
    LinearMap.congr_fun key a

/-- Returning a homogeneous product from the graded opposite reverses its factors and retains the
Koszul sign. -/
theorem unop_mul {p q : ℤ} {a b : GradedOpposite G}
    (ha : a ∈ (grading G).piece p) (hb : b ∈ (grading G).piece q) :
    unop G (a * b) = (p * q).negOnePow • (unop G b * unop G a) := by
  have h := op_mul G ((mem_piece_iff G p a).1 ha) ((mem_piece_iff G q b).1 hb)
  rw [op_unop, op_unop] at h
  have key := congrArg (opLinearEquiv G).symm h
  simpa only [Units.smul_def, map_zsmul, opLinearEquiv_symm_apply, unop_op] using key

/-- The homogeneous pieces of a graded opposite are closed under its signed multiplication. -/
instance instGradedMul : SetLike.GradedMul (grading G).piece where
  mul_mem := by
    intro p q x y hx hy
    rw [← op_unop G x, ← op_unop G y]
    rw [op_mul G ((mem_piece_iff G p x).1 hx) ((mem_piece_iff G q y).1 hy)]
    rw [Units.smul_def]
    exact ((grading G).piece (p + q)).toAddSubgroup.zsmul_mem
      ((op_mem_piece_iff G (p + q) _).2 <| by
      rw [add_comm]
      exact SetLike.mul_mem_graded ((mem_piece_iff G q y).1 hy)
        ((mem_piece_iff G p x).1 hx)) _

end Mul

end NonUnital

section Unital

variable [Ring A] [Algebra R A]

@[simp]
theorem op_zsmul (G : InternalGrading R A ℤ) (n : ℤ) (a : A) : op G ((n : A) * a) = n • op G a := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (opLinearEquiv G) n a

@[simp]
theorem unop_zsmul (G : InternalGrading R A ℤ) (n : ℤ) (a : GradedOpposite G) :
    unop G ((n : GradedOpposite G) * a) = n • unop G a := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (opLinearEquiv G).symm n a

section Monoid

variable (G : InternalGrading R A ℤ) [SetLike.GradedMonoid G.piece]

/-- The homogeneous pieces of a graded opposite form a graded monoid. -/
instance instGradedMonoid : SetLike.GradedMonoid (grading G).piece where
  __ := instGradedOne G
  __ := instGradedMul G

/-- The signed opposite is internally graded by the same degrees as the original algebra. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading G).piece :=
  (grading G).isInternal.gradedAlgebra

end Monoid

section Maps

variable {B C : Type*} [Ring B] [Ring C] [Algebra R B] [Algebra R C]
  (G : InternalGrading R A ℤ) (H : InternalGrading R B ℤ) (K : InternalGrading R C ℤ)
  [GradedAlgebra G.piece] [GradedAlgebra H.piece] [GradedAlgebra K.piece]

private theorem map_mul_aux (f : G.piece →ₐᵍ[R] H.piece) :
    ∀ x y : GradedOpposite G,
      op H (f (unop G (x * y))) = op H (f (unop G x)) * op H (f (unop G y)) := by
  -- Bundling the underlying linear map lets additivity handle the induction steps.
  let F := (opLinearEquiv H).toLinearMap ∘ₗ
    f.toAlgHom.toLinearMap ∘ₗ (opLinearEquiv G).symm.toLinearMap
  suffices h : ∀ x y, F (x * y) = F x * F y from h
  intro x y
  induction x using DirectSum.Decomposition.inductionOn (ℳ := (grading G).piece) with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn (ℳ := (grading G).piece) with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | homogeneous y =>
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        opLinearEquiv_apply, opLinearEquiv_symm_apply, AlgHom.toLinearMap_apply,
        GradedAlgHom.coe_toAlgHom]
      rw [unop_mul G x.property y.property, op_mul H
        (Graded.map_mem f ((mem_piece_iff G _ _).1 x.property))
        (Graded.map_mem f ((mem_piece_iff G _ _).1 y.property))]
      simp only [Units.smul_def, map_zsmul, map_mul]
      exact map_zsmul (opLinearEquiv H) _ _

/-- The underlying algebra homomorphism acts by the original map between `unop` and `op`. -/
private theorem map_algHom_apply (f : G.piece →ₐᵍ[R] H.piece) (x : GradedOpposite G) :
    AlgHom.ofLinearMap
      ((opLinearEquiv H).toLinearMap ∘ₗ
        f.toAlgHom.toLinearMap ∘ₗ (opLinearEquiv G).symm.toLinearMap)
      (by simp) (map_mul_aux G H f) x = op H (f (unop G x)) := by
  exact (AlgHom.ofLinearMap_apply _ _ _ x).trans (by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      opLinearEquiv_apply, opLinearEquiv_symm_apply, AlgHom.toLinearMap_apply,
      GradedAlgHom.coe_toAlgHom])

/-- A graded algebra homomorphism induces a homomorphism of Koszul-signed opposites. -/
noncomputable def map (f : G.piece →ₐᵍ[R] H.piece) :
    (grading G).piece →ₐᵍ[R] (grading H).piece where
  toAlgHom := AlgHom.ofLinearMap
    ((opLinearEquiv H).toLinearMap ∘ₗ
      f.toAlgHom.toLinearMap ∘ₗ (opLinearEquiv G).symm.toLinearMap)
    (by simp) (map_mul_aux G H f)
  map_mem hx := (mem_piece_iff H _ _).2 <| by
    exact (congrArg (fun y => unop H y ∈ H.piece _) (map_algHom_apply G H f _)).mpr
      (by simpa only [unop_op] using Graded.map_mem f ((mem_piece_iff G _ _).1 hx))

/-- On underlying elements, the induced map is the original homomorphism. -/
theorem map_apply (f : G.piece →ₐᵍ[R] H.piece) (x : GradedOpposite G) :
    map G H f x = op H (f (unop G x)) := by
  simpa only [map, GradedAlgHom.coe_mk] using map_algHom_apply G H f x

/-- The induced opposite map sends `op a` to `op (f a)`. -/
@[simp]
theorem map_op (f : G.piece →ₐᵍ[R] H.piece) (a : A) :
    map G H f (op G a) = op H (f a) := by
  rw [map_apply, unop_op]

/-- Applying `unop` after the induced opposite map recovers the original map on `unop x`. -/
@[simp]
theorem unop_map (f : G.piece →ₐᵍ[R] H.piece) (x : GradedOpposite G) :
    unop H (map G H f x) = f (unop G x) := by
  rw [map_apply, unop_op]

/-- Taking the signed opposite preserves identity homomorphisms. -/
@[simp]
theorem map_id : map G G (GradedAlgHom.id R G.piece) =
    GradedAlgHom.id R (grading G).piece := by
  ext x
  simp [map_apply]

/-- Taking the signed opposite preserves composition. -/
@[simp]
theorem map_comp (g : H.piece →ₐᵍ[R] K.piece) (f : G.piece →ₐᵍ[R] H.piece) :
    map G K (g.comp f) = (map H K g).comp (map G H f) := by
  ext x
  simp [map_apply]

/-- A homomorphism is determined by its map on signed opposites. -/
theorem map_injective : Function.Injective (map G H) := by
  intro f g h
  apply GradedAlgHom.ext
  intro a
  have := congrArg (fun k => unop H (k (op G a))) h
  simpa using this

end Maps

end Unital

section Differential

variable [NonUnitalRing A] [Module R A]

/-! ### Differentials on the graded opposite

A linear endomorphism `d` of `A` induces one on the graded opposite, unchanged on underlying
elements.  If `d` raises degree by one and satisfies the graded Leibniz rule on homogeneous left
factors, so does the induced map, with respect to the Koszul-signed product.  Only these two laws
are used, so the transport serves differential graded algebras and curved differential graded
algebras alike; the square-zero and curvature laws are added by their respective theories. -/

variable (G : InternalGrading R A ℤ)

/-- The differential on the graded opposite, unchanged on underlying elements. -/
noncomputable def differential (d : A →ₗ[R] A) :
    GradedOpposite G →ₗ[R] GradedOpposite G :=
  (opLinearEquiv G).conj d

/-- The opposite differential acts by the original differential on underlying elements. -/
@[simp]
theorem differential_op (d : A →ₗ[R] A) (a : A) :
    differential G d (op G a) = op G (d a) := by
  rw [differential, LinearEquiv.conj_apply_apply]
  simp

/-- Returning the opposite differential to the original algebra gives the original
differential. -/
@[simp]
theorem differential_unop (d : A →ₗ[R] A) (a : GradedOpposite G) :
    unop G (differential G d a) = d (unop G a) := by
  have h := differential_op G d (unop G a)
  rw [op_unop G a] at h
  exact (congrArg (unop G) h).trans (unop_op G _)

/-- If `d` raises degree by one, so does the opposite differential. -/
theorem differential_map_mem {d : A →ₗ[R] A}
    (hd : ∀ {p : ℤ} {a : A}, a ∈ G.piece p → d a ∈ G.piece (p + 1))
    {p : ℤ} {x : GradedOpposite G} (hx : x ∈ (grading G).piece p) :
    differential G d x ∈ (grading G).piece (p + 1) := by
  rw [← op_unop G x, differential_op, op_mem_piece_iff]
  exact hd ((mem_piece_iff G p x).1 hx)

variable [SetLike.GradedMul G.piece] {d : A →ₗ[R] A}

private theorem differential_leibniz_of_mem
    (hl : ∀ {p : ℤ} {a : A}, a ∈ G.piece p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b))
    (hd : ∀ {p : ℤ} {a : A}, a ∈ G.piece p → d a ∈ G.piece (p + 1))
    {p q : ℤ} {a b : A} (ha : a ∈ G.piece p) (hb : b ∈ G.piece q) :
    differential G d (op G a * op G b) =
      differential G d (op G a) * op G b +
        p.negOnePow • (op G a * differential G d (op G b)) := by
  rw [op_mul G ha hb]
  simp only [Units.smul_def, map_zsmul]
  rw [differential_op, hl hb a, op_add]
  have hop :
      op G ((q.negOnePow : ℤ) • (b * d a)) =
        (q.negOnePow : ℤ) • op G (b * d a) :=
    by simpa only [opLinearEquiv_apply] using
      map_zsmul (opLinearEquiv G) q.negOnePow (b * d a)
  rw [Units.smul_def, hop]
  rw [
    differential_op, differential_op, op_mul G (hd ha) hb,
    op_mul G ha (hd hb)]
  simp only [Units.smul_def]
  simp only [smul_add, smul_smul, add_comm]
  have hfirstUnits :
      (p * q).negOnePow * q.negOnePow = ((p + 1) * q).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  have hsecondUnits :
      (p * q).negOnePow = p.negOnePow * (p * (q + 1)).negOnePow := by
    rw [← Int.negOnePow_add]
    apply (Int.negOnePow_eq_iff _ _).2
    use -p
    ring
  have hfirst := congrArg Units.val hfirstUnits
  have hsecond := congrArg Units.val hsecondUnits
  simp only [Units.val_mul] at hfirst hsecond
  rw [hfirst, hsecond]

/-- **The Leibniz rule transports to the graded opposite.** If `d` raises degree by one and
satisfies the graded Leibniz rule on homogeneous left factors, then the opposite differential
satisfies the graded Leibniz rule on the Koszul-signed opposite. Only these two properties of `d`
are used, so the statement applies to differential graded and to curved differential graded
algebras alike. -/
theorem differential_leibniz
    (hd : ∀ {p : ℤ} {a : A}, a ∈ G.piece p → d a ∈ G.piece (p + 1))
    (hl : ∀ {p : ℤ} {a : A}, a ∈ G.piece p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b))
    {p : ℤ} {x : GradedOpposite G} (hx : x ∈ (grading G).piece p) (y : GradedOpposite G) :
    differential G d (x * y) =
      differential G d x * y + p.negOnePow • (x * differential G d y) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose (grading G).piece y, Finset.mul_sum, map_sum]
  conv_rhs =>
    rw [← DirectSum.sum_support_decompose (grading G).piece y, Finset.mul_sum, map_sum,
      Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← op_unop G x, ← op_unop G (DirectSum.decompose (grading G).piece y q)]
  exact differential_leibniz_of_mem G hl hd ((mem_piece_iff G p x).1 hx)
    ((mem_piece_iff G q _).1 (SetLike.coe_mem _))

end Differential

end GradedOpposite

end TauCeti
