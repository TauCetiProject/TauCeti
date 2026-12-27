/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic

/-!
# Commutative algebra structures on a fixed module

A commutative unital algebra structure on a fixed `A`-module `P` is a bilinear multiplication
together with a unit. These structures are the points of the moduli of algebra structures on `P`,
and the module automorphisms of `P` act on them. This file identifies the isomorphisms between two
such algebras with the module isomorphisms that carry one structure to the other. So the
isomorphism classes of algebras on `P` are the orbits of the action, and the étale structures are
a union of orbits.

## Main definitions

* `TauCeti.AlgebraStructureModuli.Law`: a commutative unital `A`-algebra structure on `P`.
* `TauCeti.AlgebraStructureModuli.Law.Carrier`: the commutative `A`-algebra that a law defines,
  with the linear equivalence `Law.toCarrier` from `P`.
* `TauCeti.AlgebraStructureModuli.Law.ofAlgebra`: the law of a commutative `A`-algebra.
* `TauCeti.AlgebraStructureModuli.Law.changeBasis`: transport of a law along a linear equivalence.
  It gives the action of `P ≃ₗ[A] P` on the laws on `P`.
* `TauCeti.AlgebraStructureModuli.Law.algEquivEquiv`: algebra isomorphisms are the linear
  equivalences that carry one law to the other.
* `TauCeti.AlgebraStructureModuli.Law.IsEtale`: the algebra of the law is étale over `A`.

## Main results

* `TauCeti.AlgebraStructureModuli.Law.mem_orbit_iff_nonempty_algEquiv`: two laws on `P` are in one
  orbit exactly when their algebras are isomorphic.
* `TauCeti.AlgebraStructureModuli.Law.isEtale_changeBasis_iff`: transport along a linear
  equivalence preserves and reflects étale laws.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, Section 5.4, 5.4.45 to 5.4.53.
-/

public section

universe u v w x

namespace TauCeti.AlgebraStructureModuli

/-- A commutative unital `A`-algebra structure on the `A`-module `P`: a bilinear multiplication and
a unit. -/
structure Law (A : Type u) (P : Type v) [CommSemiring A] [AddCommMonoid P] [Module A P] where
  /-- The multiplication. -/
  mul : P →ₗ[A] P →ₗ[A] P
  /-- The unit. -/
  one : P
  /-- The multiplication is associative. -/
  mul_assoc (x y z : P) : mul (mul x y) z = mul x (mul y z)
  /-- The multiplication is commutative. -/
  mul_comm (x y : P) : mul x y = mul y x
  /-- The unit is neutral. -/
  one_mul (x : P) : mul one x = x

namespace Law

attribute [simp] one_mul

section CommSemiring

variable {A : Type u} {P : Type v} {Q : Type w} {R : Type x} [CommSemiring A]
  [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q] [AddCommMonoid R] [Module A R]

/-- The unit of a law is neutral on the right. -/
@[simp]
protected theorem mul_one (L : Law A P) (x : P) : L.mul x L.one = x := by
  rw [L.mul_comm, L.one_mul]

/-- A law is determined by its multiplication. -/
@[ext]
theorem ext {L L' : Law A P} (h : L.mul = L'.mul) : L = L' := by
  have h1 : L.one = L'.one := by rw [← L.mul_one L'.one, L.mul_comm, h, L'.mul_one]
  cases L
  cases L'
  cases h
  cases h1
  rfl

/-! ### The algebra of a law -/

/-- The commutative `A`-algebra defined by a law on `P`. It is a copy of `P`, as a structure,
so that the algebras of different laws are different types. Use `Law.toCarrier` to pass from `P`
to it. -/
structure Carrier (L : Law A P) where
  /-- The element of the algebra given by an element of `P`. -/
  ofModule ::
  /-- The element of `P` underlying an element of the algebra. -/
  toModule : P

/-- The product and the unit are those of the law, and the sum is that of `P`. -/
instance (L : Law A P) : CommSemiring L.Carrier where
  add x y := ⟨x.toModule + y.toModule⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.toModule⟩
  mul x y := ⟨L.mul x.toModule y.toModule⟩
  one := ⟨L.one⟩
  add_assoc _ _ _ := congrArg Carrier.ofModule (add_assoc _ _ _)
  zero_add _ := congrArg Carrier.ofModule (zero_add _)
  add_zero _ := congrArg Carrier.ofModule (add_zero _)
  add_comm _ _ := congrArg Carrier.ofModule (add_comm _ _)
  nsmul_zero _ := congrArg Carrier.ofModule (zero_nsmul _)
  nsmul_succ _ _ := congrArg Carrier.ofModule (succ_nsmul _ _)
  mul_assoc _ _ _ := congrArg Carrier.ofModule (L.mul_assoc _ _ _)
  mul_comm _ _ := congrArg Carrier.ofModule (L.mul_comm _ _)
  one_mul _ := congrArg Carrier.ofModule (L.one_mul _)
  mul_one _ := congrArg Carrier.ofModule (L.mul_one _)
  left_distrib x _ _ := congrArg Carrier.ofModule (map_add (L.mul x.toModule) _ _)
  right_distrib _ _ _ := congrArg Carrier.ofModule (L.mul.map_add₂ _ _ _)
  zero_mul _ := congrArg Carrier.ofModule (L.mul.map_zero₂ _)
  mul_zero x := congrArg Carrier.ofModule (map_zero (L.mul x.toModule))

/-- The scalar multiplication is that of `P`. -/
instance (L : Law A P) : Algebra A L.Carrier :=
  letI : Module A L.Carrier :=
    { smul a x := ⟨a • x.toModule⟩
      one_smul _ := congrArg Carrier.ofModule (one_smul A _)
      mul_smul _ _ _ := congrArg Carrier.ofModule (mul_smul _ _ _)
      smul_zero _ := congrArg Carrier.ofModule (smul_zero _)
      smul_add _ _ _ := congrArg Carrier.ofModule (smul_add _ _ _)
      add_smul _ _ _ := congrArg Carrier.ofModule (add_smul _ _ _)
      zero_smul _ := congrArg Carrier.ofModule (zero_smul A _) }
  .ofModule (fun _ _ _ ↦ congrArg Carrier.ofModule (L.mul.map_smul₂ _ _ _))
    fun _ x _ ↦ congrArg Carrier.ofModule (map_smul (L.mul x.toModule) _ _)

/-- The copy map from `P`, as a linear equivalence onto the algebra of a law. -/
def toCarrier (L : Law A P) : P ≃ₗ[A] L.Carrier where
  toFun := Carrier.ofModule
  invFun := Carrier.toModule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The multiplication of the algebra of a law is the multiplication of the law. -/
@[simp]
theorem toCarrier_mul (L : Law A P) (x y : P) :
    L.toCarrier (L.mul x y) = L.toCarrier x * L.toCarrier y :=
  (rfl)

/-- The unit of the algebra of a law is the unit of the law. -/
@[simp]
theorem toCarrier_one (L : Law A P) : L.toCarrier L.one = 1 :=
  (rfl)

/-- The product in the algebra of a law, read in `P`. -/
@[simp]
theorem toCarrier_symm_mul (L : Law A P) (x y : L.Carrier) :
    L.toCarrier.symm (x * y) = L.mul (L.toCarrier.symm x) (L.toCarrier.symm y) :=
  (rfl)

/-- The unit of the algebra of a law, read in `P`. -/
@[simp]
theorem toCarrier_symm_one (L : Law A P) : L.toCarrier.symm 1 = L.one :=
  (rfl)

/-- The structure map of the algebra of a law sends `a` to `a` times the unit. -/
theorem algebraMap_carrier (L : Law A P) (a : A) :
    algebraMap A L.Carrier a = L.toCarrier (a • L.one) := by
  rw [map_smul, toCarrier_one, Algebra.algebraMap_eq_smul_one]

/-- The law of a commutative `A`-algebra. -/
def ofAlgebra (A : Type u) (B : Type v) [CommSemiring A] [CommSemiring B] [Algebra A B] :
    Law A B where
  mul := LinearMap.mul A B
  one := 1
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  one_mul := _root_.one_mul

/-- The multiplication of the law of an algebra. -/
@[simp]
theorem ofAlgebra_mul_apply {B : Type v} [CommSemiring B] [Algebra A B] (x y : B) :
    (ofAlgebra A B).mul x y = x * y :=
  (rfl)

/-- The unit of the law of an algebra. -/
@[simp]
theorem ofAlgebra_one {B : Type v} [CommSemiring B] [Algebra A B] : (ofAlgebra A B).one = 1 :=
  (rfl)

/-! ### Transport of laws -/

/-- Transport of a law along a linear equivalence `e`. The new unit is `e` of the old one, and the
new product of `x` and `y` is `e (μ (e⁻¹ x) (e⁻¹ y))`. -/
def changeBasis (L : Law A P) (e : P ≃ₗ[A] Q) : Law A Q where
  mul := (L.mul.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  one := e L.one
  mul_assoc x y z := by simp [L.mul_assoc]
  mul_comm x y := by simp [L.mul_comm (e.symm x)]
  one_mul x := by simp

/-- The unit of a transported law. -/
@[simp]
theorem changeBasis_one (L : Law A P) (e : P ≃ₗ[A] Q) : (L.changeBasis e).one = e L.one :=
  (rfl)

/-- The multiplication of a transported law. -/
@[simp]
theorem changeBasis_mul_apply (L : Law A P) (e : P ≃ₗ[A] Q) (x y : Q) :
    (L.changeBasis e).mul x y = e (L.mul (e.symm x) (e.symm y)) :=
  (rfl)

/-- Transport along the identity does not change a law. -/
@[simp]
theorem changeBasis_refl (L : Law A P) : L.changeBasis (.refl A P) = L := by
  ext
  simp

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem changeBasis_trans (L : Law A P) (e : P ≃ₗ[A] Q) (f : Q ≃ₗ[A] R) :
    L.changeBasis (e.trans f) = (L.changeBasis e).changeBasis f := by
  ext
  simp

/-- A linear equivalence carries `L` to `L'` exactly when it respects the multiplications. -/
theorem changeBasis_eq_iff {e : P ≃ₗ[A] Q} {L : Law A P} {L' : Law A Q} :
    L.changeBasis e = L' ↔ ∀ x y, e (L.mul x y) = L'.mul (e x) (e y) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x y
    simp
  · ext x y
    simp [h]

/-- The module automorphisms of `P` act on the laws on `P` by transport. -/
instance : MulAction (P ≃ₗ[A] P) (Law A P) where
  smul e L := L.changeBasis e
  one_smul := changeBasis_refl
  mul_smul e f L := L.changeBasis_trans f e

/-- The action of a module automorphism is the transport of laws. -/
theorem smul_def (L : Law A P) (e : P ≃ₗ[A] P) : e • L = L.changeBasis e :=
  (rfl)

/-- The unit of `e • L` is the image of the unit of `L`. -/
@[simp]
theorem smul_one (L : Law A P) (e : P ≃ₗ[A] P) : (e • L).one = e L.one := by
  rw [smul_def, changeBasis_one]

/-- The multiplication of `e • L`. -/
@[simp]
theorem smul_mul_apply (L : Law A P) (e : P ≃ₗ[A] P) (x y : P) :
    (e • L).mul x y = e (L.mul (e.symm x) (e.symm y)) := by
  rw [smul_def, changeBasis_mul_apply]

/-- A linear equivalence that carries `L` to `L'` is an isomorphism of their algebras. -/
def algEquivOfChangeBasisEq (L : Law A P) {L' : Law A Q} (e : P ≃ₗ[A] Q)
    (he : L.changeBasis e = L') : L.Carrier ≃ₐ[A] L'.Carrier :=
  .ofLinearEquiv (L.toCarrier.symm.trans (e.trans L'.toCarrier))
    fun x y ↦ by simp [changeBasis_eq_iff.mp he]

/-- The algebra isomorphism of a linear equivalence that carries `L` to `L'`, on elements. -/
@[simp]
theorem algEquivOfChangeBasisEq_toCarrier (L : Law A P) {L' : Law A Q} (e : P ≃ₗ[A] Q)
    (he : L.changeBasis e = L') (x : P) :
    L.algEquivOfChangeBasisEq e he (L.toCarrier x) = L'.toCarrier (e x) :=
  (rfl)

/-- **Isomorphisms of algebras are the linear equivalences that carry one law to the other.** -/
def algEquivEquiv (L : Law A P) (L' : Law A Q) :
    (L.Carrier ≃ₐ[A] L'.Carrier) ≃ {e : P ≃ₗ[A] Q // L.changeBasis e = L'} where
  toFun f := ⟨L.toCarrier.trans (f.toLinearEquiv.trans L'.toCarrier.symm),
    changeBasis_eq_iff.mpr fun x y ↦ L'.toCarrier.injective (by simp)⟩
  invFun e := L.algEquivOfChangeBasisEq e.val e.property
  left_inv f := AlgEquiv.ext <| L.toCarrier.surjective.forall.mpr fun x ↦ by simp
  right_inv e := by ext; simp

/-- The linear equivalence of an algebra isomorphism, on elements. -/
@[simp]
theorem algEquivEquiv_apply_coe_apply (L : Law A P) (L' : Law A Q) (f : L.Carrier ≃ₐ[A] L'.Carrier)
    (x : P) : (algEquivEquiv L L' f).val x = L'.toCarrier.symm (f (L.toCarrier x)) :=
  (rfl)

/-- The inverse of `algEquivEquiv` is `algEquivOfChangeBasisEq`. -/
@[simp]
theorem algEquivEquiv_symm_apply (L : Law A P) (L' : Law A Q)
    (e : {e : P ≃ₗ[A] Q // L.changeBasis e = L'}) :
    (algEquivEquiv L L').symm e = L.algEquivOfChangeBasisEq e.val e.property :=
  (rfl)

/-- The algebra of the law of `B` is `B`. -/
def ofAlgebraEquiv (A : Type u) (B : Type v) [CommSemiring A] [CommSemiring B] [Algebra A B] :
    (ofAlgebra A B).Carrier ≃ₐ[A] B :=
  .ofLinearEquiv (ofAlgebra A B).toCarrier.symm (by simp)

/-- `ofAlgebraEquiv` is the inverse of `toCarrier`. -/
@[simp]
theorem ofAlgebraEquiv_toCarrier {B : Type v} [CommSemiring B] [Algebra A B] (x : B) :
    ofAlgebraEquiv A B ((ofAlgebra A B).toCarrier x) = x :=
  (rfl)

/-- **Orbits are isomorphism classes**: two laws on `P` are in one orbit of the module
automorphisms of `P` exactly when their algebras are isomorphic. -/
theorem mem_orbit_iff_nonempty_algEquiv {L L' : Law A P} :
    L' ∈ MulAction.orbit (P ≃ₗ[A] P) L ↔ Nonempty (L.Carrier ≃ₐ[A] L'.Carrier) := by
  simp only [MulAction.mem_orbit_iff, smul_def, (algEquivEquiv L L').nonempty_congr,
    nonempty_subtype]

end CommSemiring

section AddCommGroup

variable {A : Type u} {P : Type v} [CommSemiring A] [AddCommGroup P] [Module A P]

/-- The algebra of a law on an additive group is a commutative ring. -/
instance (L : Law A P) : CommRing L.Carrier :=
  { (inferInstance : CommSemiring L.Carrier) with
    neg x := ⟨-x.toModule⟩
    sub x y := ⟨x.toModule - y.toModule⟩
    zsmul n x := ⟨n • x.toModule⟩
    sub_eq_add_neg _ _ := congrArg Carrier.ofModule (sub_eq_add_neg _ _)
    zsmul_zero' _ := congrArg Carrier.ofModule (zero_zsmul _)
    zsmul_succ' _ _ := congrArg Carrier.ofModule (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' _ _ := congrArg Carrier.ofModule (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel _ := congrArg Carrier.ofModule (neg_add_cancel _) }

end AddCommGroup

/-! ### Étale laws -/

section CommRing

variable {A : Type u} {P : Type v} {Q : Type w} [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup Q] [Module A Q]

/-- A law is étale if its algebra is étale over `A`. -/
def IsEtale (L : Law A P) : Prop := Algebra.Etale A L.Carrier

/-- A law is étale exactly when its algebra is étale. -/
theorem isEtale_iff (L : Law A P) : L.IsEtale ↔ Algebra.Etale A L.Carrier := Iff.rfl

/-- If the algebra of a law is isomorphic to `B`, then the law is étale exactly when `B` is. -/
theorem isEtale_congr (L : Law A P) {B : Type w} [CommRing B] [Algebra A B]
    (e : L.Carrier ≃ₐ[A] B) : L.IsEtale ↔ Algebra.Etale A B :=
  ⟨fun h ↦ have := L.isEtale_iff.mp h; .of_equiv e, fun _ ↦ L.isEtale_iff.mpr (.of_equiv e.symm)⟩

/-- The law of an algebra is étale exactly when the algebra is étale. -/
@[simp]
theorem isEtale_ofAlgebra_iff {B : Type v} [CommRing B] [Algebra A B] :
    (ofAlgebra A B).IsEtale ↔ Algebra.Etale A B :=
  (ofAlgebra A B).isEtale_congr (ofAlgebraEquiv A B)

/-- Transport along a linear equivalence preserves and reflects étale laws. -/
@[simp]
theorem isEtale_changeBasis_iff (L : Law A P) (e : P ≃ₗ[A] Q) :
    (L.changeBasis e).IsEtale ↔ L.IsEtale :=
  (L.isEtale_congr (L.algEquivOfChangeBasisEq e rfl)).symm

/-- The action of the module automorphisms preserves and reflects étale laws. -/
@[simp]
theorem isEtale_smul_iff (L : Law A P) (e : P ≃ₗ[A] P) : (e • L).IsEtale ↔ L.IsEtale :=
  L.isEtale_changeBasis_iff e

end CommRing

end Law

end TauCeti.AlgebraStructureModuli
