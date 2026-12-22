/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Module.TransferInstance

/-!
# The enveloping algebra with its inner bimodule structure

Let `A` be an algebra over a commutative semiring `k`, with enveloping algebra
`Aᵉ = A ⊗[k] Aᵐᵒᵖ`. The space `A ⊗ A` carries two commuting `A`-bimodule structures: the outer one,
`c (a ⊗ b) d = c a ⊗ b d`, and the inner one, `c (a ⊗ b) d = a d ⊗ c b`. Writing the second factor
in `Aᵐᵒᵖ`, the outer structure is left multiplication in `Aᵉ`, and the inner one is right
multiplication by `d ⊗ op c`.

`TauCeti.InnerBimodule k A` is a copy of `Aᵉ` in which the actions of `A` and `Aᵐᵒᵖ` are the inner
bimodule structure, and `Aᵉ` acts by left multiplication. It is a structure and not a reducible
synonym, since `A` already acts on `A ⊗[k] Aᵐᵒᵖ` by multiplication on the first factor. The
Hochschild chains of `A` with coefficients in `InnerBimodule k A` are the two-sided bar complex of
`A`, on which `Aᵉ` acts through the outer structure.

For `A = k` the inner left action and the action of the base ring are two `k`-module structures on
`InnerBimodule k k`. They are equal, but not definitionally, so statements about the base ring
should be made for an algebra `A` and specialised.

## Main definitions

* `TauCeti.InnerBimodule`: the enveloping algebra with the inner bimodule structure.
* `TauCeti.InnerBimodule.linearEquiv`: it is free of rank one over the enveloping algebra.
* `TauCeti.InnerBimodule.map`: functoriality in the algebra.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

/-- The enveloping algebra `A ⊗[k] Aᵐᵒᵖ` of a `k`-algebra `A` with the inner `A`-bimodule structure
`c • (a ⊗ op b) = a ⊗ op (c * b)` and `op d • (a ⊗ op b) = (a * d) ⊗ op b`. The enveloping algebra
acts on it by left multiplication, commuting with the bimodule structure. -/
@[ext]
structure InnerBimodule (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] where
  /-- An element of the enveloping algebra, as an element of `InnerBimodule k A`. -/
  of ::
  /-- The underlying element of the enveloping algebra. -/
  toEnveloping : A ⊗[k] Aᵐᵒᵖ

namespace InnerBimodule

section Semiring

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- `InnerBimodule k A` is a copy of the enveloping algebra. -/
-- Exposed because the additive structure of `InnerBimodule k A` is transported along it.
@[expose, simps]
def equiv : InnerBimodule k A ≃ A ⊗[k] Aᵐᵒᵖ where
  toFun := toEnveloping
  invFun := of

/-- The additive structure of the enveloping algebra. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (InnerBimodule k A) :=
  (equiv k A).addCommMonoid

variable {k A}

@[simp]
theorem toEnveloping_zero : (0 : InnerBimodule k A).toEnveloping = 0 := (rfl)

@[simp]
theorem toEnveloping_add (x y : InnerBimodule k A) :
    (x + y).toEnveloping = x.toEnveloping + y.toEnveloping := (rfl)

/-- The enveloping algebra acts by left multiplication, which is the outer bimodule structure. -/
noncomputable instance instModuleEnveloping : Module (A ⊗[k] Aᵐᵒᵖ) (InnerBimodule k A) where
  smul e x := of (e * x.toEnveloping)
  mul_smul _ _ _ := InnerBimodule.ext (mul_assoc _ _ _)
  one_smul _ := InnerBimodule.ext (one_mul _)
  smul_zero _ := InnerBimodule.ext (mul_zero _)
  zero_smul _ := InnerBimodule.ext (zero_mul _)
  smul_add _ _ _ := InnerBimodule.ext (mul_add _ _ _)
  add_smul _ _ _ := InnerBimodule.ext (add_mul _ _ _)

/-- The base ring acts as on the enveloping algebra. -/
noncomputable instance instModuleBase : Module k (InnerBimodule k A) where
  smul c x := of (c • x.toEnveloping)
  mul_smul _ _ _ := InnerBimodule.ext (mul_smul _ _ _)
  one_smul _ := InnerBimodule.ext (one_smul _ _)
  smul_zero _ := InnerBimodule.ext (smul_zero _)
  zero_smul _ := InnerBimodule.ext (zero_smul _ _)
  smul_add _ _ _ := InnerBimodule.ext (smul_add _ _ _)
  add_smul _ _ _ := InnerBimodule.ext (add_smul _ _ _)

/-- The inner left action `c • (a ⊗ op b) = a ⊗ op (c * b)`. -/
noncomputable instance instModuleLeft : Module A (InnerBimodule k A) where
  smul a x := of (x.toEnveloping * (1 ⊗ₜ op a))
  mul_smul _ _ x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = x.toEnveloping * _ * _
    simp [mul_assoc]
  one_smul x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = _
    rw [op_one, ← Algebra.TensorProduct.one_def, mul_one]
  smul_zero _ := InnerBimodule.ext (zero_mul _)
  zero_smul x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = _
    simp
  smul_add _ _ _ := InnerBimodule.ext (add_mul _ _ _)
  add_smul _ _ x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = x.toEnveloping * _ + x.toEnveloping * _
    rw [op_add, TensorProduct.tmul_add, mul_add]

/-- The inner right action `op d • (a ⊗ op b) = (a * d) ⊗ op b`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (InnerBimodule k A) where
  smul a x := of (x.toEnveloping * (a.unop ⊗ₜ 1))
  mul_smul _ _ x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = x.toEnveloping * _ * _
    simp [mul_assoc]
  one_smul x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = _
    rw [unop_one, ← Algebra.TensorProduct.one_def, mul_one]
  smul_zero _ := InnerBimodule.ext (zero_mul _)
  zero_smul x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = _
    simp
  smul_add _ _ _ := InnerBimodule.ext (add_mul _ _ _)
  add_smul _ _ x := InnerBimodule.ext <| by
    change x.toEnveloping * _ = x.toEnveloping * _ + x.toEnveloping * _
    rw [unop_add, TensorProduct.add_tmul, mul_add]

@[simp]
theorem toEnveloping_smul (e : A ⊗[k] Aᵐᵒᵖ) (x : InnerBimodule k A) :
    (e • x).toEnveloping = e * x.toEnveloping := (rfl)

@[simp]
theorem toEnveloping_smul_base (c : k) (x : InnerBimodule k A) :
    (c • x).toEnveloping = c • x.toEnveloping := (rfl)

@[simp]
theorem toEnveloping_smul_left (a : A) (x : InnerBimodule k A) :
    (a • x).toEnveloping = x.toEnveloping * (1 ⊗ₜ op a) := (rfl)

@[simp]
theorem toEnveloping_smul_right (a : Aᵐᵒᵖ) (x : InnerBimodule k A) :
    (a • x).toEnveloping = x.toEnveloping * (a.unop ⊗ₜ 1) := (rfl)

instance instIsScalarTowerLeft : IsScalarTower k A (InnerBimodule k A) where
  smul_assoc _ _ _ := InnerBimodule.ext <| by simp [mul_smul_comm]

instance instIsScalarTowerRight : IsScalarTower k Aᵐᵒᵖ (InnerBimodule k A) where
  smul_assoc _ _ _ := InnerBimodule.ext <| by simp [← TensorProduct.smul_tmul', mul_smul_comm]

instance instIsScalarTowerEnveloping :
    IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (InnerBimodule k A) where
  smul_assoc c e _ := InnerBimodule.ext (smul_mul_assoc c e _)

instance instSMulCommClassLeftRight : SMulCommClass A Aᵐᵒᵖ (InnerBimodule k A) where
  smul_comm _ _ _ := InnerBimodule.ext <| by simp [mul_assoc]

instance instSMulCommClassEnvelopingLeft :
    SMulCommClass (A ⊗[k] Aᵐᵒᵖ) A (InnerBimodule k A) where
  smul_comm _ _ _ := InnerBimodule.ext <| by simp [mul_assoc]

instance instSMulCommClassEnvelopingRight :
    SMulCommClass (A ⊗[k] Aᵐᵒᵖ) Aᵐᵒᵖ (InnerBimodule k A) where
  smul_comm _ _ _ := InnerBimodule.ext <| by simp [mul_assoc]

instance instSMulCommClassBaseEnveloping :
    SMulCommClass k (A ⊗[k] Aᵐᵒᵖ) (InnerBimodule k A) where
  smul_comm c e _ := InnerBimodule.ext (mul_smul_comm c e _).symm

/-- The outer action on pure tensors. -/
@[simp]
theorem tmul_smul_of_tmul (c d a b : A) :
    (c ⊗ₜ[k] op d) • (of (a ⊗ₜ op b) : InnerBimodule k A) = of ((c * a) ⊗ₜ op (b * d)) :=
  InnerBimodule.ext (by simp)

/-- The inner right action on pure tensors. -/
@[simp]
theorem op_smul_of_tmul (d a b : A) :
    op d • (of (a ⊗ₜ op b) : InnerBimodule k A) = of ((a * d) ⊗ₜ op b) :=
  InnerBimodule.ext (by simp)

/-- The inner left action on pure tensors. -/
@[simp]
theorem smul_of_tmul (c a b : A) :
    c • (of (a ⊗ₜ op b) : InnerBimodule k A) = of (a ⊗ₜ op (c * b)) :=
  InnerBimodule.ext (by simp)

variable (k A) in
/-- `InnerBimodule k A` is free of rank one over the enveloping algebra. -/
noncomputable def linearEquiv : InnerBimodule k A ≃ₗ[A ⊗[k] Aᵐᵒᵖ] A ⊗[k] Aᵐᵒᵖ :=
  { equiv k A with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : InnerBimodule k A) : linearEquiv k A x = x.toEnveloping := (rfl)

@[simp]
theorem linearEquiv_symm_apply (e : A ⊗[k] Aᵐᵒᵖ) : (linearEquiv k A).symm e = of e := (rfl)

section Map

variable {B : Type*} [Semiring B] [Algebra k B] (φ : A →ₐ[k] B)

/-- The map `a ⊗ op b ↦ φ a ⊗ op (φ b)` of enveloping algebras, for the inner bimodule
structures. It is linear over `φ` for the inner actions
(`TauCeti.InnerBimodule.map_smul_left`, `TauCeti.InnerBimodule.map_smul_right`) and over
`φ ⊗ φ.op` for the outer one (`TauCeti.InnerBimodule.map_smul_enveloping`). -/
noncomputable def map : InnerBimodule k A →ₗ[k] InnerBimodule k B where
  toFun x := of (Algebra.TensorProduct.map φ φ.op x.toEnveloping)
  map_add' _ _ := InnerBimodule.ext (map_add _ _ _)
  map_smul' _ _ := InnerBimodule.ext (map_smul _ _ _)

@[simp]
theorem toEnveloping_map (x : InnerBimodule k A) :
    (map φ x).toEnveloping = Algebra.TensorProduct.map φ φ.op x.toEnveloping := (rfl)

/-- The map on pure tensors. -/
@[simp]
theorem map_of_tmul (a b : A) :
    map φ (of (a ⊗ₜ op b)) = of (φ a ⊗ₜ op (φ b)) :=
  InnerBimodule.ext (by simp)

/-- The map intertwines the inner left actions. -/
theorem map_smul_left (a : A) (x : InnerBimodule k A) : map φ (a • x) = φ a • map φ x :=
  InnerBimodule.ext (by simp)

/-- The map intertwines the inner right actions. -/
theorem map_smul_right (a : A) (x : InnerBimodule k A) :
    map φ (op a • x) = op (φ a) • map φ x :=
  InnerBimodule.ext (by simp)

/-- The map intertwines the actions of the enveloping algebras. -/
theorem map_smul_enveloping (e : A ⊗[k] Aᵐᵒᵖ) (x : InnerBimodule k A) :
    map φ (e • x) = Algebra.TensorProduct.map φ φ.op e • map φ x :=
  InnerBimodule.ext (by simp)

end Map

end Semiring

/-- The additive group structure of the enveloping algebra. -/
noncomputable instance instAddCommGroup (k A : Type*) [CommRing k] [Ring A] [Algebra k A] :
    AddCommGroup (InnerBimodule k A) :=
  fast_instance% (equiv k A).addCommGroup

end InnerBimodule

end TauCeti
