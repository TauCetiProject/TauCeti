/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.TensorProduct.Basic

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
* `TauCeti.InnerBimodule.semilinearMap`: functoriality in the algebra and the ground ring.
* `TauCeti.InnerBimodule.map`: functoriality in the algebra, over a fixed ground ring.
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

@[simp]
theorem of_zero : (of 0 : InnerBimodule k A) = 0 := (rfl)

@[simp]
theorem of_add (x y : A ⊗[k] Aᵐᵒᵖ) : (of (x + y) : InnerBimodule k A) = of x + of y := (rfl)

/-- The enveloping algebra acts by left multiplication, which is the outer bimodule structure. -/
noncomputable instance instModuleEnveloping : Module (A ⊗[k] Aᵐᵒᵖ) (InnerBimodule k A) :=
  fast_instance% (equiv k A).addEquiv.module (A ⊗[k] Aᵐᵒᵖ)

/-- The base ring acts as on the enveloping algebra. -/
noncomputable instance instModuleBase : Module k (InnerBimodule k A) :=
  fast_instance% (equiv k A).addEquiv.module k

/-- The inner left action `c • (a ⊗ op b) = a ⊗ op (c * b)`, as a scalar multiplication. -/
noncomputable instance instSMulLeft : SMul A (InnerBimodule k A) where
  smul a x := of (x.toEnveloping * (1 ⊗ₜ op a))

/-- The inner right action `op d • (a ⊗ op b) = (a * d) ⊗ op b`, as a scalar multiplication. -/
noncomputable instance instSMulRight : SMul Aᵐᵒᵖ (InnerBimodule k A) where
  smul a x := of (x.toEnveloping * (a.unop ⊗ₜ 1))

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

@[simp]
theorem of_mul (e x : A ⊗[k] Aᵐᵒᵖ) : (of (e * x) : InnerBimodule k A) = e • of x := (rfl)

@[simp]
theorem of_smul_base (c : k) (x : A ⊗[k] Aᵐᵒᵖ) :
    (of (c • x) : InnerBimodule k A) = c • of x := (rfl)

/-- The inner left action `c • (a ⊗ op b) = a ⊗ op (c * b)`. -/
noncomputable instance instModuleLeft : Module A (InnerBimodule k A) where
  mul_smul _ _ _ := InnerBimodule.ext <| by simp [mul_assoc]
  one_smul _ := InnerBimodule.ext <| by simp [← Algebra.TensorProduct.one_def]
  smul_zero _ := InnerBimodule.ext <| by simp
  zero_smul _ := InnerBimodule.ext <| by simp
  smul_add _ _ _ := InnerBimodule.ext <| by simp [add_mul]
  add_smul _ _ _ := InnerBimodule.ext <| by simp [TensorProduct.tmul_add, mul_add]

/-- The inner right action `op d • (a ⊗ op b) = (a * d) ⊗ op b`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (InnerBimodule k A) where
  mul_smul _ _ _ := InnerBimodule.ext <| by simp [mul_assoc]
  one_smul _ := InnerBimodule.ext <| by simp [← Algebra.TensorProduct.one_def]
  smul_zero _ := InnerBimodule.ext <| by simp
  zero_smul _ := InnerBimodule.ext <| by simp
  smul_add _ _ _ := InnerBimodule.ext <| by simp [add_mul]
  add_smul _ _ _ := InnerBimodule.ext <| by simp [TensorProduct.add_tmul, mul_add]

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
  (equiv k A).addEquiv.linearEquiv (A ⊗[k] Aᵐᵒᵖ)

@[simp]
theorem linearEquiv_apply (x : InnerBimodule k A) : linearEquiv k A x = x.toEnveloping := (rfl)

@[simp]
theorem linearEquiv_symm_apply (e : A ⊗[k] Aᵐᵒᵖ) : (linearEquiv k A).symm e = of e := (rfl)

section SemilinearMap

variable {k' A' : Type*} [CommSemiring k'] [Semiring A'] [Algebra k' A'] (σ : k →+* k')
  (φ : A →+* A') (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ)
  (e : A ⊗[k] Aᵐᵒᵖ →+* A' ⊗[k'] A'ᵐᵒᵖ) (he : ∀ a b, e (a ⊗ₜ op b) = φ a ⊗ₜ op (φ b))

/-- The map `m ↦ e(m)` of enveloping algebras, for `e` given by `a ⊗ op b ↦ φ a ⊗ op (φ b)`, as a
map of the inner bimodules, semilinear over the homomorphism `σ` of the ground rings. It is linear
over `φ` for the inner actions (`TauCeti.InnerBimodule.semilinearMap_smul_left`,
`TauCeti.InnerBimodule.semilinearMap_smul_right`) and over `e` for the outer one
(`TauCeti.InnerBimodule.semilinearMap_smul_enveloping`). -/
noncomputable def semilinearMap : InnerBimodule k A →ₛₗ[σ] InnerBimodule k' A' where
  toFun x := of (e x.toEnveloping)
  map_add' _ _ := InnerBimodule.ext (by simp only [toEnveloping_add, map_add])
  map_smul' c x := InnerBimodule.ext <| by
    have h := (e.toSemilinearMapOfAlgebra
      (Algebra.TensorProduct.apply_algebraMap_of_tmul_one (φ := φ) (fun c ↦ congr($hφ c))
        fun a ↦ by simpa using he a 1)).map_smulₛₗ c x.toEnveloping
    simpa only [toEnveloping_smul_base, RingHom.toSemilinearMapOfAlgebra_apply] using h

@[simp]
theorem toEnveloping_semilinearMap (x : InnerBimodule k A) :
    (semilinearMap σ φ hφ e he x).toEnveloping = e x.toEnveloping := (rfl)

@[simp]
theorem semilinearMap_of (x : A ⊗[k] Aᵐᵒᵖ) : semilinearMap σ φ hφ e he (of x) = of (e x) := (rfl)

/-- The semilinear map intertwines the inner left actions. -/
@[simp]
theorem semilinearMap_smul_left (a : A) (x : InnerBimodule k A) :
    semilinearMap σ φ hφ e he (a • x) = φ a • semilinearMap σ φ hφ e he x :=
  InnerBimodule.ext (by simp [he])

/-- The semilinear map intertwines the inner right actions. -/
@[simp]
theorem semilinearMap_smul_right (a : A) (x : InnerBimodule k A) :
    semilinearMap σ φ hφ e he (op a • x) = op (φ a) • semilinearMap σ φ hφ e he x :=
  InnerBimodule.ext <| by
    have h : e (a ⊗ₜ 1) = φ a ⊗ₜ 1 := by rw [← op_one, he, map_one, op_one]
    simp [h]

/-- The semilinear map intertwines the actions of the enveloping algebras. -/
@[simp]
theorem semilinearMap_smul_enveloping (y : A ⊗[k] Aᵐᵒᵖ) (x : InnerBimodule k A) :
    semilinearMap σ φ hφ e he (y • x) = e y • semilinearMap σ φ hφ e he x :=
  InnerBimodule.ext (by simp)

/-- The identities of `k`, `A` and the enveloping algebra induce the identity. -/
@[simp]
theorem semilinearMap_id (h : (RingHom.id A).comp (algebraMap k A) =
      (algebraMap k A).comp (RingHom.id k))
    (he : ∀ a b : A, RingHom.id (A ⊗[k] Aᵐᵒᵖ) (a ⊗ₜ op b) =
      RingHom.id A a ⊗ₜ op (RingHom.id A b)) :
    semilinearMap (RingHom.id k) (RingHom.id A) h (RingHom.id (A ⊗[k] Aᵐᵒᵖ)) he = LinearMap.id :=
  LinearMap.ext fun x ↦ InnerBimodule.ext <| by simp

/-- The semilinear maps compose. -/
theorem semilinearMap_comp {k'' A'' : Type*} [CommSemiring k''] [Semiring A''] [Algebra k'' A'']
    (σ' : k' →+* k'') (φ' : A' →+* A'')
    (hφ' : φ'.comp (algebraMap k' A') = (algebraMap k'' A'').comp σ')
    (e' : A' ⊗[k'] A'ᵐᵒᵖ →+* A'' ⊗[k''] A''ᵐᵒᵖ) (he' : ∀ a b, e' (a ⊗ₜ op b) = φ' a ⊗ₜ op (φ' b))
    {σ'' : k →+* k''} [RingHomCompTriple σ σ' σ'']
    (hφ'' : (φ'.comp φ).comp (algebraMap k A) = (algebraMap k'' A'').comp σ'')
    {e'' : A ⊗[k] Aᵐᵒᵖ →+* A'' ⊗[k''] A''ᵐᵒᵖ} [RingHomCompTriple e e' e'']
    (he'' : ∀ a b, e'' (a ⊗ₜ op b) = φ'.comp φ a ⊗ₜ op (φ'.comp φ b)) :
    semilinearMap σ'' (φ'.comp φ) hφ'' e'' he'' =
      (semilinearMap σ' φ' hφ' e' he').comp (semilinearMap σ φ hφ e he) :=
  LinearMap.ext fun x ↦ InnerBimodule.ext <| by simp [RingHomCompTriple.comp_apply]

end SemilinearMap

section Map

variable {B : Type*} [Semiring B] [Algebra k B] (φ : A →ₐ[k] B)

/-- The map `a ⊗ op b ↦ φ a ⊗ op (φ b)` of enveloping algebras, for the inner bimodule
structures. It is linear over `φ` for the inner actions
(`TauCeti.InnerBimodule.map_smul_left`, `TauCeti.InnerBimodule.map_smul_right`) and over
`φ ⊗ φ.op` for the outer one (`TauCeti.InnerBimodule.map_smul_enveloping`). It is the case
`σ = RingHom.id k` of `TauCeti.InnerBimodule.semilinearMap`. -/
noncomputable def map : InnerBimodule k A →ₗ[k] InnerBimodule k B :=
  semilinearMap (RingHom.id k) (φ : A →+* B) φ.comp_algebraMap
    (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ) (by simp)

/-- Over the identity of the ground ring, the semilinear map is `TauCeti.InnerBimodule.map`. -/
theorem semilinearMap_id_eq_map
    (h : (φ : A →+* B).comp (algebraMap k A) = (algebraMap k B).comp (RingHom.id k))
    (he : ∀ a b, (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ) (a ⊗ₜ op b) =
      (φ : A →+* B) a ⊗ₜ op ((φ : A →+* B) b)) :
    semilinearMap (RingHom.id k) (φ : A →+* B) h
      (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ) he = map φ :=
  (rfl)

@[simp]
theorem toEnveloping_map (x : InnerBimodule k A) :
    (map φ x).toEnveloping = Algebra.TensorProduct.map φ φ.op x.toEnveloping := (rfl)

/-- The map on pure tensors. -/
@[simp]
theorem map_of_tmul (a b : A) :
    map φ (of (a ⊗ₜ op b)) = of (φ a ⊗ₜ op (φ b)) :=
  InnerBimodule.ext (by simp)

/-- The identity of `A` induces the identity. -/
@[simp]
theorem map_id : map (AlgHom.id k A) = LinearMap.id :=
  LinearMap.ext fun x ↦ InnerBimodule.ext <| by
    have : (AlgHom.id k A).op = AlgHom.id k Aᵐᵒᵖ := rfl
    simp [this]

/-- The maps induced by algebra homomorphisms compose. -/
theorem map_comp {C : Type*} [Semiring C] [Algebra k C] (ψ : B →ₐ[k] C) :
    map (ψ.comp φ) = map ψ ∘ₗ map φ :=
  haveI : RingHomCompTriple (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ)
      (Algebra.TensorProduct.map ψ ψ.op : B ⊗[k] Bᵐᵒᵖ →+* C ⊗[k] Cᵐᵒᵖ)
      (Algebra.TensorProduct.map (ψ.comp φ) (ψ.comp φ).op : A ⊗[k] Aᵐᵒᵖ →+* C ⊗[k] Cᵐᵒᵖ) :=
    ⟨congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp ψ φ ψ.op φ.op).symm⟩
  semilinearMap_comp _ _ _ _ _ _ _ _ _ _ _ _

/-- The map intertwines the inner left actions. -/
@[simp]
theorem map_smul_left (a : A) (x : InnerBimodule k A) : map φ (a • x) = φ a • map φ x :=
  semilinearMap_smul_left _ _ _ _ _ a x

/-- The map intertwines the inner right actions. -/
@[simp]
theorem map_smul_right (a : A) (x : InnerBimodule k A) :
    map φ (op a • x) = op (φ a) • map φ x :=
  semilinearMap_smul_right _ _ _ _ _ a x

/-- The map intertwines the actions of the enveloping algebras. -/
@[simp]
theorem map_smul_enveloping (e : A ⊗[k] Aᵐᵒᵖ) (x : InnerBimodule k A) :
    map φ (e • x) = Algebra.TensorProduct.map φ φ.op e • map φ x :=
  semilinearMap_smul_enveloping _ _ _ _ _ e x

end Map

end Semiring

/-- The additive group structure of the enveloping algebra. -/
noncomputable instance instAddCommGroup (k A : Type*) [CommRing k] [Ring A] [Algebra k A] :
    AddCommGroup (InnerBimodule k A) :=
  fast_instance% (equiv k A).addCommGroup

section Ring

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

@[simp]
theorem toEnveloping_neg (x : InnerBimodule k A) : (-x).toEnveloping = -x.toEnveloping := (rfl)

@[simp]
theorem toEnveloping_sub (x y : InnerBimodule k A) :
    (x - y).toEnveloping = x.toEnveloping - y.toEnveloping := (rfl)

@[simp]
theorem of_neg (x : A ⊗[k] Aᵐᵒᵖ) : (of (-x) : InnerBimodule k A) = -of x := (rfl)

@[simp]
theorem of_sub (x y : A ⊗[k] Aᵐᵒᵖ) : (of (x - y) : InnerBimodule k A) = of x - of y := (rfl)

end Ring

section CommRing

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Over a commutative algebra the inner actions are outer actions, and the difference of the inner
right and left actions of `x` is the outer action of `x ⊗ 1 - 1 ⊗ op x`. -/
theorem op_smul_sub_smul (x : A) (m : InnerBimodule k A) :
    op x • m - x • m = (x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op x) • m :=
  InnerBimodule.ext <| by simp [sub_mul, mul_comm m.toEnveloping]

end CommRing

end InnerBimodule

end TauCeti
