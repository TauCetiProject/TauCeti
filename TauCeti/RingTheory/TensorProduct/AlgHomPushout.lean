/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.TensorProduct.Compatible
import TauCeti.RingTheory.TensorProduct.Pi

/-!
# The pushout of two algebra homomorphisms

For homomorphisms `f : B → A₁` and `g : B → A₂` of commutative `k`-algebras, `AlgHom.Pushout f g` is
the `k`-algebra `A₁ ⊗[B] A₂`, where `B` acts on `A₁` through `f` and on `A₂` through `g`. Mathlib's
tensor product takes these actions from instances. A ring `A` with two homomorphisms from `B`, such
as the ring of arrows of a groupoid, has no preferred one, and then the tensor product `A ⊗[B] A`
of the two different actions needs the homomorphisms as arguments.

## Main definitions

* `AlgHom.Pushout`: the pushout, with its maps `AlgHom.Pushout.inl` and `AlgHom.Pushout.inr`.
* `AlgHom.Pushout.lift`: the homomorphism that a compatible pair defines.
* `AlgHom.Pushout.piEquiv` identifies the pushout of `f : B →ₐ[k] A₁` along the constant functions
  `B →ₐ[k] (ι → B)` with `ι → A₁` for finite `ι`.

## Main results

* `AlgHom.Pushout.inl_mul_inr`: the pure tensors in terms of the two maps.
* `AlgHom.Pushout.hom_ext`: a homomorphism from the pushout is determined by its two restrictions.
* `AlgHom.Pushout.finite_inl`, `AlgHom.Pushout.finite_inr`: the first (second) map to the pushout
  is finite if the second (first) homomorphism is.
* `AlgHom.Pushout.inl_surjective`, `AlgHom.Pushout.inr_surjective`: the first (second) map to the
  pushout is surjective if the second (first) homomorphism is.
-/

public section

noncomputable section

open scoped TensorProduct

namespace AlgHom

variable {k B A₁ A₂ R S : Type*} [CommRing k] [CommRing B] [CommRing A₁] [CommRing A₂]
  [CommRing R] [CommRing S] [Algebra k B] [Algebra k A₁] [Algebra k A₂] [Algebra k R] [Algebra k S]

/-- The pushout `A₁ ⊗[B] A₂` of two homomorphisms `f : B → A₁` and `g : B → A₂` of commutative
`k`-algebras. -/
-- Exposed because the instances of `A₁ ⊗[B] A₂` are used on this type.
@[expose]
def Pushout (f : B →ₐ[k] A₁) (g : B →ₐ[k] A₂) : Type _ :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  A₁ ⊗[B] A₂

namespace Pushout

section

variable (f : B →ₐ[k] A₁) (g : B →ₐ[k] A₂)

instance : CommRing (Pushout f g) :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  (Algebra.TensorProduct.instCommRing : CommRing (A₁ ⊗[B] A₂))

instance : Algebra k (Pushout f g) :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  (Algebra.TensorProduct.leftAlgebra : Algebra k (A₁ ⊗[B] A₂))

/-- The first map to the pushout. -/
def inl : A₁ →ₐ[k] Pushout f g :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[B] A₂)

/-- The second map to the pushout. -/
def inr : A₂ →ₐ[k] Pushout f g :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : IsScalarTower k B A₂ := .of_algebraMap_eq' g.comp_algebraMap.symm
  (Algebra.TensorProduct.includeRight : A₂ →ₐ[B] A₁ ⊗[B] A₂).restrictScalars k

/-- The first map to the pushout as a pure tensor. -/
theorem inl_apply (a : A₁) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    inl f g a = a ⊗ₜ[B] (1 : A₂) :=
  (rfl)

/-- The second map to the pushout as a pure tensor. -/
theorem inr_apply (b : A₂) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    inr f g b = (1 : A₁) ⊗ₜ[B] b :=
  (rfl)

/-- A pure tensor is the product of its two factors in the pushout. -/
theorem inl_mul_inr (a : A₁) (b : A₂) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    inl f g a * inr f g b = a ⊗ₜ[B] b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans (by rw [mul_one, one_mul])

/-- The two maps to the pushout agree on `B`. -/
theorem inl_comp : (inl f g).comp f = (inr f g).comp g := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact AlgHom.toRingHom_injective
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := B) (A := A₁) (B := A₂))

end

variable {f : B →ₐ[k] A₁} {g : B →ₐ[k] A₂}

/-- **Finiteness is stable under pushout.** If `g : B → A₂` is finite, then so is the first map
`A₁ → A₁ ⊗[B] A₂` to the pushout. -/
theorem finite_inl (hg : g.Finite) : (inl f g).Finite := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : Module.Finite B A₂ := hg
  -- `inl f g` is the algebra map of the base change `A₁ ⊗[B] A₂` of `A₂` to `A₁`.
  exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A₁ (A₁ ⊗[B] A₂))

/-- **Finiteness is stable under pushout.** If `f : B → A₁` is finite, then so is the second map
`A₂ → A₁ ⊗[B] A₂` to the pushout. -/
theorem finite_inr (hf : f.Finite) : (inr f g).Finite := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : Module.Finite B A₁ := hf
  -- `inr f g` is the algebra map of `A₁ ⊗[B] A₂` as an `A₂`-algebra, the base change of `A₁`.
  let : Algebra A₂ (A₁ ⊗[B] A₂) := Algebra.TensorProduct.rightAlgebra
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_isPushout B A₁ A₂ (A₁ ⊗[B] A₂))

/-- **Surjectivity is stable under pushout.** If `g : B → A₂` is surjective, then so is the first
map `A₁ → A₁ ⊗[B] A₂` to the pushout. -/
theorem inl_surjective (hg : Function.Surjective g) : Function.Surjective (inl f g) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact Algebra.TensorProduct.includeLeft_surjective (R := B) (T := A₂) B A₁ hg

/-- **Surjectivity is stable under pushout.** If `f : B → A₁` is surjective, then so is the
second map `A₂ → A₁ ⊗[B] A₂` to the pushout. -/
theorem inr_surjective (hf : Function.Surjective f) : Function.Surjective (inr f g) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact Algebra.TensorProduct.includeRight_surjective A₂ hf

/-- The homomorphism from the pushout that a pair of homomorphisms defines, if they agree on `B`. -/
def lift (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) : Pushout f g →ₐ[k] R :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : IsScalarTower k B A₂ := .of_algebraMap_eq' g.comp_algebraMap.symm
  tensorProductLift (C := B) u v (AlgHom.ext fun b ↦ DFunLike.congr_fun h b)

/-- The homomorphism `lift u v h` sends a pure tensor `a ⊗ₜ b` to `u a * v b`. -/
theorem lift_tmul (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) (a : A₁) (b : A₂) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    lift u v h (a ⊗ₜ[B] b) = u a * v b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower k B A₂ := .of_algebraMap_eq' g.comp_algebraMap.symm
  exact tensorProductLift_tmul (C := B) u v (AlgHom.ext fun b ↦ DFunLike.congr_fun h b) a b

@[simp]
theorem lift_inl (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) (a : A₁) :
    lift u v h (inl f g a) = u a := by
  rw [inl_apply, lift_tmul, map_one, mul_one]

@[simp]
theorem lift_inr (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) (a : A₂) :
    lift u v h (inr f g a) = v a := by
  rw [inr_apply, lift_tmul, map_one, one_mul]

/-- The restriction of `lift u v h` along the first map is `u`. -/
@[simp]
theorem lift_comp_inl (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    (lift u v h).comp (inl f g) = u :=
  AlgHom.ext (lift_inl u v h)

/-- The restriction of `lift u v h` along the second map is `v`. -/
@[simp]
theorem lift_comp_inr (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    (lift u v h).comp (inr f g) = v :=
  AlgHom.ext (lift_inr u v h)

/-- A homomorphism from the pushout is determined by its restrictions along the two maps. -/
@[ext]
theorem hom_ext {φ ψ : Pushout f g →ₐ[k] R} (hl : φ.comp (inl f g) = ψ.comp (inl f g))
    (hr : φ.comp (inr f g) = ψ.comp (inr f g)) : φ = ψ := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact AlgHom.toRingHom_injective (Algebra.TensorProduct.ringHom_ext (A := A₁) (B := A₂)
    (congrArg AlgHom.toRingHom hl) (congrArg AlgHom.toRingHom hr))

/-- Composition with a homomorphism of the target. -/
theorem comp_lift (φ : R →ₐ[k] S) (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    φ.comp (lift u v h) = lift (φ.comp u) (φ.comp v)
      (by rw [AlgHom.comp_assoc, h, AlgHom.comp_assoc]) := by
  ext1 <;> simp only [AlgHom.comp_assoc, lift_comp_inl, lift_comp_inr]

section Pi

variable (f : B →ₐ[k] A₁) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Pushing out the constant functions along `f` replaces each copy of `B` by `A₁`. -/
def piEquiv : Pushout f (Pi.constAlgHom k ι B) ≃ₐ[k] (ι → A₁) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k B A₁ := .of_algebraMap_eq' f.comp_algebraMap.symm
  (Algebra.TensorProduct.piScalarRight B B A₁ ι).restrictScalars k

@[simp]
theorem piEquiv_inl_apply (x : A₁) (i : ι) :
    piEquiv f ι (inl f (Pi.constAlgHom k ι B) x) i = x := by
  let := f.toRingHom.toAlgebra
  rw [inl_apply]
  -- Use the tensor description of the pushout and the underlying map of the scalar restriction.
  change Algebra.TensorProduct.piScalarRight B B A₁ ι (x ⊗ₜ[B] (1 : ι → B)) i = x
  rw [Algebra.TensorProduct.piScalarRight_tmul_apply, Pi.one_apply, one_smul]

@[simp]
theorem piEquiv_inr_apply (y : ι → B) (i : ι) :
    piEquiv f ι (inr f (Pi.constAlgHom k ι B) y) i = f (y i) := by
  let := f.toRingHom.toAlgebra
  rw [inr_apply]
  -- The left factor has scalar map `f` in the tensor description of the pushout.
  change Algebra.TensorProduct.piScalarRight B B A₁ ι ((1 : A₁) ⊗ₜ[B] y) i = f (y i)
  simp only [Algebra.TensorProduct.piScalarRight_tmul_apply, Algebra.smul_def, mul_one,
    RingHom.algebraMap_toAlgebra]
  exact congrFun (AlgHom.coe_toRingHom f) (y i)

@[simp]
theorem piEquiv_symm_single (x : A₁) (i : ι) :
    (piEquiv f ι).symm (Pi.single i x) =
      inl f (Pi.constAlgHom k ι B) x * inr f (Pi.constAlgHom k ι B) (Pi.single i 1) := by
  let := f.toRingHom.toAlgebra
  rw [inl_mul_inr]
  -- Unfold `Pushout` to the tensor product and `piEquiv` to the scalar restriction of
  -- `piScalarRight`. Unfolding `symm` and `restrictScalars` gives the same inverse function.
  exact Algebra.TensorProduct.piScalarRight_symm_single B B A₁ x i

end Pi

end Pushout

end AlgHom
