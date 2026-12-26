/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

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

## Main results

* `AlgHom.Pushout.hom_ext`: a homomorphism from the pushout is determined by its two restrictions.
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

private theorem includeLeft_comp :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    ((Algebra.TensorProduct.includeLeftRingHom : A₁ →+* A₁ ⊗[B] A₂).comp f.toRingHom) =
      (Algebra.TensorProduct.includeRight : A₂ →ₐ[B] A₁ ⊗[B] A₂).toRingHom.comp g.toRingHom := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap

/-- The second map to the pushout. -/
def inr : A₂ →ₐ[k] Pushout f g :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  { (Algebra.TensorProduct.includeRight : A₂ →ₐ[B] A₁ ⊗[B] A₂).toRingHom with
    commutes' := fun c ↦ by
      refine (congrArg (fun a ↦ (1 : A₁) ⊗ₜ[B] a) (g.commutes c)).symm.trans ?_
      refine (RingHom.congr_fun (includeLeft_comp f g) (algebraMap k B c)).symm.trans ?_
      exact congrArg (fun a ↦ a ⊗ₜ[B] (1 : A₂)) (f.commutes c) }

/-- The two maps to the pushout agree on `B`. -/
theorem inl_comp : (inl f g).comp f = (inr f g).comp g :=
  AlgHom.ext (RingHom.congr_fun (includeLeft_comp f g))

end

variable {f : B →ₐ[k] A₁} {g : B →ₐ[k] A₂}

/-- The homomorphism from the pushout that a pair of homomorphisms defines, if they agree on `B`. -/
def lift (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) : Pushout f g →ₐ[k] R :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (u.comp f).toRingHom.toAlgebra
  let φ : A₁ ⊗[B] A₂ →ₐ[B] R := Algebra.TensorProduct.lift
    { u.toRingHom with commutes' := fun _ ↦ rfl }
    { v.toRingHom with commutes' := fun b ↦ (DFunLike.congr_fun h b).symm } fun _ _ ↦ .all _ _
  { φ.toRingHom with
    commutes' := fun c ↦ by
      have h1 : φ (algebraMap k A₁ c ⊗ₜ[B] 1) = u (algebraMap k A₁ c) * v 1 :=
        Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) _ _
      rw [map_one, mul_one, u.commutes] at h1
      exact h1 }

/-- The restriction of `lift u v h` along the first map is `u`. -/
@[simp]
theorem lift_comp_inl (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    (lift u v h).comp (inl f g) = u := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := (u.comp f).toRingHom.toAlgebra
  ext a
  exact (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) _ _).trans
    ((congrArg (u a * ·) (map_one v)).trans (mul_one _))

/-- The restriction of `lift u v h` along the second map is `v`. -/
@[simp]
theorem lift_comp_inr (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    (lift u v h).comp (inr f g) = v := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := (u.comp f).toRingHom.toAlgebra
  ext a
  exact (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) _ _).trans
    ((congrArg (· * v a) (map_one u)).trans (one_mul _))

@[simp]
theorem lift_inl (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) (a : A₁) :
    lift u v h (inl f g a) = u a :=
  DFunLike.congr_fun (lift_comp_inl u v h) a

@[simp]
theorem lift_inr (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) (a : A₂) :
    lift u v h (inr f g a) = v a :=
  DFunLike.congr_fun (lift_comp_inr u v h) a

/-- A homomorphism from the pushout is determined by its restrictions along the two maps. -/
@[ext]
theorem hom_ext {φ ψ : Pushout f g →ₐ[k] R} (hl : φ.comp (inl f g) = ψ.comp (inl f g))
    (hr : φ.comp (inr f g) = ψ.comp (inr f g)) : φ = ψ := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  refine AlgHom.ext fun x ↦ ?_
  refine TensorProduct.inductionOn (motive := fun x : A₁ ⊗[B] A₂ ↦ φ x = ψ x) x (fun a b ↦ ?_)
    fun x y hx hy ↦ ?_
  · have hab : (a ⊗ₜ[B] b : A₁ ⊗[B] A₂) = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by simp
    rw [hab]
    exact (map_mul φ (inl f g a) (inr f g b)).trans <|
      (congrArg₂ (· * ·) (DFunLike.congr_fun hl a) (DFunLike.congr_fun hr b)).trans
        (map_mul ψ (inl f g a) (inr f g b)).symm
  · exact (map_add φ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add ψ x y).symm)

/-- Composition with a homomorphism of the target. -/
theorem comp_lift (φ : R →ₐ[k] S) (u : A₁ →ₐ[k] R) (v : A₂ →ₐ[k] R) (h : u.comp f = v.comp g) :
    φ.comp (lift u v h) = lift (φ.comp u) (φ.comp v)
      (by rw [AlgHom.comp_assoc, h, AlgHom.comp_assoc]) := by
  ext1 <;> simp only [AlgHom.comp_assoc, lift_comp_inl, lift_comp_inr]

end Pushout

end AlgHom
