/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Topology.LocallyConstant.Free
public import TauCeti.Topology.LocallyConstant.Product

/-!
# The Künneth formula for locally constant functions

For compact spaces `X` and `Y` and a commutative semiring `R`, the functions
`(x, y) ↦ f x * g y` give an isomorphism of `R`-algebras
`LocallyConstant X R ⊗[R] LocallyConstant Y R ≃ₐ[R] LocallyConstant (X × Y) R`.

For profinite sets this is the computation behind the solid tensor product of two free solid
abelian groups, since the free solid abelian group on `S` is the dual of `LocallyConstant S ℤ`.

## Main definitions

* `TauCeti.locallyConstantProdAlgEquiv`: the Künneth isomorphism.

## References

* [P. Scholze, *Lectures on condensed mathematics*, Proposition 6.3 and Example 6.4](
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf)
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (R : Type*) [CommSemiring R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The algebra map sending `f ⊗ₜ g` to the function `(x, y) ↦ f x * g y`. -/
private def locallyConstantProdAlgHom :
    LocallyConstant X R ⊗[R] LocallyConstant Y R →ₐ[R] LocallyConstant (X × Y) R :=
  Algebra.TensorProduct.lift (LocallyConstant.comapₐ R ⟨Prod.fst, continuous_fst⟩)
    (LocallyConstant.comapₐ R ⟨Prod.snd, continuous_snd⟩) fun _ _ => Commute.all _ _

/-- The algebra map is given on pure tensors by the product of the values. -/
private theorem locallyConstantProdAlgHom_tmul_apply (f : LocallyConstant X R)
    (g : LocallyConstant Y R) (p : X × Y) :
    locallyConstantProdAlgHom R X Y (f ⊗ₜ g) p = f p.1 * g p.2 := by
  simp [locallyConstantProdAlgHom]

/-- The algebra map is bijective for compact spaces. -/
private theorem locallyConstantProdAlgHom_bijective [CompactSpace X] [CompactSpace Y] :
    Function.Bijective (locallyConstantProdAlgHom R X Y) := by
  -- The map is the composite of the base change equivalence over `X` and uncurrying.
  let e : LocallyConstant X R ⊗[R] LocallyConstant Y R ≃ₗ[R] LocallyConstant (X × Y) R :=
    TensorProduct.comm R _ _ ≪≫ₗ locallyConstantScalarRight R R (LocallyConstant Y R) X ≪≫ₗ
      (LocallyConstant.curryLinearEquiv R).symm
  have h : (locallyConstantProdAlgHom R X Y).toLinearMap = e.toLinearMap := by
    refine TensorProduct.ext' fun f g => ?_
    ext ⟨x, y⟩
    simp [e, locallyConstantProdAlgHom_tmul_apply]
  rw [← AlgHom.coe_toLinearMap, h]
  exact e.bijective

/-- The **Künneth formula** for locally constant functions on compact spaces: the functions
`(x, y) ↦ f x * g y` identify the tensor product with the functions on the product. -/
noncomputable def locallyConstantProdAlgEquiv [CompactSpace X] [CompactSpace Y] :
    LocallyConstant X R ⊗[R] LocallyConstant Y R ≃ₐ[R] LocallyConstant (X × Y) R :=
  .ofBijective (locallyConstantProdAlgHom R X Y) (locallyConstantProdAlgHom_bijective R X Y)

variable {R X Y}

/-- `locallyConstantProdAlgEquiv` sends `f ⊗ₜ g` to the function `(x, y) ↦ f x * g y`. -/
@[simp]
theorem locallyConstantProdAlgEquiv_tmul_apply [CompactSpace X] [CompactSpace Y]
    (f : LocallyConstant X R) (g : LocallyConstant Y R) (p : X × Y) :
    locallyConstantProdAlgEquiv R X Y (f ⊗ₜ g) p = f p.1 * g p.2 :=
  locallyConstantProdAlgHom_tmul_apply R X Y f g p

end TauCeti
