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

* `TauCeti.locallyConstantTensorAlgEquiv`: the Künneth isomorphism for compact spaces over a
  commutative semiring.

## References

* Mathlib's `Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct`.

* [P. Scholze, *Lectures on condensed mathematics*, Proposition 6.3 and Example 6.4](
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf)
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (R : Type*) [CommSemiring R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The **Künneth formula** for locally constant functions on compact spaces: the functions
`(x, y) ↦ f x * g y` identify the tensor product with the functions on the product. -/
noncomputable def locallyConstantTensorAlgEquiv [CompactSpace X] [CompactSpace Y] :
    LocallyConstant X R ⊗[R] LocallyConstant Y R ≃ₐ[R] LocallyConstant (X × Y) R :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (TensorProduct.comm R _ _ ≪≫ₗ locallyConstantScalarRight R R (LocallyConstant Y R) X ≪≫ₗ
      (LocallyConstant.curryLinearEquiv R).symm)
    (by
      intro f₁ f₂ g₁ g₂
      ext ⟨x, y⟩
      simp [mul_mul_mul_comm])
    (by
      ext ⟨x, y⟩
      simp)

variable {R X Y}

/-- `locallyConstantTensorAlgEquiv` sends `f ⊗ₜ g` to the function `(x, y) ↦ f x * g y`. -/
@[simp]
theorem locallyConstantTensorAlgEquiv_tmul_apply [CompactSpace X] [CompactSpace Y]
    (f : LocallyConstant X R) (g : LocallyConstant Y R) (p : X × Y) :
    locallyConstantTensorAlgEquiv R X Y (f ⊗ₜ g) p = f p.1 * g p.2 := by
  obtain ⟨x, y⟩ := p
  simp [locallyConstantTensorAlgEquiv,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply]

end TauCeti
