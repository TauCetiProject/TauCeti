/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# An algebra over its tensor product with a subring of scalars

For a tower `R → S → B` of commutative semirings, `B` is an algebra over `S ⊗[R] B` through the
multiplication map `s ⊗ b ↦ s b` (`Algebra.TensorProduct.mulLeft`). The structures of `B` as an
algebra over `S` and over itself factor through this one.

Neither the algebra structure nor the scalar towers are global instances, since for `S = B` there
are other natural algebra structures. They are meant to be used with
`attribute [local instance]`.

## Main definitions

* `Algebra.TensorProduct.mulLeftAlgebra`: the algebra structure of `B` over `S ⊗[R] B`.
-/

public section

open TensorProduct

namespace Algebra.TensorProduct

variable (R S B : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring B] [Algebra R S]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- The algebra structure of `B` over `S ⊗[R] B` given by the multiplication map `s ⊗ b ↦ s b`, for
an `S`-algebra `B`. -/
@[instance_reducible]
noncomputable def mulLeftAlgebra : Algebra (S ⊗[R] B) B :=
  (mulLeft : S ⊗[R] B →ₐ[S] B).toRingHom.toAlgebra

attribute [local instance] mulLeftAlgebra rightAlgebra

variable {R S B}

/-- The structure map of `Algebra.TensorProduct.mulLeftAlgebra` is `s ⊗ b ↦ s b`. -/
@[simp]
theorem algebraMap_mulLeftAlgebra_tmul (s : S) (b : B) :
    algebraMap (S ⊗[R] B) B (s ⊗ₜ b) = algebraMap S B s * b := by
  simp [RingHom.algebraMap_toAlgebra]

/-- The composite `S → S ⊗[R] B → B` is the structure map of the `S`-algebra `B`. -/
theorem isScalarTower_mulLeftAlgebra_left : IsScalarTower S (S ⊗[R] B) B :=
  .of_algebraMap_eq fun s ↦ by
    rw [algebraMap_apply, algebraMap_mulLeftAlgebra_tmul, mul_one, Algebra.algebraMap_self_apply]

/-- The composite `B → S ⊗[R] B → B` is the identity. -/
theorem isScalarTower_mulLeftAlgebra_right : IsScalarTower B (S ⊗[R] B) B :=
  .of_algebraMap_eq fun b ↦ by
    rw [right_algebraMap_apply, algebraMap_mulLeftAlgebra_tmul, map_one, one_mul,
      Algebra.algebraMap_self_apply]

end Algebra.TensorProduct
