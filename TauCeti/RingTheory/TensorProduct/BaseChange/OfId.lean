/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Extending the first factor of a tensor product of algebras

Let `A → C` be a map of commutative algebras over a commutative semiring `k`, and let `R` be a
`k`-algebra, not necessarily commutative. The algebra map `A ⊗[k] R → C ⊗[k] R`, `a ⊗ r ↦ a ⊗ r`,
is `Algebra.TensorProduct.map (Algebra.ofId A C) (.id k R)`. It is `A`-linear, and it exhibits
`C ⊗[k] R` as the base change of `A ⊗[k] R` to `C`.

## Main results

* `Algebra.TensorProduct.isBaseChange_map_ofId`: this map is a base change along `A → C`.
* `Algebra.TensorProduct.map_ofId_apply_eq_map_apply`: it agrees with the `k`-algebra map
  `Algebra.TensorProduct.map g (.id k R)` if `g : A →ₐ[k] C` gives the algebra structure of `C`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {k A C R : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring C] [Semiring R]
  [Algebra k A] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra k R]

variable (k A C R) in
/-- The algebra map `A ⊗[k] R → C ⊗[k] R` induced by `A → C` exhibits its target as the base change
of its source to `C`. This is `isBaseChange_tensorProduct_map` for the algebra map `A → C`. -/
theorem isBaseChange_map_ofId :
    IsBaseChange C (map (Algebra.ofId A C) (AlgHom.id k R)).toLinearMap :=
  isBaseChange_tensorProduct_map C (IsBaseChange.linearMap A C)

/-- If the algebra structure of `C` over `A` is given by the `k`-algebra map `g`, then
`Algebra.ofId A C` and `g` induce the same map `A ⊗[k] R → C ⊗[k] R`. -/
theorem map_ofId_apply_eq_map_apply (g : A →ₐ[k] C) (hg : ∀ a, algebraMap A C a = g a)
    (t : A ⊗[k] R) : map (Algebra.ofId A C) (.id k R) t = map g (.id k R) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a r => rw [map_tmul, map_tmul, Algebra.ofId_apply, hg]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Algebra.TensorProduct
