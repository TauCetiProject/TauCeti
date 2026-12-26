/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Injectivity of tensor product maps of algebra homomorphisms
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R H S A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Module.Flat R H]
  [Semiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- For a flat `R`-algebra `H` and an injective algebra map `i : S → A`, the map
`S ⊗[R] H → A ⊗[R] H` is injective. -/
theorem map_id_injective (i : S →ₐ[R] A) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map i (AlgHom.id R H)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi

/-- For a flat `R`-algebra `H` and an injective algebra map `i : S → A`, the map
`H ⊗[R] S → H ⊗[R] A` is injective. -/
theorem map_id_left_injective (i : S →ₐ[R] A) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R H) i) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi
  rwa [funext (AlgHom.lTensor_toLinearMap_apply H i)] at h

end Algebra.TensorProduct
