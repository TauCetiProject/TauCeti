/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.BlochGroup.PreBloch
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# Base change of the pre-Bloch group

For a ring `R`, the extension of scalars `R ⊗[ℤ] P(A)` of the pre-Bloch group `P(A)` of a
commutative ring `A` is generated over `R` by the symbols `1 ⊗ [x]` of the exceptional units `x`,
and a ring homomorphism `A →+* B` induces an `R`-linear map `R ⊗ P(A) → R ⊗ P(B)`. This file
records the extensionality principle and the functoriality of these maps; for `R = ℚ` they are
used for the rational pre-Bloch group `B₂(A) = ℚ ⊗ P(A)`.

## Main results

* `TauCeti.preBloch.tensor_hom_ext`: linear maps out of `R ⊗ P(A)` are determined by their values
  on the symbols `1 ⊗ [x]`.
* `TauCeti.preBloch.baseChange_map_comp`: the base-changed maps `R ⊗ P(A) → R ⊗ P(B)` are
  functorial.
-/

public section

open TensorProduct

namespace TauCeti

namespace preBloch

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Two `R`-linear maps out of `R ⊗ P(A)` agree as soon as they agree on the symbols `1 ⊗ [x]` of
the exceptional units `x`, since these generate `P(A)`. It is tagged `ext` with priority above
`TensorProduct.AlgebraTensorModule.curry_injective`, so `ext x hx` reduces to the symbols. -/
@[ext high + 1]
theorem tensor_hom_ext {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    {f g : R ⊗[ℤ] preBloch A →ₗ[R] M}
    (h : ∀ x ∈ exceptionalUnits A, f (1 ⊗ₜ preBlochSymbol x) = g (1 ⊗ₜ preBlochSymbol x)) :
    f = g := by
  -- An `R`-module over a ring is an additive group, as `TauCeti.preBloch.hom_ext` requires.
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  exact AlgebraTensorModule.curry_injective <| LinearMap.ext_ring <|
    LinearMap.toAddMonoidHom_injective <| hom_ext fun x hx ↦ h x hx

/-- **Functoriality** of the base-changed maps on pre-Bloch groups: extending scalars to `R` turns
`map (g ∘ f)` into the composite of the extended maps. -/
theorem baseChange_map_comp {C R : Type*} [CommRing C] [Ring R] (g : B →+* C) (f : A →+* B) :
    (map (g.comp f)).toIntLinearMap.baseChange R =
      (map g).toIntLinearMap.baseChange R ∘ₗ (map f).toIntLinearMap.baseChange R := by
  rw [map_comp, AddMonoidHom.toIntLinearMap_comp, LinearMap.baseChange_comp]

end preBloch

end TauCeti
