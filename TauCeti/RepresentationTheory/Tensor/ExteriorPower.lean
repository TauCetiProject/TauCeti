/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# The exterior power as a quotient of the tensor power

The canonical surjection `⨂[k]^d W → ⋀[k]^d W` commutes with the actions of a monoid on the two
powers of a representation. So a property of representations that passes to tensor powers and to
quotients also passes to exterior powers.

## Main definitions

* `Representation.exteriorPowerFromTensorPower`: the canonical surjection, as an intertwining map.

## Main results

* `Representation.exteriorPowerFromTensorPower_surjective`: it is surjective.
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G W : Type*} [CommRing k] [Monoid G] [AddCommGroup W] [Module k W]
  (ρ : Representation k G W) (d : ℕ)

/-- The canonical map from the tensor power of a representation onto its exterior power, as an
intertwining map. -/
noncomputable def exteriorPowerFromTensorPower :
    IntertwiningMap (ρ.tensorPower d) (ρ.exteriorPower d) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (_root_.exteriorPower.fromTensorPower k W d)
    fun g x ↦ by
      simpa using
        (LinearMap.congr_fun (_root_.exteriorPower.map_comp_fromTensorPower d (ρ g)) x).symm

/-- The underlying linear map is the canonical surjection of the tensor power onto the exterior
power. -/
@[simp]
theorem exteriorPowerFromTensorPower_toLinearMap :
    (ρ.exteriorPowerFromTensorPower d).toLinearMap = _root_.exteriorPower.fromTensorPower k W d :=
  (rfl)

/-- The exterior power of a representation is a quotient of its tensor power. -/
theorem exteriorPowerFromTensorPower_surjective :
    Function.Surjective (ρ.exteriorPowerFromTensorPower d) :=
  _root_.exteriorPower.fromTensorPower_surjective d

end Representation
