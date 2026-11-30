/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.Translate
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate
import TauCeti.RepresentationTheory.Intertwining.Semilinear

/-!
# Lifting normalized projected translates

An equivariant lift transports the action of a central monoid algebra element and the
translation to the terminal representation. If the composition with the original map is
known up to an invertible scalar, one normalization removes that scalar for every translate.
In the theta-lift application this moves the good projector to the composite lift side of
the seesaw identity while retaining the rational divisor and the group-order multiplier.

The application follows `New.Data.normalizedPoincare` and its use in
`New.Data.span_short_integralRamified_eq_top` in `grh/src/New/Reduction/ShortAndEnough.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

namespace Representation.IntertwiningMap

/-- If `Θ ∘ P = c • B` with `c` a unit, lifting the translate of `P` projected by `z` and
scaled by `a / c` gives the translate of `B` projected by the same `z` and scaled by `a`.
The domain of `P` and `B` need not carry a monoid action. -/
theorem comp_normalizedProjectedTranslate_of_comp_eq_smul
    {A G U V W : Type*} [CommSemiring A] [Monoid G]
    [AddCommMonoid U] [Module A U] [AddCommMonoid V] [Module A V]
    [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
    (Θ : ρ.IntertwiningMap σ) (P : U →ₗ[A] V) (B : U →ₗ[A] W) (c : Aˣ)
    (h : Θ.toLinearMap.comp P = (c : A) • B) {z : MonoidAlgebra A G}
    (hz : z ∈ Submonoid.center (MonoidAlgebra A G)) (a : A) (g : G) :
    let e := centralAlgebraMul ρ hz
    (Θ.toLinearMap.comp e.range.toSubmodule.subtype).comp
      (e.normalizedProjectedTranslate P (a * (↑(c⁻¹) : A)) g) =
        a • (centralAlgebraMul σ hz).translateComp B g := by
  ext u
  have hP : Θ (P u) = (c : A) • B u := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, toLinearMap_apply] using
      LinearMap.congr_fun h u
  have hΘ (v : V) : Θ (ρ.asAlgebraHom z v) = σ.asAlgebraHom z (Θ v) := by
    simpa only [MonoidAlgebra.mapRingHom_id, RingHom.id_apply, toLinearMap_apply] using
      Θ.toLinearMap.map_asAlgebraHom_apply_of_intertwines Θ.isIntertwining z v
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_normalizedProjectedTranslate_apply,
    centralAlgebraMul_apply, toLinearMap_apply, LinearMap.smul_apply, translateComp_apply,
    map_smul, hΘ, Θ.isIntertwining, hP, smul_smul, mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

end Representation.IntertwiningMap
