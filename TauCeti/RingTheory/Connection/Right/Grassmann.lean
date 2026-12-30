/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Right.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Grassmann connections and their curvature

An idempotent right-module endomorphism `p` projects an ambient connection `c` to the
connection `x ↦ p(c x)` on its range. Applied to a coordinate connection on a finite free
module, this is the Grassmann connection on a projective module.

The derivative of an endomorphism is the commutator `[c,T]`. The curvature of the projected
connection is the projected ambient curvature plus `p [[c₁,p],[c₂,p]]` on the range of `p`.
For a flat ambient connection this is the familiar formula `p (dp ∧ dp)` used to compare
curvature traces with cyclic cocycles. No choice of matrix coordinates, self-adjointness of
`p`, or analytic structure is needed for these algebraic identities.

## References

* A. Connes, *Noncommutative Geometry*, Chapter IV, §6, connections and curvature on
  finite projective smooth modules.
-/

public section

namespace TauCeti.RightConnection

open MulOpposite

variable {k A E : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup E] [Module k E] [Module Aᵐᵒᵖ E]
  {D D₁ D₂ : derivationLieAlgebra k A}

variable [IsScalarTower k Aᵐᵒᵖ E]

/-- Projecting a connection by an idempotent gives a connection on its range. In particular,
projecting `coordinate D ι` gives a connection on a summand of a coordinate product; for finite
`ι`, this is the Grassmann connection on a summand of a finite free module. -/
def project (c : RightConnection (E := E) D) (p : E →ₗ[Aᵐᵒᵖ] E)
    (hp : IsIdempotentElem p) : RightConnection (E := LinearMap.range p) D where
  toLinearMap := (p.rangeRestrict.restrictScalars k).comp
    (c.toLinearMap.comp ((LinearMap.range p).subtype.restrictScalars k))
  leibniz' a x := by
    apply Subtype.ext
    have hx := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.property
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.codRestrict_apply, Submodule.coe_smul_of_tower,
      Submodule.subtype_apply, Submodule.coe_add, c.leibniz', LinearMap.map_add,
      LinearMap.map_smul, hx]

/-- The projected connection is the ambient derivative followed by projection. -/
@[simp]
theorem coe_project_apply (c : RightConnection (E := E) D) (p : E →ₗ[Aᵐᵒᵖ] E)
    (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    (project c p hp x : E) = p (c x) := (rfl)

omit [IsScalarTower k Aᵐᵒᵖ E] in
/-- On the range of an idempotent, its derivative is the component of the ambient derivative
in the complementary kernel. -/
theorem derivativeEnd_apply_of_mem_range (c : RightConnection (E := E) D)
    {p : E →ₗ[Aᵐᵒᵖ] E} (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    derivativeEnd c p x = c x - p (c x) := by
  rw [derivativeEnd_apply, (LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.property]

omit [IsScalarTower k Aᵐᵒᵖ E] in
/-- The derivative of an idempotent has no range-to-range component. -/
theorem apply_derivativeEnd_self_apply_eq_zero (c : RightConnection (E := E) D)
    {p : E →ₗ[Aᵐᵒᵖ] E} (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    p (derivativeEnd c p x) = 0 := by
  rw [derivativeEnd_apply_of_mem_range c hp x, LinearMap.map_sub,
    (LinearMap.IsIdempotentElem.mem_range_iff hp).mp (LinearMap.mem_range_self p (c x)), sub_self]

/-- Curvature of a projected connection is projected ambient curvature plus `p (dp ∧ dp)`.
The order of the connections fixes the orientation of the commutator. -/
theorem coe_curvature_project (c₁ : RightConnection (E := E) D₁)
    (c₂ : RightConnection (E := E) D₂)
    (hD : Commute (D₁ : Module.End k A) (D₂ : Module.End k A))
    (p : E →ₗ[Aᵐᵒᵖ] E) (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    (curvature (project c₁ p hp) (project c₂ p hp) hD x : E) =
      p (curvature c₁ c₂ hD x) +
        p (derivativeEnd c₁ p (derivativeEnd c₂ p x) -
          derivativeEnd c₂ p (derivativeEnd c₁ p x)) := by
  have hterm {D D' : derivationLieAlgebra k A}
      (c : RightConnection (E := E) D) (c' : RightConnection (E := E) D') :
      p (derivativeEnd c p (derivativeEnd c' p x)) =
        p (c (p (c' x))) - p (c (c' x)) := by
    have hpp (y : E) : p (p y) = p y := LinearMap.congr_fun hp y
    rw [derivativeEnd_apply, apply_derivativeEnd_self_apply_eq_zero c' hp x,
      map_zero, zero_sub, LinearMap.map_neg,
      derivativeEnd_apply_of_mem_range c' hp x, map_sub]
    simp only [LinearMap.map_sub, hpp]
    abel
  simp only [curvature_apply, Submodule.coe_sub, coe_project_apply, LinearMap.map_sub,
    hterm c₁ c₂, hterm c₂ c₁]
  abel

/-- For flat ambient connections, only the `p (dp ∧ dp)` curvature term remains. -/
theorem coe_curvature_project_of_flat (c₁ : RightConnection (E := E) D₁)
    (c₂ : RightConnection (E := E) D₂)
    (hD : Commute (D₁ : Module.End k A) (D₂ : Module.End k A))
    (hflat : curvature c₁ c₂ hD = 0)
    (p : E →ₗ[Aᵐᵒᵖ] E) (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    (curvature (project c₁ p hp) (project c₂ p hp) hD x : E) =
      p (derivativeEnd c₁ p (derivativeEnd c₂ p x) -
        derivativeEnd c₂ p (derivativeEnd c₁ p x)) := by
  rw [coe_curvature_project, hflat, LinearMap.zero_apply, LinearMap.map_zero, zero_add]

omit [IsScalarTower k Aᵐᵒᵖ E] in
/-- For an idempotent `p`, `p (dp) p = 0`. -/
theorem apply_derivativeEnd_apply_eq_zero (c : RightConnection (E := E) D)
    {p : E →ₗ[Aᵐᵒᵖ] E} (hp : IsIdempotentElem p) (z : E) :
    p (derivativeEnd c p (p z)) = 0 :=
  apply_derivativeEnd_self_apply_eq_zero c hp ⟨p z, LinearMap.mem_range_self p z⟩

omit [IsScalarTower k Aᵐᵒᵖ E] in
/-- Differentiating `p² = p` gives `p (dp) + (dp) p = dp`. -/
theorem apply_derivativeEnd_add_derivativeEnd_apply (c : RightConnection (E := E) D)
    {p : E →ₗ[Aᵐᵒᵖ] E} (hp : IsIdempotentElem p) (z : E) :
    p (derivativeEnd c p z) + derivativeEnd c p (p z) = derivativeEnd c p z := by
  have hpp (y : E) : p (p y) = p y := LinearMap.congr_fun hp y
  rw [derivativeEnd_apply, derivativeEnd_apply, LinearMap.map_sub, hpp, hpp]
  abel

/-- The difference of two projected connections is the projection of their difference. -/
theorem coe_difference_project (c₁ c₂ : RightConnection (E := E) D)
    (p : E →ₗ[Aᵐᵒᵖ] E) (hp : IsIdempotentElem p) (x : LinearMap.range p) :
    (difference (project c₁ p hp) (project c₂ p hp) x : E) = p (difference c₁ c₂ x) := by
  rw [difference_apply, Submodule.coe_sub, coe_project_apply, coe_project_apply,
    difference_apply, LinearMap.map_sub]

end TauCeti.RightConnection
