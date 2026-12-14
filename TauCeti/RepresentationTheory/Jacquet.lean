/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# The unnormalised Jacquet module of a `GL_m`-representation

For a ring `K`, a finite linearly ordered index type `m`, and an `R`-linear
representation `ρ` of `GL_m(K)` on an `R`-module `V`, the unnormalised Jacquet module is the
coinvariants module `V_𝒩 = Coinvariants (ρ.comp 𝒩.subtype)` for the upper-unitriangular subgroup
`𝒩 = TauCeti.upperUnitriangularGroup m K`. Since the diagonal torus `𝒯 = m → Kˣ` (embedded via
`Matrix.GeneralLinearGroup.diagonal`) normalises `𝒩`, `ρ` descends to a torus representation
`ρ.jacquetRep` on `V_𝒩`.

## Main definitions

* `Representation.jacquetRep`: the diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet
  module `Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`.

## Main results

* `Representation.jacquetRep_apply_mk`:
  `ρ.jacquetRep t (pr_𝒩 v) = pr_𝒩 (ρ (GeneralLinearGroup.diagonal t) v)`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), §2.
* Adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

variable {R K m V : Type*} [CommRing R] [Ring K] [Fintype m] [LinearOrder m]
  [AddCommGroup V] [Module R V]

/-- The diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet module
`V_𝒩 = Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`. -/
noncomputable def jacquetRep (ρ : Representation R (GL m K) V) :
    Representation R (m → Kˣ)
      (Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) where
  toFun t :=
    Coinvariants.lift (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
      ((Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)).comp
        (ρ (GeneralLinearGroup.diagonal t))) fun u ↦ by
      ext v
      have hconj : (TauCeti.UpperUnitriangularGroup.diagGLConj t u : GL m K) =
          GeneralLinearGroup.diagonal t * u.val * (GeneralLinearGroup.diagonal t)⁻¹ :=
        TauCeti.UpperUnitriangularGroup.coe_diagGLConj_apply t u
      have hmul : GeneralLinearGroup.diagonal t * u.val =
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val * GeneralLinearGroup.diagonal t := by
        rw [hconj]; group
      have hv : ρ (GeneralLinearGroup.diagonal t) (ρ u.val v) =
          ρ (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val
              (ρ (GeneralLinearGroup.diagonal t) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
      simpa only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hv] using
        Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u) (ρ (GeneralLinearGroup.diagonal t) v)
  map_one' := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, Module.End.one_eq_id]
  map_mul' t₁ t₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, map_mul, mul_apply_eq_comp]

/-- The diagonal torus action `ρ_𝒩` on a class `pr_𝒩 v` in the unnormalised Jacquet module is
`pr_𝒩 (ρ (GeneralLinearGroup.diagonal t) v)`. -/
@[simp]
theorem jacquetRep_apply_mk (ρ : Representation R (GL m K) V) (t : m → Kˣ) (v : V) :
    ρ.jacquetRep t (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ (GeneralLinearGroup.diagonal t) v) := by
  simp [jacquetRep]

end Representation
