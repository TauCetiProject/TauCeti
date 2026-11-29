/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Determinants of representations

For a representation `ρ` of a monoid on a module, `(ρ g).det` is invariant under equivalence of
representations (`Representation.Equiv.det_apply_eq`). When the acting monoid is a group,
`(ρ g).det` is a unit (`Representation.isUnit_det_apply`), and in particular equals `1` over a ring
whose only unit is `1`, such as `𝔽₂` (`Representation.det_apply_eq_one`).

## Main results

* `Representation.Equiv.det_apply_eq`: invariance of `(ρ g).det` under representation equivalence.
* `Representation.isUnit_det_apply`: a group element acts with a unit determinant.
* `Representation.det_apply_eq_one`: over a ring whose only unit is `1`, such as `𝔽₂`, a group
  element acts with determinant `1`.
-/

public section

namespace Representation

/-- Isomorphic representations have the same determinants. -/
theorem Equiv.det_apply_eq {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}
    (φ : ρ.Equiv σ) (g : G) : (ρ g).det = (σ g).det := by
  rw [← φ.conj_apply_self g, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- In a representation of a group, every element acts with a unit determinant. -/
theorem isUnit_det_apply {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g : G) : IsUnit (ρ g).det :=
  LinearMap.isUnit_det _ ((Group.isUnit g).map ρ)

/-- Over a ring whose only unit is `1`, such as `𝔽₂`, every element of a group acts with
determinant `1`. -/
@[simp]
theorem det_apply_eq_one {R G V : Type*} [CommRing R] [Subsingleton Rˣ] [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (g : G) : (ρ g).det = 1 :=
  (ρ.isUnit_det_apply g).eq_one

end Representation
