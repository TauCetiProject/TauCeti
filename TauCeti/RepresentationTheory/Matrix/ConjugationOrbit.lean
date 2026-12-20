/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.LinearAlgebra.Basis.FamilyCoordinates

/-!
# Conjugation orbits of matrix representations

Let `ρ` be a representation of a monoid `G` on a module `V` with a finite basis `b`. The matrix
entries of the operators `ρ g` form a point of the affine space with coordinates `(g, i, j)`, and
`GL(V)` acts on these points by simultaneous conjugation. This file defines the orbit of `ρ` and
proves that the orbits classify the representations on `V` up to equivalence.

## Main definitions

* `Representation.conjugationOrbit`: the orbit of a representation in matrix coordinates.

## Main results

* `Representation.familyCoordinates_mem_conjugationOrbit_iff`: a representation lies in the orbit
  of `ρ` exactly when it is equivalent to `ρ`.
* `Representation.conjugationOrbit_eq_iff`: two representations have the same orbit exactly when
  they are equivalent.
-/

public section

noncomputable section

namespace Representation

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V] [Fintype ι]
  [DecidableEq ι] (ρ σ : Representation k G V) (b : Module.Basis ι k V)

private theorem units_smul_eq_conjAlgEquiv (u : ConjAct (Module.End k V)ˣ) (f : Module.End k V) :
    u • f = (LinearMap.GeneralLinearGroup.generalLinearEquiv k V u.ofConjAct).conjAlgEquiv k f := by
  have h (v : V) : ((u.ofConjAct⁻¹ : (Module.End k V)ˣ) : Module.End k V) v =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V u.ofConjAct).symm v := by
    rw [← LinearEquiv.coe_inv, ← map_inv (LinearMap.GeneralLinearGroup.generalLinearEquiv k V),
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
  rw [ConjAct.units_smul_def]
  ext v
  simp [LinearEquiv.conjAlgEquiv_apply, h]

/-- The orbit of a representation under conjugation by `GL(V)`, in matrix coordinates. -/
def conjugationOrbit : Set (G × ι × ι → k) :=
  b.familyCoordinates '' MulAction.orbit (ConjAct (Module.End k V)ˣ) (ρ : G → Module.End k V)

/-- Membership in the conjugation orbit, in terms of linear automorphisms of `V`. -/
theorem mem_conjugationOrbit {x : G × ι × ι → k} :
    x ∈ ρ.conjugationOrbit b ↔
      ∃ e : V ≃ₗ[k] V, b.familyCoordinates (fun g ↦ e.conjAlgEquiv k (ρ g)) = x := by
  let E := LinearMap.GeneralLinearGroup.generalLinearEquiv k V
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨E u.ofConjAct,
      congrArg _ (funext fun g ↦ (units_smul_eq_conjAlgEquiv u (ρ g)).symm)⟩
  · rintro ⟨e, rfl⟩
    refine ⟨_, ⟨ConjAct.toConjAct (E.symm e), rfl⟩, congrArg _ (funext fun g ↦ ?_)⟩
    refine (units_smul_eq_conjAlgEquiv _ (ρ g)).trans ?_
    rw [ConjAct.ofConjAct_toConjAct, E.apply_symm_apply]

/-- A representation is in its own conjugation orbit. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit :
    b.familyCoordinates ρ ∈ ρ.conjugationOrbit b :=
  Set.mem_image_of_mem _ (MulAction.mem_orbit_self _)

variable {σ}

/-- A representation on `V` lies in the conjugation orbit of `ρ` exactly when it is equivalent
to `ρ`. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit_iff :
    b.familyCoordinates σ ∈ ρ.conjugationOrbit b ↔ Nonempty (ρ.Equiv σ) := by
  rw [mem_conjugationOrbit]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨.mk e fun g ↦ ?_⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, ?_⟩⟩
  · rw [← congrFun (b.familyCoordinates.injective he) g]
    ext v
    simp
  · exact congrArg b.familyCoordinates (funext fun g ↦ e.conj_apply_self g)

/-- **Orbits classify representations up to equivalence.** Two representations on `V` have the same
conjugation orbit exactly when they are equivalent. -/
theorem conjugationOrbit_eq_iff :
    ρ.conjugationOrbit b = σ.conjugationOrbit b ↔ Nonempty (ρ.Equiv σ) := by
  rw [conjugationOrbit, conjugationOrbit, b.familyCoordinates.injective.image_injective.eq_iff,
    eq_comm, MulAction.orbit_eq_iff, ← ρ.familyCoordinates_mem_conjugationOrbit_iff b,
    conjugationOrbit, b.familyCoordinates.injective.mem_set_image]

end Representation
