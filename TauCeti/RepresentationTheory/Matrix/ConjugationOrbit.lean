/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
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

/-- The orbit of a representation under conjugation by `GL(V)`, in matrix coordinates. -/
def conjugationOrbit : Set (G × ι × ι → k) :=
  Set.range fun e : V ≃ₗ[k] V ↦ b.familyCoordinates fun g ↦ e.conjAlgEquiv k (ρ g)

/-- Membership in the conjugation orbit, unfolded. -/
theorem mem_conjugationOrbit {x : G × ι × ι → k} :
    x ∈ ρ.conjugationOrbit b ↔
      ∃ e : V ≃ₗ[k] V, b.familyCoordinates (fun g ↦ e.conjAlgEquiv k (ρ g)) = x :=
  Iff.rfl

/-- A representation is in its own conjugation orbit. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit :
    b.familyCoordinates ρ ∈ ρ.conjugationOrbit b :=
  ⟨.refl k V, congrArg b.familyCoordinates <| funext fun g ↦ LinearMap.ext fun v ↦ by
    simp [LinearEquiv.conjAlgEquiv_apply]⟩

variable {σ}

/-- A representation on `V` lies in the conjugation orbit of `ρ` exactly when it is equivalent
to `ρ`. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit_iff :
    b.familyCoordinates σ ∈ ρ.conjugationOrbit b ↔ Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨.mk e fun g ↦ ?_⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, ?_⟩⟩
  · rw [← congrFun (b.familyCoordinates.injective he) g]
    ext v
    simp
  · exact congrArg b.familyCoordinates (funext fun g ↦ e.conj_apply_self g)

private theorem conjugationOrbit_subset (h : Nonempty (ρ.Equiv σ)) :
    σ.conjugationOrbit b ⊆ ρ.conjugationOrbit b := by
  obtain ⟨e⟩ := h
  rintro _ ⟨f, rfl⟩
  refine ⟨e.toLinearEquiv.trans f, congrArg b.familyCoordinates <| funext fun g ↦ ?_⟩
  exact (LinearEquiv.congr_fun (LinearEquiv.conj_trans e.toLinearEquiv f) (ρ g)).symm.trans
    (congrArg f.conj (e.conj_apply_self g))

/-- **Orbits classify representations up to equivalence.** Two representations on `V` have the same
conjugation orbit exactly when they are equivalent. -/
theorem conjugationOrbit_eq_iff :
    ρ.conjugationOrbit b = σ.conjugationOrbit b ↔ Nonempty (ρ.Equiv σ) :=
  ⟨fun h ↦ (ρ.familyCoordinates_mem_conjugationOrbit_iff b).1
      (h ▸ σ.familyCoordinates_mem_conjugationOrbit b),
    fun h ↦ (conjugationOrbit_subset σ b (h.map .symm)).antisymm (conjugationOrbit_subset ρ b h)⟩

end Representation
