/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connected components of a product

The connected component of a point of a product `Π i, X i` is the product of the connected
components of its coordinates (`connectedComponent_pi`). So two points lie in the same connected
component exactly when each pair of coordinates does, and the connected components of the product
are the families of connected components of the factors
(`ConnectedComponents.piEquiv`). For instance a product of `d` spaces with two components each has
`2 ^ d` components.

## Main declarations

* `ConnectedComponents.piEquiv`: `ConnectedComponents (Π i, X i) ≃ Π i, ConnectedComponents (X i)`.
-/

public section

open Set

namespace ConnectedComponents

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- Two points of a product lie in the same connected component exactly when each pair of
coordinates does. -/
theorem pi_coe_eq_coe_iff {x y : ∀ i, X i} :
    (x : ConnectedComponents (∀ i, X i)) = y ↔ ∀ i, (x i : ConnectedComponents (X i)) = y i := by
  simp only [coe_eq_coe', connectedComponent_pi, mem_univ_pi]

/-- The connected components of a product are the families of connected components of the
factors: the class of `x` corresponds to the family of the classes of its coordinates. -/
noncomputable def piEquiv : ConnectedComponents (∀ i, X i) ≃ ∀ i, ConnectedComponents (X i) :=
  Equiv.ofBijective
    ((continuous_pi fun i ↦ continuous_coe.comp (continuous_apply i)).connectedComponentsLift)
    ⟨fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := surjective_coe a
      obtain ⟨y, rfl⟩ := surjective_coe b
      exact pi_coe_eq_coe_iff.2 (congrFun hab),
    fun c ↦ ⟨mk fun i ↦ (surjective_coe (c i)).choose,
      funext fun i ↦ (surjective_coe (c i)).choose_spec⟩⟩

/-- `ConnectedComponents.piEquiv` sends the class of `x` to the family of the classes of its
coordinates. -/
@[simp]
theorem piEquiv_coe (x : ∀ i, X i) :
    piEquiv (x : ConnectedComponents (∀ i, X i)) = fun i ↦ (x i : ConnectedComponents (X i)) :=
  (rfl)

/-- The inverse of `ConnectedComponents.piEquiv` sends the family of the classes of the coordinates
of `x` to the class of `x`. -/
@[simp]
theorem piEquiv_symm_coe (x : ∀ i, X i) :
    piEquiv.symm (fun i ↦ (x i : ConnectedComponents (X i))) =
      (x : ConnectedComponents (∀ i, X i)) :=
  piEquiv.symm_apply_eq.2 (piEquiv_coe x).symm

end ConnectedComponents
