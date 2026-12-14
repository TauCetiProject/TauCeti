/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic

/-!
# The physical boundary of a deformation space

Let `𝒜` be an implicit atlas with boundary on `X` (`TauCeti.ImplicitAtlasWithBoundary`), with
thickenings `X_J` and their boundaries `∂X_J ⊆ X_J`, and let `I ⊆ J ⊆ B` be finite sets of indices.
The **physical boundary** of the deformation space `D = D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationSpace`) is the set `∂ₓD` of its points `(e, t, x)` with
`x ∈ ∂X_J` (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`). It is invariant under `Γ_B`,
since the boundaries `∂X_J` are invariant, and closed in `D`
(`TauCeti.ImplicitAtlasWithBoundary.isClosed_deformationBoundary`). For an atlas whose boundary
`∂X_J` is empty, `∂ₓD` is empty
(`TauCeti.ImplicitAtlasWithBoundary.isEmpty_deformationBoundary_of_boundary_eq_empty`).

The chains on the physical boundary, and the absolute partial complexes built from them, are in
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`. The identification of `∂ₓD` with the
deformation space of the boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`) is in
`TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces and their physical boundary).
-/

public section

open Set

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The physical boundary** `∂ₓD ⊆ D_(I,J,B)` of a deformation space of an implicit atlas with
boundary (Pardon, Definition 4.2.1): the points `(e, t, x)` with `x` on the boundary `∂X_J` of the
thickening, a subset invariant under `Γ_B`, since `∂X_J` is invariant under `Γ_J`. -/
def deformationBoundary (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SubMulAction ((α : B) → Γ α) (𝒜.deformationSpace I hJB) where
  carrier := (fun p ↦ p.val.2.2) ⁻¹' 𝒜.boundary J
  smul_mem' g p hp := by
    rw [mem_preimage, deformationSpace_smul_def, val_deformationAction_apply]
    exact 𝒜.act_mem_boundary J _ _ hp

variable {𝒜} in
/-- A point `(e, t, x)` of `D_(I,J,B)` lies on its physical boundary exactly when `x ∈ ∂X_J`. -/
@[simp]
theorem mem_deformationBoundary {I J B : Finset A} {hJB : J ⊆ B} {p : 𝒜.deformationSpace I hJB} :
    p ∈ 𝒜.deformationBoundary I hJB ↔ p.val.2.2 ∈ 𝒜.boundary J :=
  Iff.rfl

/-- The physical boundary `∂ₓD` is closed in `D_(I,J,B)`, as the preimage of the closed boundary
`∂X_J` under the projection to `X_J`. -/
theorem isClosed_deformationBoundary (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    IsClosed (𝒜.deformationBoundary I hJB : Set (𝒜.deformationSpace I hJB)) :=
  (𝒜.isClosed_boundary J).preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))

/-- If the boundary `∂X_J` of the thickening is empty, as for an implicit atlas without boundary,
the physical boundary of `D_(I,J,B)` is empty. -/
theorem isEmpty_deformationBoundary_of_boundary_eq_empty (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (hJ : 𝒜.boundary J = ∅) : IsEmpty (𝒜.deformationBoundary I hJB) :=
  ⟨fun p ↦ by simpa [hJ] using (mem_deformationBoundary (𝒜 := 𝒜)).1 p.property⟩

end TauCeti.ImplicitAtlasWithBoundary
