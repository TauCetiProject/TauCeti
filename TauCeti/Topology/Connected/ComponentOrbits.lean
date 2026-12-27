/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Connected components of orbit spaces

For a group acting by continuous maps, `MulAction.componentOrbitMap` sends an orbit of
components to the component of its image in the orbit space.
`MulAction.componentOrbitMap_bijective` gives bijectivity when the space of component
orbits is totally disconnected. `MulAction.componentOrbitMap_bijective_of_invariantClopens`
gives the same conclusion when invariant clopen sets separate component orbits.

The projection is a quotient map by `MulAction.isQuotientMap_componentOrbitProjection`.
`IsClopen.exists_componentOrbitClopen` descends invariant clopen sets along this projection.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 3.2, for the quotient setting.
  The component comparison here uses an additional separation hypothesis.
-/

public section

open Topology ConnectedComponents

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The orbit projection induces a map from orbits of components to components of orbits. -/
noncomputable def componentOrbitMap :
    orbitRel.Quotient G (ConnectedComponents X) → ConnectedComponents (orbitRel.Quotient G X) :=
  TauCeti.MulAction.orbitRelQuotientLift
    (continuous_quotient_mk' (s := orbitRel G X)).connectedComponentsMap fun g c ↦ by
      obtain ⟨x, rfl⟩ := surjective_coe c
      rw [smul_mk, Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
      exact congrArg ConnectedComponents.mk
        (Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, rfl⟩)))

/-- The comparison sends the orbit of the component of a point to the component of its orbit. -/
@[simp]
theorem componentOrbitMap_mk (x : X) :
    componentOrbitMap (Quotient.mk (orbitRel G _) (ConnectedComponents.mk x)) =
      ConnectedComponents.mk (Quotient.mk (orbitRel G X) x) := by
  exact (TauCeti.MulAction.orbitRelQuotientLift_mk _).trans
    (Continuous.connectedComponentsMap_mk _ _)

/-- The composite projection from points to orbits of components is a quotient map. -/
theorem isQuotientMap_componentOrbitProjection :
    IsQuotientMap (Quotient.mk (orbitRel G (ConnectedComponents X)) ∘ ConnectedComponents.mk) :=
  (isQuotientMap_quotient_mk' (s := orbitRel G (ConnectedComponents X))).comp isQuotientMap_coe

/-- The comparison is bijective if the quotient of the component space is totally disconnected. -/
theorem componentOrbitMap_bijective [TotallyDisconnectedSpace (orbitRel.Quotient G
    (ConnectedComponents X))] : Function.Bijective (componentOrbitMap (G := G) (X := X)) := by
  let p := Quotient.mk (orbitRel G (ConnectedComponents X))
  have hp : IsQuotientMap (p ∘ ConnectedComponents.mk) := isQuotientMap_componentOrbitProjection
  have hinv (g : G) (x : X) : (p ∘ ConnectedComponents.mk) (g • x) =
      (p ∘ ConnectedComponents.mk) x := by
    rw [Function.comp_apply, Function.comp_apply, ← smul_mk]
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, rfl⟩))
  have h : Continuous (TauCeti.MulAction.orbitRelQuotientLift _ hinv) :=
    TauCeti.continuous_orbitRelQuotientLift_iff.mpr hp.continuous
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hp.surjective a
    obtain ⟨y, rfl⟩ := hp.surjective b
    rw [Function.comp_apply, Function.comp_apply, componentOrbitMap_mk, componentOrbitMap_mk] at hab
    have he := congrArg h.connectedComponentsLift hab
    rw [Continuous.connectedComponentsLift_apply_coe, Continuous.connectedComponentsLift_apply_coe,
      TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk] at he
    exact he
  · intro b
    obtain ⟨z, rfl⟩ := surjective_coe b
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨p (ConnectedComponents.mk x), componentOrbitMap_mk x⟩

/-- An invariant clopen set is the pullback of a clopen set of component orbits. -/
theorem _root_.IsClopen.exists_componentOrbitClopen {s : Set X} (hs : IsClopen s)
    (hi : ∀ (g : G) (z : X), g • z ∈ s ↔ z ∈ s) :
    ∃ t : Set (orbitRel.Quotient G (ConnectedComponents X)), IsClopen t ∧
      (Quotient.mk (orbitRel G _) ∘ ConnectedComponents.mk) ⁻¹' t = s := by
  let p := Quotient.mk (orbitRel G (ConnectedComponents X))
  have hp : IsQuotientMap (p ∘ ConnectedComponents.mk) := isQuotientMap_componentOrbitProjection
  have he : (p ∘ ConnectedComponents.mk) ⁻¹' ((p ∘ ConnectedComponents.mk) '' s) = s := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hwz))
      rw [smul_mk] at hg
      apply (hi g z).mp
      rw [← hs.preimage_image_connectedComponentsMk]
      exact ⟨w, hw, hg.symm⟩
    · exact fun hz ↦ ⟨z, hz, rfl⟩
  have hc : IsClopen ((p ∘ ConnectedComponents.mk) '' s) := by
    rw [← hp.isClopen_preimage, he]
    exact hs
  exact ⟨_, hc, he⟩

/-- If any two points in distinct component orbits are separated by an invariant clopen set,
the comparison is bijective. -/
theorem componentOrbitMap_bijective_of_invariantClopens
    (hsep : ∀ x y : X, Quotient.mk (orbitRel G _) (ConnectedComponents.mk x) ≠
      Quotient.mk (orbitRel G _) (ConnectedComponents.mk y) →
      ∃ s : Set X, IsClopen s ∧ (∀ (g : G) (z : X), g • z ∈ s ↔ z ∈ s) ∧ x ∈ s ∧ y ∉ s) :
    Function.Bijective (componentOrbitMap (G := G) (X := X)) := by
  let p := Quotient.mk (orbitRel G (ConnectedComponents X))
  have hp : IsQuotientMap (p ∘ ConnectedComponents.mk) := isQuotientMap_componentOrbitProjection
  have h : IsTotallySeparated (Set.univ : Set (orbitRel.Quotient G (ConnectedComponents X))) := by
    intro a _ b _ hab
    obtain ⟨x, rfl⟩ := hp.surjective a
    obtain ⟨y, rfl⟩ := hp.surjective b
    obtain ⟨s, hs, hi, hx, hy⟩ := hsep x y hab
    obtain ⟨t, hc, he⟩ := hs.exists_componentOrbitClopen hi
    refine ⟨t, tᶜ, hc.isOpen, hc.isClosed.isOpen_compl, ?_, ?_, ?_, disjoint_compl_right⟩
    · rw [← he] at hx
      exact hx
    · rw [← he] at hy
      exact hy
    · simp
  let : TotallyDisconnectedSpace (orbitRel.Quotient G (ConnectedComponents X)) :=
    ⟨isTotallyDisconnected_of_isTotallySeparated h⟩
  exact componentOrbitMap_bijective

end MulAction
