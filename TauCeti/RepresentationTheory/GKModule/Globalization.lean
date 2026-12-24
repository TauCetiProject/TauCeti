/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.RepresentationTheory.GKModule.Hom

/-!
# Realizing a (𝔤, K)-module in a normed representation

A globalization identifies the given module with the compact-finite
vectors of a representation of the full group. The compact action is
intertwined by construction. Agreement of the Lie action is tested by
differentiating the orbit in the ambient normed space.

For a real reductive group with maximal compact subgroup `K`, take
`𝔤` to be the complexified Lie algebra and `ι` its real inclusion.
Unitary globalizations and Banach globalizations impose further
conditions on the representation and its space.
-/

public section

open scoped ContDiff Manifold
open Manifold

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {Ad : Representation k K 𝔤} [Ad.IsLieAction]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module k W]

/-- The representation `π` of `G` globalizes `M` via the intertwiner `f`.
The map `ι` gives the chosen coordinates for the real Lie algebra of `G`.
The represented module consists of all the `K`-finite vectors. -/
structure IsGlobalization (M : GKModule Ad V) (ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤)
    (π : ContRepresentation k G W)
    (f : M.ρ.IntertwiningMap (π.restrict K.subtype).toRepresentation) : Prop where
  /-- The whole group acts continuously. -/
  continuous : Continuous fun p : G × W ↦ π p.1 p.2
  /-- The module embeds. -/
  injective : Function.Injective f
  /-- Its image is dense in the ambient space. -/
  dense : DenseRange f
  /-- Every compact-finite vector occurs. The converse follows from equivariance. -/
  surjOnKFinite : ∀ w, π.IsKFinite K w → ∃ v, f v = w
  /-- Each vector of the module has a smooth orbit. -/
  smooth : ∀ v, ContRepresentation.IsLieSmoothVector I π (f v)
  /-- Differentiating the orbit recovers the Lie action on the module. -/
  derivative : ∀ (X : GroupLieAlgebra I G) v,
    mfderiv I 𝓘(ℝ, W) (fun g ↦ π g (f v)) 1 X = f ⁅ι X, v⁆

variable {M : GKModule Ad V} {ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤} {π : ContRepresentation k G W}
  {f : M.ρ.IntertwiningMap (π.restrict K.subtype).toRepresentation}

namespace IsGlobalization

/-- The image is precisely the compact-finite submodule. -/
theorem range_eq (h : M.IsGlobalization ι π f) :
    LinearMap.range f.toLinearMap = π.kFiniteSubmodule K := by
  ext w
  rw [ContRepresentation.kFiniteSubmodule, Representation.mem_gFiniteSubmodule,
    LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    rw [Representation.IntertwiningMap.toLinearMap_apply]
    exact Representation.IsGFinite.map f (M.isGFinite v)
  · exact h.surjOnKFinite w

/-- Recover the given module from the compact-finite vectors as a vector space. -/
noncomputable def linearEquiv (h : M.IsGlobalization ι π f) : V ≃ₗ[k] π.kFiniteSubmodule K :=
  (LinearEquiv.ofInjective f.toLinearMap h.injective).trans (LinearEquiv.ofEq _ _ h.range_eq)

@[simp]
theorem linearEquiv_apply (h : M.IsGlobalization ι π f) (v : V) :
    (h.linearEquiv v : W) = f v := by
  simp [linearEquiv]

/-- The inverse equivalence sends a compact-finite vector to its unique preimage in `M`. -/
@[simp]
theorem apply_linearEquiv_symm (h : M.IsGlobalization ι π f) (w : π.kFiniteSubmodule K) :
    f (h.linearEquiv.symm w) = w := by
  rw [← h.linearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Every compact-finite vector of this globalization is smooth. -/
theorem isLieSmoothVector (h : M.IsGlobalization ι π f) {w : W} (hw : π.IsKFinite K w) :
    ContRepresentation.IsLieSmoothVector I π w := by
  obtain ⟨v, rfl⟩ := h.surjOnKFinite w hw
  exact h.smooth v

variable {U : Type*} [AddCommGroup U] [Module k U] [LieRingModule 𝔤 U] [LieModule k 𝔤 U]
  {N : GKModule Ad U}

/-- Changing the model of the module by a bijective morphism preserves globalization. -/
theorem comp (h : M.IsGlobalization ι π f) (e : N.Hom M) (he : Function.Bijective e) :
    N.IsGlobalization ι π (f.comp e.toIntertwiningMap) := by
  have heq : ⇑(f.comp e.toIntertwiningMap) = f ∘ e := by
    funext u
    simp only [Representation.IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap,
      Function.comp_apply]
  refine ⟨h.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact h.injective.comp he.1
  · rw [heq, DenseRange, Set.range_comp, he.2.range_eq, Set.image_univ]
    exact h.dense
  · intro w hw
    obtain ⟨v, hv⟩ := h.surjOnKFinite w hw
    obtain ⟨u, rfl⟩ := he.2 v
    exact ⟨u, by rw [heq, Function.comp_apply, hv]⟩
  · intro u
    rw [heq, Function.comp_apply]
    exact h.smooth (e u)
  · intro X u
    rw [heq]
    exact (h.derivative X (e u)).trans (congrArg f (e.map_lie (ι X) u).symm)

end IsGlobalization

end TauCeti.GKModule
