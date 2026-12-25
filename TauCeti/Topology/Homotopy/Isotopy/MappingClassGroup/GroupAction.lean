/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.PathConnected

/-!
# Ambient isotopies along paths in a group acting on a space

Let a group `G` with continuous inversion act continuously on a space `Y`. A path `γ` in `G` from
`1` to `g` moves `Y` by the ambient isotopy `(t, y) ↦ γ t • y` (`TauCeti.AmbientIsotopy.ofPath`),
whose level preserving total map has inverse `(t, y) ↦ (γ t)⁻¹ • y`. Its final homeomorphism is
`y ↦ g • y`. So the action of every element of the identity path component of `G` is in `Homeo₀(Y)`
(`TauCeti.smul_mem_ambientIsotopicToIdSubgroup`); for instance every rotation of the circle is
ambient isotopic to the identity.

## Main definitions

* `TauCeti.AmbientIsotopy.ofPath`: the ambient isotopy moving `Y` along a path in `G`.

## Main results

* `TauCeti.AmbientIsotopy.finalHomeomorph_ofPath`: its final homeomorphism is the action of the
  end point.
* `TauCeti.smul_mem_ambientIsotopicToIdSubgroup`: the action of an element joined to `1` is
  ambient isotopic to the identity.
-/

public section

open unitInterval

namespace TauCeti

variable {G Y : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

namespace AmbientIsotopy

/-- The ambient isotopy `(t, y) ↦ γ t • y` moving `Y` along a path `γ` from `1` in a group acting
continuously on `Y`. -/
def ofPath {g : G} (γ : Path 1 g) : AmbientIsotopy Y :=
  ofContinuousFamily (fun t ↦ Homeomorph.smul (γ t))
    ((γ.continuous.comp continuous_fst).smul continuous_snd)
    ((γ.continuous.comp continuous_fst).inv.smul continuous_snd)
    (Homeomorph.ext fun y ↦ by simp)

@[simp]
theorem ofPath_apply {g : G} (γ : Path 1 g) (p : I × Y) :
    (ofPath γ : AmbientIsotopy Y).toContinuousMap p = γ p.1 • p.2 :=
  ofContinuousFamily_apply _ _ _ _ p.1 p.2

/-- The time-`t` homeomorphism of the ambient isotopy along `γ` is the action of `γ t`. -/
@[simp]
theorem homeomorph_ofPath {g : G} (γ : Path 1 g) (t : I) :
    (ofPath γ : AmbientIsotopy Y).homeomorph t = Homeomorph.smul (γ t) :=
  homeomorph_ofContinuousFamily _ _ _ _ t

/-- The final homeomorphism of the ambient isotopy along a path from `1` to `g` is the action
of `g`. -/
@[simp]
theorem finalHomeomorph_ofPath {g : G} (γ : Path 1 g) :
    (ofPath γ : AmbientIsotopy Y).finalHomeomorph = Homeomorph.smul g := by
  calc
    (ofPath γ : AmbientIsotopy Y).finalHomeomorph = Homeomorph.smul (γ 1) :=
      finalHomeomorph_ofContinuousFamily _ _ _ _
    _ = Homeomorph.smul g := congrArg Homeomorph.smul γ.target

end AmbientIsotopy

/-- **Elements joined to the identity act by ambient isotopic homeomorphisms.** If `g` lies in the
path component of `1` in a group with continuous inversion acting continuously on `Y`, then
`y ↦ g • y` is in `Homeo₀(Y)`. -/
theorem smul_mem_ambientIsotopicToIdSubgroup {g : G} (hg : Joined 1 g) :
    (Homeomorph.smul g : Y ≃ₜ Y) ∈ ambientIsotopicToIdSubgroup Y :=
  mem_ambientIsotopicToIdSubgroup.2
    ⟨AmbientIsotopy.ofPath hg.somePath, AmbientIsotopy.finalHomeomorph_ofPath _⟩

/-- In a path-connected group with continuous inversion acting continuously on `Y`, the action of
every element is in `Homeo₀(Y)`. -/
theorem smul_mem_ambientIsotopicToIdSubgroup_of_pathConnectedSpace [PathConnectedSpace G]
    (g : G) : (Homeomorph.smul g : Y ≃ₜ Y) ∈ ambientIsotopicToIdSubgroup Y :=
  smul_mem_ambientIsotopicToIdSubgroup (PathConnectedSpace.joined 1 g)

end TauCeti
