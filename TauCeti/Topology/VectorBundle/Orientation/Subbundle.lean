/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Subbundle
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Orientations read in the trivialization of a local frame

A continuous local frame `X` of a family `V` of subspaces of the fibres of a real vector bundle
(`TauCeti.IsSubbundleFrameOn`) gives a local trivialization of `V`, which sends a vector to its
coordinates in the frame (`TauCeti.IsSubbundleFrameOn.trivialization`). This file records that this
trivialization reads the orientation of the frame at each point as the standard orientation of the
coordinate space `ι → ℝ`
(`TauCeti.IsSubbundleFrameOn.mapOrientation_trivialization_basis_orientation`), since a basis read
in its own coordinates becomes the standard basis (`Module.Basis.orientation_map_equivFun`). So a
family of fibre orientations which, near each point, is the orientation of a local frame is locally
constant in the frame trivializations: this is how an orientation of a subbundle is built from
oriented local frames, for instance from frames adapted to a complex structure.
-/

public section

noncomputable section

open Bundle

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Π x, Submodule ℝ (E x)} {X : ι → Π x, E x}
  {U : Set B}

/-- The trivialization of a local frame reads the orientation of the frame as the standard
orientation of the coordinate space. -/
theorem IsSubbundleFrameOn.mapOrientation_trivialization_basis_orientation
    (hX : IsSubbundleFrameOn F V X U) (hU : IsOpen U) {x : B} (hx : x ∈ U) :
    letI := subbundleTopology F (F' := ι → ℝ) V
    (hX.trivialization hU).mapOrientation ι (by rwa [IsSubbundleFrameOn.trivialization_baseSet])
        (hX.basis hx).orientation =
      (Pi.basisFun ℝ ι).orientation := by
  let := subbundleTopology F (F' := ι → ℝ) V
  -- The trivialization is the coordinate map of the frame basis at `x`.
  have hL : (hX.trivialization hU).linearEquivAt ℝ x
      (by rwa [IsSubbundleFrameOn.trivialization_baseSet]) = (hX.basis hx).equivFun := by
    ext v
    rw [Trivialization.linearEquivAt_apply,
      IsSubbundleFrameOn.trivialization_apply hX hU (p := TotalSpace.mk' (ι → ℝ) x v) hx]
  rw [Trivialization.mapOrientation_apply, hL, Module.Basis.orientation_map_equivFun]

end TauCeti
