/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Equicontinuity
public import Mathlib.Topology.Algebra.LinearTopology

/-!
# Equicontinuity into a linearly topologized module

For a family of additive maps, it suffices to test the open submodules of the target.
This criterion applies in particular to maps into a vector space with an open-lattice
basis over a nonarchimedean field.
-/

public section

open Filter Set Topology

variable {R E F ι H : Type*} [Ring R] [AddCommGroup E] [AddCommGroup F] [Module R F]
  [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
  [FunLike H E F] [AddMonoidHomClass H E F]

variable (R) in
/-- For additive maps to a linearly topologized module, uniform equicontinuity means
that the common inverse image of every open submodule is open. -/
theorem TauCeti.uniformEquicontinuous_iff_isOpen_iInter_preimage [IsLinearTopology R F]
    {f : ι → H} :
    UniformEquicontinuous ((↑) ∘ f) ↔ ∀ L : Submodule R F, IsOpen (L : Set F) →
      IsOpen (⋂ i, (f i) ⁻¹' (L : Set F)) := by
  have hb := (IsLinearTopology.hasBasis_open_submodule (M := F) R).uniformity_of_nhds_zero
  constructor
  · intro hf L hL
    have h := hb.equicontinuousAt_iff_right.mp (hf.equicontinuous 0) L hL
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [← map_add_left_nhds_zero, mem_map]
    filter_upwards [h] with y hy
    simp only [mem_iInter, mem_preimage, SetLike.mem_coe] at hx ⊢
    intro i
    rw [map_add]
    exact L.add_mem (hx i) (by simpa using hy i)
  · intro h
    apply uniformEquicontinuous_of_equicontinuousAt_zero f
    rw [hb.equicontinuousAt_iff_right]
    intro L hL
    filter_upwards [(h L hL).mem_nhds (by simp)] with x hx
    simpa using hx
