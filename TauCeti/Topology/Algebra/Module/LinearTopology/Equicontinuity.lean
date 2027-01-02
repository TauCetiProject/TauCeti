/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Equicontinuity
public import Mathlib.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.Equicontinuity

/-!
# Equicontinuity into a linearly topologized module

For a family of additive maps, it suffices to test the open submodules of the target.
This criterion applies in particular to maps into a vector space with an open-lattice
basis over a nonarchimedean field.
-/

public section

open Filter Set Topology

variable {R E F ι H : Type*} [Ring R] [AddGroup E] [AddCommGroup F] [Module R F]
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
    let P : AddSubgroup E := ⨅ i, L.toAddSubgroup.comap (f i : E →+ F)
    have hP : (P : Set E) = ⋂ i, (f i) ⁻¹' (L : Set F) := by
      simp only [P, AddSubgroup.coe_iInf, AddSubgroup.coe_comap, Submodule.coe_toAddSubgroup,
        AddMonoidHom.coe_ofClass]
    rw [← hP]
    apply P.isOpen_of_mem_nhds (g := 0)
    rw [hP]
    have h := (hf.equicontinuous 0).eventually_forall_apply_mem (hL.mem_nhds L.zero_mem)
    filter_upwards [h] with x hx
    exact mem_iInter.mpr hx
  · intro h
    apply uniformEquicontinuous_of_equicontinuousAt_zero f
    rw [hb.equicontinuousAt_iff_right]
    intro L hL
    filter_upwards [(h L hL).mem_nhds (by simp)] with x hx
    simpa using hx
