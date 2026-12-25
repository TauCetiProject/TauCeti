/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Torsion
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuous characters of adic modules

The continuous additive characters of an adic module with values in discrete `ℚ/ℤ`
are precisely the characters killed by some power of the defining ideal.
This identifies the primary component used in adic character duality without imposing
a global topology instance on the rational circle.
-/

public section

open Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A character on an adic module is locally constant exactly when it belongs to
the ideal-power torsion of the character module. -/
theorem CharacterModule.isLocallyConstant_iff_mem_primaryComponent (χ : CharacterModule M)
    (I : Ideal R) :
    (letI := I.adicModuleTopology M; IsLocallyConstant χ) ↔
      χ ∈ I.primaryComponent (CharacterModule M) := by
  let := I.adicTopology
  let := I.adicModuleTopology M
  rw [I.primaryComponent_mem _ χ]
  constructor
  · intro h
    have h₀ := h.eventually_eq 0
    rw [map_zero] at h₀
    obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adicModule.mem_iff.mp h₀
    exact ⟨n, (χ.mem_torsionBySet_iff_forall _).mpr fun _ hx ↦ hn hx⟩
  · rintro ⟨n, hn⟩
    rw [← AddMonoidHom.coe_ofClass χ]
    refine (AddMonoidHom.ofClass χ).isLocallyConstant_of_isOpen_ker
      (AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_)
    refine I.hasBasis_nhds_zero_adicModule.mem_iff.mpr ⟨n, trivial, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass]
    exact (χ.mem_torsionBySet_iff_forall _).mp hn x hx
