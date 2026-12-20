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
# Discrete modules and characters over an adic ring

The additive characters of an adic module with values in discrete `ℚ/ℤ` are precisely
the characters killed by some power of the defining ideal. This identifies the primary
component used in adic character duality without imposing a global topology instance
on the rational circle. With the discrete topology on this component, scalar multiplication
is jointly continuous, as it is on any ideal-power torsion module.
-/

public section

open Submodule Filter Topology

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
    let f : M →+ AddCircle (1 : ℚ) := χ
    refine f.isLocallyConstant_of_isOpen_ker (f.ker.isOpen_of_mem_nhds (g := 0) ?_)
    exact I.hasBasis_nhds_zero_adicModule.mem_iff.mpr
      ⟨n, trivial, fun x hx ↦ (χ.mem_torsionBySet_iff_forall _).mp hn x hx⟩

/-- A discrete module over an adic ring has continuous scalar action if and only if
every element is killed by a power of the defining ideal. -/
theorem IsAdic.continuousSMul_iff_primaryComponent_eq_top [TopologicalSpace R]
    {I : Ideal R} (hI : IsAdic I) [TopologicalSpace M] [DiscreteTopology M] :
    ContinuousSMul R M ↔ I.primaryComponent M = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ (I.primaryComponent_mem M x).mpr ?_
    have h₀ := (continuous_id.smul continuous_const : Continuous fun a : R ↦ a • x)
    have hker := (isOpen_discrete ({0} : Set M)).preimage h₀
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (hker.mem_nhds (x := 0) (by simp))
    exact ⟨n, (mem_torsionBySet_iff _ _).mpr fun a ↦ hn a.property⟩
  · intro h
    refine ⟨continuous_prod_of_discrete_right.mpr fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem M x).mp (h ▸ mem_top)
    apply IsLocallyConstant.continuous
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a ↦ ?_
    refine (hI.hasBasis_nhds a).mem_iff.mpr ⟨n, trivial, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact (add_smul a b x).trans (by rw [(mem_torsionBySet_iff _ _).mp hn ⟨b, hb⟩, add_zero])
