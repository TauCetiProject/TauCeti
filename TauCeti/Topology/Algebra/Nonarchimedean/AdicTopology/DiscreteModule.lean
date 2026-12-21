/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Discrete modules over an adic ring

Continuity of scalar multiplication on a discrete module can be tested one element
at a time by checking whether its annihilator contains a power of the defining ideal.
-/

public section

open Submodule

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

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
