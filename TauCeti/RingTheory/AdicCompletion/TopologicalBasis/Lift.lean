/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Linear maps out of an adic topological basis

An arbitrary assignment of values in an adically complete module extends to a linear map
on the source module. For an endomorphism of an algebra, linearity over the base lets us
descend this construction modulo any scalar, even when the residue module is not known
to be complete.
-/

public section

namespace TauCeti.AdicBasis

variable {ι A : Type*} [CommRing A] {I : Ideal A}

/-- A family in an adically complete module determines a linear map on a module
with a topological basis. Only the target needs to be complete. -/
theorem exists_linearMap {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [IsAdicComplete I N]
    (c : AdicBasis ι I M) (f : ι → N) :
    ∃ g : M →ₗ[A] N, ∀ i, g (c.b i) = f i := by
  have hcont (n : ℕ) :
      Submodule.comap (Finsupp.linearCombination A c.b) (I ^ n • ⊤) ≤
        Submodule.comap (Finsupp.linearCombination A f) (I ^ n • ⊤) := by
    intro x hx
    rw [Submodule.mem_comap, Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun i _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
    have h := Submodule.smul_top_le_comap_smul_top (I ^ n) (c.coord i)
      (Submodule.mem_comap.mp hx)
    simpa only [Submodule.mem_comap, c.dual, Ideal.smul_eq_mul, Ideal.mul_top] using h
  obtain ⟨g, hg⟩ := I.exists_linearMap_comp_eq_of_comap_le
    (Finsupp.linearCombination A c.b) (Finsupp.linearCombination A f) c.dense
    (fun n ↦ ⟨n, hcont n⟩)
  exact ⟨g, fun i ↦ by simpa using LinearMap.congr_fun hg (Finsupp.single i 1)⟩

open Ideal

/-- Assigning arbitrary values to the basis vectors gives an endomorphism modulo
a scalar, taking each reduced vector to the class of its assigned value. -/
theorem exists_reduced_lift {B : Type*} [CommRing B] [Algebra A B] [IsAdicComplete I B]
    (c : AdicBasis ι I B) (d : A) (f : ι → B) :
    ∃ g : (B ⧸ span {algebraMap A B d}) →ₗ[A] (B ⧸ span {algebraMap A B d}),
      ∀ i, g (Ideal.Quotient.mk _ (c.b i)) = Ideal.Quotient.mk _ (f i) := by
  obtain ⟨g, hg⟩ := c.exists_linearMap f
  let J := (span {algebraMap A B d}).restrictScalars A
  have hJ : J ≤ J.comap g := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp hx
    change g (algebraMap A B d * y) ∈ span {algebraMap A B d}
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def, mem_span_singleton]
    exact dvd_mul_right _ _
  refine ⟨J.mapQ J g hJ, fun i ↦ ?_⟩
  rw [← hg]
  exact Submodule.mapQ_apply _ _ _ _

end TauCeti.AdicBasis
