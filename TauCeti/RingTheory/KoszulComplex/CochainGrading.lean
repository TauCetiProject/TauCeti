/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex
public import Mathlib.Algebra.DirectSum.Module

/-!
# Koszul cochains as a graded module

For a finite set of directions the cochains of all degrees form an
internal direct sum. The homogeneous component of a single monomial
has degree the cardinality of its index set.
-/

public section

open Finset

namespace TauCeti

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma single_mem_koszulCochainsInt (R : Type*) [Ring R] [Module R M] [DecidableEq ι]
    (S : Finset ι) (m : M) :
    Pi.single S m ∈ koszulCochainsInt R ι M (S.card : ℤ) := by
  rw [mem_koszulCochainsInt]
  intro T hT
  exact Pi.single_eq_of_ne (fun e : T = S ↦ hT (by rw [e])) _

theorem iSupIndep_koszulCochainsInt : iSupIndep (koszulCochainsInt R ι M) := by
  rw [iSupIndep_def]
  intro n
  refine Submodule.disjoint_def.mpr fun a ha hb ↦ funext fun S ↦ ?_
  by_cases h : (S.card : ℤ) = n
  · have he : (⨆ j, ⨆ (_ : j ≠ n), koszulCochainsInt R ι M j) ≤
        LinearMap.ker (LinearMap.proj S : (Finset ι → M) →ₗ[R] M) :=
      iSup_le fun j ↦ iSup_le fun hj b hbj ↦
        mem_koszulCochainsInt.mp hbj S (h ▸ Ne.symm hj)
    exact he hb
  · exact mem_koszulCochainsInt.mp ha S h

variable (R ι M) [Finite ι]

theorem iSup_koszulCochainsInt : iSup (koszulCochainsInt R ι M) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  refine top_unique fun a _ ↦ ?_
  rw [← univ_sum_single a]
  exact Submodule.sum_mem _ fun S _ ↦
    Submodule.mem_iSup_of_mem _ (single_mem_koszulCochainsInt R S (a S))

theorem isInternal_koszulCochainsInt : DirectSum.IsInternal (koszulCochainsInt R ι M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_koszulCochainsInt
    (iSup_koszulCochainsInt R ι M)

end TauCeti
