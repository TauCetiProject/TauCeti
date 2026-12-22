/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Perfect

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Density of algebraically independent assignments

Over a countable coefficient ring embedded in a perfect T1 topological domain, the
algebraically independent assignments of countably many variables are dense whenever the
assignment space is Baire. This permits algebraic independence under open conditions on evaluations.
-/

public section

open Set

namespace TauCeti

/-- Algebraically independent assignments over a countable coefficient ring form a dense set
in a Baire space of assignments of countably many variables. -/
theorem dense_setOf_algebraicIndependent {ι R E : Type*} [Countable ι]
    [CommRing R] [Countable R] [CommRing E] [IsDomain E] [Algebra R E]
    [FaithfulSMul R E] [TopologicalSpace E] [T1Space E] [PerfectSpace E]
    [IsTopologicalRing E] [BaireSpace (ι → E)] :
    Dense {x : ι → E | AlgebraicIndependent R x} := by
  let U (p : {p : MvPolynomial ι R // p ≠ 0}) : Set (ι → E) :=
    {x | MvPolynomial.eval x (p.val.map (algebraMap R E)) ≠ 0}
  have hU (p) : IsOpen (U p) :=
    (isOpen_compl_singleton (x := (0 : E))).preimage (MvPolynomial.continuous_eval _)
  have hd (p) : Dense (U p) :=
    MvPolynomial.dense_setOf_eval_ne_zero _
      (fun h ↦ p.property (MvPolynomial.map_injective _
        (FaithfulSMul.algebraMap_injective R E) (h.trans (map_zero _).symm)))
  refine (dense_iInter_of_Gδ (fun p ↦ (hU p).isGδ) hd).mono fun x hx ↦ ?_
  apply algebraicIndependent_iff_injective_aeval.2
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  apply (mem_iInter.1 hx ⟨p, hne⟩)
  rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] at hp

end TauCeti
