/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
public import TauCeti.RepresentationTheory.Quiver.TitsRootSystem
public import TauCeti.RepresentationTheory.Species.SimplyLaced.Basic

/-!
# Counting simply laced branches

For a positive definite Tits form, the coordinate base of the Tits root system
identifies its positive roots with the branches of any simply laced labeling.
When the underlying graph is connected, the root system is irreducible, so the
rank and Coxeter number of its Dynkin type determine the branch count.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, Theorem 1, p. 237 (simply laced case).
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph.IsSimplyLacedLabeling

universe u v

variable {V : Type u} [q : _root_.Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
  [DecidableEq V] {G : LabeledGraph V}

/-- For a positive definite Tits form, the integral vectors of the positive roots
of the Tits base are precisely the branches. -/
theorem image_val_posRoots (h : G.IsSimplyLacedLabeling q) (hpd : (titsForm V).PosDef) :
    Subtype.val '' posRoots (titsRootPairing V hpd) (titsRootBase V hpd) = G.branchSystem := by
  rw [h.branchSystem_eq hpd]
  ext d
  simp [Set.mem_image, Subtype.exists, titsRootBase, and_comm, and_left_comm]

/-- For a connected simply laced quiver with positive definite Tits form, twice the
number of branches is the number of vertices times the Coxeter number. -/
theorem two_mul_ncard_branchSystem_eq_card_mul_coxeterNumber (h : G.IsSimplyLacedLabeling q)
    (hpd : (titsForm V).PosDef) (hconn : (Quiver.underlyingGraph V).Connected) :
    letI := ((titsForm_posDef_iff_posDef_toMatrix V).mp hpd).finite_normTwoShell.to_subtype
    letI := isIrreducible_titsRootPairing V hpd hconn
    2 * G.branchSystem.ncard =
      Fintype.card V * (classifiedDynkinType (titsRootBase V hpd)).coxeterNumber := by
  have := ((titsForm_posDef_iff_posDef_toMatrix V).mp hpd).finite_normTwoShell.to_subtype
  have := isIrreducible_titsRootPairing V hpd hconn
  rw [← h.image_val_posRoots hpd, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [Fintype.card_congr (titsRootBaseEquiv V hpd), Fintype.card_coe, two_mul_ncard_posRoots]
  exact (hasCartanType_classifiedDynkinType _).natCard_eq_card_support_mul_coxeterNumber
    (valid_classifiedDynkinType _)

end TauCeti.DimensionSequence.LabeledGraph.IsSimplyLacedLabeling
