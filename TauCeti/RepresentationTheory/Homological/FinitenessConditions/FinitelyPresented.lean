/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentedGroupResolution
public import TauCeti.RepresentationTheory.Homological.FinitenessConditions.Basic

/-!
# Finitely presented groups are of type `FP_2`

A group `G` is of type `FP_2` over a commutative ring `R` (`TauCeti.IsOfTypeFPn R G 2`) when the
trivial module `R` has a resolution by free `R[G]`-modules whose terms in degrees `0`, `1` and `2`
are finitely generated. This file shows that every finitely presented group is of type `FP_2`
over every `R`.

For a presentation `⟨S | rels⟩`, the cellular chains of the universal cover of the cellular
classifying space form a projective resolution of the trivial representation of
`PresentedGroup rels` (`TauCeti.cellularClassifyingSpaceResolution`), free in degree `n` on the
`n`-cells of the classifying space. In dimensions at most `2` these are the cells of the
presentation complex (`TauCeti.cellularClassifyingSpaceCellEquiv`): one vertex, one `1`-cell for
each generator and one `2`-cell for each relator; the cells attached afterwards to kill the higher
homotopy groups have dimension at least `3`. So for finitely many generators and relators the
terms of degree at most `2` are finitely generated, and
`CategoryTheory.ProjectiveResolution.isOfTypeFPn` applies.

## Main results

* `TauCeti.isOfTypeFPn_two_presentedGroup`: the group presented by finitely many generators and
  relators is of type `FP_2` over every `R`.
* `TauCeti.isOfTypeFPn_two_of_isFinitelyPresented`: a finitely presented group is of type `FP_2`
  over every `R`.

## References

* R. Bieri and B. Eckmann, *Groups with homological duality generalizing Poincaré duality*,
  Invent. Math. 20 (1973), §5, sequence (5.1).
* R. Bieri and B. Eckmann, *Finiteness properties of duality groups*, Comment. Math. Helv. 49
  (1974), §3.3.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Sections II.4 and VIII.5.
-/

public section

open Set Topology

namespace TauCeti

universe u

variable (R : Type u) [CommRing R]

/-- **A group with finitely many generators and relators is of type `FP_2`** over every
commutative ring: the cellular resolution of `⟨S | rels⟩` is free on one vertex, the generators
and the relators in degrees `0`, `1` and `2`. -/
theorem isOfTypeFPn_two_presentedGroup {S : Type u} [Finite S] (rels : Set (FreeGroup S))
    [Finite rels] : IsOfTypeFPn R (PresentedGroup rels) 2 := by
  refine (cellularClassifyingSpaceResolution rels R).isOfTypeFPn fun i hi ↦ ?_
  have hi : i ≤ 2 := by exact_mod_cast hi
  have : Finite (RelCWComplex.cell (univ : Set (PresentationComplex rels)) i) := by
    interval_cases i
    · infer_instance
    · exact .of_equiv _ (PresentationComplex.cellOneEquiv rels).symm
    · exact .of_equiv _ (PresentationComplex.cellTwoEquiv rels).symm
  have := Finite.of_equiv _ (cellularClassifyingSpaceCellEquiv rels hi).symm
  rw [cellularClassifyingSpaceResolution_complex]
  infer_instance

/-- **A finitely presented group is of type `FP_2`** over every commutative ring (Bieri–Eckmann
1974, §3.3; Brown, *Cohomology of Groups*, VIII.5). -/
theorem isOfTypeFPn_two_of_isFinitelyPresented (G : Type u) [Group G]
    [Group.IsFinitelyPresented G] : IsOfTypeFPn R G 2 := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  -- Move the presentation from the generators `Fin n` to `ULift (Fin n)`, in the universe of `G`.
  let f : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  have : Finite (FreeGroup.freeGroupCongr f '' s) := (hs.image _).to_subtype
  exact (isOfTypeFPn_two_presentedGroup R _).of_mulEquiv
    (e.trans (PresentedGroup.equivPresentedGroup s f)).symm

end TauCeti
