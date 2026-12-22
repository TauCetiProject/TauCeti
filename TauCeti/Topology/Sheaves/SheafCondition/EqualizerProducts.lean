/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Sections of a sheaf over a disjoint union of opens

For a family of pairwise disjoint opens `U i` with union `V`, restriction identifies the sections
of a sheaf over `V` with the product of its sections over the `U i`
(`TopCat.Sheaf.isIso_pi_lift_map_of_pairwise_disjoint`), in any category with products. This
extends Mathlib's `TopCat.Sheaf.isProductOfDisjoint`, which treats two opens, to families of any
size. The sheaf condition in the form `TopCat.Presheaf.IsSheafEqualizerProducts` exhibits `F(V)`
as the equalizer of two maps `∏ F(U i) ⟶ ∏ F(U i ⊓ U j)`, and these maps agree: on a factor with
`i = j` both restrict along the same inclusion, and a factor with `i ≠ j` is the sections over
the empty open, a terminal object (`TopCat.Sheaf.isTerminalOfEqEmpty`).

A finite intersection of members of an open cover that is split into pairwise disjoint pieces is
the disjoint union of the corresponding intersections of the pieces, so this is what makes such a
splitting invisible to the Čech complex of a sheaf.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe w

namespace TopCat.Sheaf

variable {X : TopCat.{w}}

/-- **Sections over a disjoint union.** For a sheaf `F` with values in a category with products,
a family `U` of pairwise disjoint opens and an open `V` which is their union, restriction
identifies `F(V)` with the product of the `F(U i)`. -/
theorem isIso_pi_lift_map_of_pairwise_disjoint {C : Type*} [Category* C] [HasProducts.{w} C]
    (F : X.Sheaf C) {ι : Type w} {U : ι → Opens X}
    (hU : _root_.Pairwise fun i j ↦ Disjoint (U i) (U j)) {V : Opens X}
    (hle : ∀ i, U i ≤ V) (hV : V ≤ iSup U) :
    IsIso (Pi.lift fun i ↦ F.obj.map (homOfLE (hle i)).op) := by
  obtain rfl : V = iSup U := le_antisymm hV (iSup_le hle)
  have hlim := ((TopCat.Presheaf.isSheaf_iff_isSheafEqualizerProducts F.obj).1 F.property U).some
  -- the two maps of the equalizer agree: on a factor `(i, i)` they restrict along the same
  -- inclusion, and a factor `(i, j)` with `i ≠ j` is a terminal object
  have hw : TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes F.obj U =
      TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes F.obj U := by
    refine Pi.hom_ext _ _ fun ⟨i, j⟩ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp only [TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes,
        TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes, Pi.lift_comp_π]
      congr 2
    · exact (F.isTerminalOfEqEmpty (hU hij).eq_bot).hom_ext _ _
  have := isIso_limit_cone_parallelPair_of_eq hw hlim
  rw [TopCat.Presheaf.SheafConditionEqualizerProducts.fork_ι,
    TopCat.Presheaf.SheafConditionEqualizerProducts.res] at this
  exact this

end TopCat.Sheaf
