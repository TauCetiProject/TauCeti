/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FiniteIndex

/-!
# Splitting the finite-index induction counit

The index identity gives a section of the induction counit when the index is invertible.
-/

public section

open CategoryTheory

namespace TauCeti.Rep

open _root_.Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

open Classical in
/-- The induction–restriction counit splits when the index is a unit in the coefficient ring.
The section is the unit of restriction–induction divided by the index. -/
noncomputable def indResAdjunctionCounitSplitEpi (A : Rep.{u} k G)
    (h : IsUnit (S.index : k)) : SplitEpi ((indResAdjunction k S.subtype).counit.app A) :=
  ⟨(↑(h.unit⁻¹) : k) • (resIndAdjunction.{u, u, u} k S).unit.app A, by
    rw [Rep.smul_comp, resIndAdjunction_unit_app_comp_indResAdjunction_counit_app,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
    have hi : (↑(h.unit⁻¹) : k) * (S.index : k) = 1 := h.unit.inv_val
    rw [hi, one_smul]
    rfl⟩

/-- The counit of induction and restriction is split epic if the index is a unit. -/
theorem isSplitEpi_indResAdjunction_counit_app (A : Rep.{u} k G)
    (h : IsUnit (S.index : k)) : IsSplitEpi ((indResAdjunction k S.subtype).counit.app A) :=
  IsSplitEpi.mk' (indResAdjunctionCounitSplitEpi S A h)

end TauCeti.Rep
