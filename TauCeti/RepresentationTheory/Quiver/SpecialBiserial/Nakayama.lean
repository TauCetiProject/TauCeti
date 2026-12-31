/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Nakayama
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Basis

/-!
# String presentations of Nakayama algebras

Left seriality gives at most one outgoing arrow at each vertex. Thus every relation
splits by source into relations on single branches. By
`TauCeti.PathAlgebra.ArrowTail.IsLongest.mem_span_zeroPaths_of_mem_span_ofArrow`,
these are spanned by zero paths. For a Nakayama algebra the incoming arrows also
satisfy the bound, giving a string presentation over any field.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11, Proposition (1),
  for the connected quiver criterion.
-/

public section

namespace TauCeti.IsAdmissibleIdeal

open PathAlgebra

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Every admissible presentation of a left serial bound quiver algebra has monomial
relations. -/
theorem isMonomialIdeal_of_isLeftSerial (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) : IsMonomialIdeal I := by
  have hout := hI.isLeftSerial_iff.mp h
  have hsucc : HasUniqueSuccessor I := by
    intro i j a
    have := hout j
    infer_instance
  have hspan : I.restrictScalars k ≤ Submodule.span k (zeroPaths I) := by
    refine restrictScalars_le_of_mem_span_ofArrow (fun i ↦ ?_) hI.le_arrowIdeal ?_ ?_
    · have := hout i
      exact ENat.card_le_one.trans one_le_two
    · intro i j a x hx hxi
      obtain ⟨p, hp⟩ := ArrowTail.exists_isLongest (hI.ofArrow_notMem a) hI.exists_ofPath_mem
      exact hp.mem_span_zeroPaths_of_mem_span_ofArrow hsucc hx hxi
    · intro i j l a b hne
      exact (hne (congrArg (Sigma.mk i) ((hout i).allEq ⟨j, a⟩ ⟨l, b⟩))).elim
  have hpaths :
      zeroPaths I ⊆ pathAlgebraBasis k Q '' {p | (ofPath p : pathAlgebra k Q) ∈ I} := by
    intro x hx
    obtain ⟨hxI, p, rfl⟩ := mem_zeroPaths_iff.mp hx
    exact ⟨p, hxI, by rw [coe_pathAlgebraBasis]⟩
  refine isMonomialIdeal_def.mpr ?_
  intro x hx p hp
  have hm := Submodule.span_mono hpaths (hspan ((Submodule.restrictScalars_mem k I x).mpr hx))
  exact (pathAlgebraBasis k Q).mem_span_image.mp hm (Finsupp.mem_support_iff.mpr hp)

/-- Every admissible presentation of a Nakayama algebra is a string presentation. -/
theorem isStringPresentation_of_isNakayama (hI : IsAdmissibleIdeal I)
    (h : IsNakayama (pathAlgebra k Q ⧸ I)) : IsStringPresentation I := by
  obtain ⟨hout, hin⟩ := forall_and.mp (hI.isNakayama_iff.mp h)
  have hs : IsSpecialBiserialPresentation I := {
    isAdmissibleIdeal := hI
    hasTwoBranches :=
      ⟨fun _ ↦ ENat.card_le_one.trans one_le_two, fun _ ↦ ENat.card_le_one.trans one_le_two⟩
    hasUniqueContinuation := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ }
  exact ⟨hs, hI.isMonomialIdeal_of_isLeftSerial h.isLeftSerial⟩

end TauCeti.IsAdmissibleIdeal
