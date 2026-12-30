/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Nakayama
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.StringQuotient

/-!
# String presentations of Nakayama algebras

By `TauCeti.IsAdmissibleIdeal.isNakayama_iff`, at most one arrow enters and at most
one arrow leaves each vertex. This gives a special biserial presentation. A binomial
pair would require two distinct first arrows at the same vertex, so passing to
`TauCeti.PathAlgebra.stringIdeal` kills no additional paths. Thus the original relations
are monomial over any field.

## References

* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11, Proposition (1),
  for the connected quiver criterion.
* I. Assem, J. C. Bustamante and P. Le Meur, *Special biserial algebras with no outer
  derivations*, §1, for the string quotient construction.
-/

public section

namespace TauCeti.IsAdmissibleIdeal

open PathAlgebra

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Every admissible presentation of a Nakayama algebra is a string presentation. -/
theorem isStringPresentation_of_isNakayama (hI : IsAdmissibleIdeal I)
    (h : IsNakayama (pathAlgebra k Q ⧸ I)) : IsStringPresentation I := by
  obtain ⟨hout, hin⟩ := forall_and.mp (hI.isNakayama_iff.mp h)
  have hs : IsSpecialBiserialPresentation I := {
    isAdmissibleIdeal := hI
    hasTwoBranches :=
      ⟨fun _ ↦ ENat.card_le_one.trans one_le_two, fun _ ↦ ENat.card_le_one.trans one_le_two⟩
    hasUniqueContinuation := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ }
  have he : stringIdeal I = I := by
    refine le_antisymm (stringIdeal_le_iff.mpr ⟨zeroPaths_subset I, ?_⟩) hs.le_stringIdeal
    intro x y hp
    obtain ⟨i, j, l, a, b, _, _, hne, _⟩ := isBinomialPair_iff.mp hp
    exact (hne (congrArg (Sigma.mk i) ((hout i).allEq ⟨j, a⟩ ⟨l, b⟩))).elim
  exact ⟨hs, he ▸ isMonomialIdeal_stringIdeal I⟩

end TauCeti.IsAdmissibleIdeal
