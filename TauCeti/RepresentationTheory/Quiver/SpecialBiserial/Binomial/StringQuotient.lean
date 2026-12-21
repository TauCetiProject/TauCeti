/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.NormalForm

/-!
# The string quotient of a special biserial presentation

Killing both paths of each binomial relation gives the least two-sided monomial
ideal containing the original relations. The square of the arrow ideal is itself
monomial, so this operation preserves the upper bound in admissibility. Enlarging
the ideal can only remove surviving continuations.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1, for the quotient by the paths in binomial relations.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- Passing to a larger ideal can only remove possible successors and predecessors. -/
theorem HasUniqueContinuation.mono [Semiring k] {I J : Ideal (pathAlgebra k Q)}
    (h : HasUniqueContinuation I) (hle : I ≤ J) : HasUniqueContinuation J where
  successor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext ?_⟩
    have he := (h.successor a).allEq
      ⟨b.val, fun hb => b.property (hle hb)⟩ ⟨c.val, fun hc => c.property (hle hc)⟩
    exact Subtype.mk.inj he
  predecessor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext ?_⟩
    have he := (h.predecessor a).allEq
      ⟨b.val, fun hb => b.property (hle hb)⟩ ⟨c.val, fun hc => c.property (hle hc)⟩
    exact Subtype.mk.inj he

section Monomial

variable [CommRing k] {I J : Ideal (pathAlgebra k Q)} {x y : pathAlgebra k Q}

/-- A monomial ideal containing a binomial relation contains the first path.
The coefficient of this path is one since the two paths are distinct. -/
theorem IsBinomialPair.mem_of_isMonomialIdeal (h : IsBinomialPair I x y)
    (hJ : IsMonomialIdeal J) (hle : I ≤ J) : x ∈ J := by
  have := h.nontrivial
  obtain ⟨p, rfl⟩ := h.exists_path
  obtain ⟨q, rfl⟩ := h.symm.exists_path
  have hpq : p ≠ q := fun he => h.ne (congrArg ofPath he)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, c, hc⟩ := h
  apply hJ.mem_iff.mp (hle hc) p
  rw [map_sub, map_smul, sub_apply, smul_apply, ofPath_eq_single,
    ofPath_eq_single, pathAlgebraBasis_repr_single, pathAlgebraBasis_repr_single,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, smul_zero, sub_zero]
  exact one_ne_zero

/-- Kill all zero paths and both terms of each binomial relation. Symmetry of
binomial pairs allows us to list just the first terms. -/
@[expose] noncomputable def stringIdeal (I : Ideal (pathAlgebra k Q)) : Ideal (pathAlgebra k Q) :=
  (TwoSidedIdeal.span (zeroPaths I ∪ {x | ∃ y, IsBinomialPair I x y})).asIdeal

instance (I : Ideal (pathAlgebra k Q)) : (stringIdeal I).IsTwoSided := by
  unfold stringIdeal
  infer_instance

/-- Every path in a surviving binomial pair vanishes in the string quotient. -/
theorem IsBinomialPair.mem_stringIdeal (h : IsBinomialPair I x y) : x ∈ stringIdeal I :=
  TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Or.inr ⟨y, h⟩))

/-- The generators of the string ideal are paths. -/
theorem isMonomialIdeal_stringIdeal (I : Ideal (pathAlgebra k Q)) :
    IsMonomialIdeal (stringIdeal I) := by
  have hs : zeroPaths I ∪ {x | ∃ y, IsBinomialPair I x y} ⊆
      Set.range (ofPath : Quiver.TotalPath Q → pathAlgebra k Q) := by
    rintro x (⟨_, p, rfl⟩ | ⟨y, h⟩)
    · exact ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := h.exists_path
      exact ⟨p, rfl⟩
  unfold stringIdeal
  rw [← Set.image_preimage_eq_of_subset hs]
  exact isMonomialIdeal_span _

/-- Any two-sided monomial ideal containing the original relations must contain
the string ideal, independently of the special biserial hypotheses. -/
theorem IsMonomialIdeal.stringIdeal_le [J.IsTwoSided] (hJ : IsMonomialIdeal J)
    (hle : I ≤ J) : stringIdeal I ≤ J := by
  apply le_trans (TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_))
    (Ideal.asIdeal_toTwoSided J).le
  rintro x (⟨hx, _⟩ | ⟨y, h⟩)
  · exact Ideal.mem_toTwoSided.mpr (hle hx)
  · exact Ideal.mem_toTwoSided.mpr (h.mem_of_isMonomialIdeal hJ hle)

end Monomial

namespace IsSpecialBiserialPresentation

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
  (h : IsSpecialBiserialPresentation I)

include h

/-- Normalization ensures that killing both paths of each pair kills all relations. -/
theorem le_stringIdeal : I ≤ stringIdeal I := by
  rw [← Submodule.restrictScalars_le k, ← h.span_relations, Submodule.span_le]
  rintro x (hx | ⟨u, v, huv, c, rfl, _⟩)
  · exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Or.inl hx))
  · exact (stringIdeal I).sub_mem huv.mem_stringIdeal
      (Submodule.smul_of_tower_mem _ (c : k) huv.symm.mem_stringIdeal)

/-- The string ideal is the least two-sided monomial ideal containing the relations. -/
theorem isLeast_stringIdeal :
    IsLeast {J : Ideal (pathAlgebra k Q) | I ≤ J ∧ J.IsTwoSided ∧ IsMonomialIdeal J}
      (stringIdeal I) := by
  refine ⟨⟨h.le_stringIdeal, inferInstance, isMonomialIdeal_stringIdeal I⟩, ?_⟩
  rintro J ⟨hle, htwo, hJ⟩
  exact hJ.stringIdeal_le hle

/-- The enlarged relations give an admissible string presentation on the same quiver. -/
theorem isStringPresentation_stringIdeal : IsStringPresentation (stringIdeal I) := by
  obtain ⟨n, hn⟩ := h.isAdmissibleIdeal.exists_arrowIdeal_pow_le
  have hsq := (isMonomialIdeal_arrowIdeal_pow k Q 2).stringIdeal_le
    h.isAdmissibleIdeal.le_arrowIdeal_sq
  exact ⟨⟨⟨⟨n, hn.trans h.le_stringIdeal⟩, hsq⟩, h.hasTwoBranches,
    h.hasUniqueContinuation.mono h.le_stringIdeal⟩, isMonomialIdeal_stringIdeal I⟩

end IsSpecialBiserialPresentation

end TauCeti.PathAlgebra
