/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Flags
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Criterion

/-!
# Quasiheredity and the essential order

Among all partial orders, those presenting a given quasihereditary structure
are precisely the refinements of its essential order. The order may change
which labels are strictly higher, so transporting a kernel flag directly would
not suffice. Instead we transport unrestricted projective flags and use adaptedness.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9 and Lemma 2.18.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}

/-- The division condition is unchanged under labelled isomorphisms of standards.
Isomorphic quotients here have equal kernels inside their common projective. -/
theorem HasDivisionStandardEnds.of_iso [r : LE I] (h : HasDivisionStandardEnds D)
    (s : LE I) (e : ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
      (letI := s; standardQuotient D.P i))) :
    letI := s; HasDivisionStandardEnds D := by
  let := r
  apply (letI := s; hasDivisionStandardEnds_def D).mpr
  intro i
  have he : (letI := r; standardQuotient D.P i) = (letI := s; standardQuotient D.P i) :=
    congrArg (fun K : Submodule R (D.P i) ↦ ModuleCat.of R (D.P i ⧸ K))
      ((nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mp (e i))
  rw [← he]
  exact (hasDivisionStandardEnds_def D).mp h i

variable [r : PartialOrder I]

/-- Quasiheredity passes to any adapted presentation of the same standards. -/
theorem IsQuasihereditary.of_isAdapted_of_iso (h : IsQuasihereditary D)
    (s : PartialOrder I) (hs : letI := s.toPreorder; IsAdapted D)
    (e : ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
      (letI := s.toPreorder.toLE; standardQuotient D.P i))) :
    letI := s; IsQuasihereditary D := by
  let := r
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  exact (letI := s; isQuasihereditary_def D).mpr
    ⟨hp.of_isAdapted_of_iso s.toPreorder hs e, hd.of_iso s.toPreorder.toLE e⟩

/-- The projective flags in a quasihereditary presentation force adaptedness. -/
theorem IsQuasihereditary.isAdapted (h : IsQuasihereditary D) : IsAdapted D :=
  ((isQuasihereditary_def D).mp h).1.isAdapted

namespace IsQuasihereditary

variable (h : IsQuasihereditary D)
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}
  (hι : ∀ i, IsEssentialMono (ι i))
  [∀ i, Injective (E i)]

include h hι

/-- A partial order refines the essential order exactly when it is quasihereditary
and gives the same standard-filtered class for the chosen exact structure. -/
theorem essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_eq
    (B : ExactStructure (ModuleCat.{v} R)) (s : PartialOrder I) :
    essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔ (letI := s; IsQuasihereditary D) ∧
      B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ) := by
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  rw [h.isAdapted.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι s,
    hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D B s.toPreorder.toLE]
  simp only [Set.mem_univ, forall_const]
  exact ⟨fun ⟨hs, e⟩ ↦ ⟨h.of_isAdapted_of_iso s hs e, e⟩,
    fun ⟨hs, e⟩ ↦ ⟨IsQuasihereditary.isAdapted (r := s) hs, e⟩⟩

/-- The essential order presents a quasihereditary structure itself. -/
theorem isQuasihereditary_essentialOrder :
    letI := essentialOrder hι; IsQuasihereditary D :=
  ((h.essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_eq hι
    (ExactStructure.abelian _) (essentialOrder hι)).mp (essentialOrder_le hι).ge).1

/-- The essential relation is least among quasihereditary presentations with
the same standard-filtered class, hence is the unique minimal one. -/
theorem isLeast_essentialOrder (B : ExactStructure (ModuleCat.{v} R)) :
    IsLeast {t : I → I → Prop | ∃ s : PartialOrder I, t = s.le ∧
      (letI := s; IsQuasihereditary D) ∧ B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
        B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ)} (essentialOrder hι).le := by
  have he := h.essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_eq hι B
  refine ⟨⟨essentialOrder hι, rfl, (he _).mp (essentialOrder_le hι).ge⟩, ?_⟩
  rintro t ⟨s, rfl, hs⟩
  exact (essentialOrder_le (r := r) hι).le.trans ((he s).mpr hs)

end IsQuasihereditary

end TauCeti.StratifiedAlgebras
