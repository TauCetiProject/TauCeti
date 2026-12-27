/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Essential

/-!
# Quasiheredity and the essential order

Quasiheredity passes to every adapted order with the same labelled standards.
The essential order is the least presentation of the structure. Its refinements
are exactly the quasihereditary orders with the same standard-filtered class.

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

variable [r : PartialOrder I]

/-- Quasiheredity passes to any adapted presentation of the same standards. -/
theorem IsQuasihereditary.of_isAdapted_of_nonempty_iso_standardQuotient (h : IsQuasihereditary D)
    (s : PartialOrder I) (hs : letI := s.toPreorder; IsAdapted D)
    (e : ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
      (letI := s.toPreorder.toLE; standardQuotient D.P i))) :
    letI := s; IsQuasihereditary D := by
  let := r
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  exact (letI := s; isQuasihereditary_def D).mpr
    ⟨hp.of_isAdapted_of_nonempty_iso_standardQuotient s.toPreorder hs e,
      hd.of_nonempty_iso_standardQuotient s.toPreorder.toLE e⟩

namespace IsQuasihereditary

open IsStandardlyStratified

variable (h : IsQuasihereditary D)
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}
  (hι : ∀ i, IsEssentialMono (ι i))
  [∀ i, Injective (E i)]

include h hι

/-- A partial order refines the essential order exactly when it is quasihereditary
and gives the same standard-filtered class for the chosen exact structure. -/
theorem essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_standardObjects_eq
    (B : ExactStructure (ModuleCat.{v} R)) (s : PartialOrder I) :
    essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔ (letI := s; IsQuasihereditary D) ∧
      B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ) := by
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  obtain ⟨hp, hd⟩ := (isQuasihereditary_def D).mp h
  rw [essentialLE_le_iff_isStandardlyStratified_and_hasFiniteFlag_standardObjects_eq
    (r := r) hp hι B s]
  refine ⟨fun ⟨hs, he⟩ ↦ ⟨?_, he⟩, fun ⟨hs, he⟩ ↦
    ⟨((letI := s; isQuasihereditary_def D).mp hs).1, he⟩⟩
  rw [hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D B s.toPreorder.toLE] at he
  exact (letI := s; isQuasihereditary_def D).mpr
    ⟨hs, hd.of_nonempty_iso_standardQuotient s.toPreorder.toLE (fun i ↦ he i (Set.mem_univ _))⟩

/-- The essential order presents a quasihereditary structure itself. -/
theorem isQuasihereditary_essentialOrder :
    letI := essentialOrder hι; IsQuasihereditary D :=
  ((h.essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_standardObjects_eq hι
    (ExactStructure.abelian _) (essentialOrder hι)).mp (essentialOrder_le hι).ge).1

/-- The essential relation is least among quasihereditary presentations with
the same standard-filtered class, hence is the unique minimal one. -/
theorem isLeast_essentialOrder (B : ExactStructure (ModuleCat.{v} R)) :
    IsLeast {t : I → I → Prop | ∃ s : PartialOrder I, t = s.le ∧
      (letI := s; IsQuasihereditary D) ∧ B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
        B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ)} (essentialOrder hι).le := by
  have he := h.essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_standardObjects_eq hι B
  refine ⟨⟨essentialOrder hι, rfl, (he _).mp (essentialOrder_le hι).ge⟩, ?_⟩
  rintro t ⟨s, rfl, hs⟩
  exact (essentialOrder_le (r := r) hι).le.trans ((he s).mpr hs)

end IsQuasihereditary

end TauCeti.StratifiedAlgebras
