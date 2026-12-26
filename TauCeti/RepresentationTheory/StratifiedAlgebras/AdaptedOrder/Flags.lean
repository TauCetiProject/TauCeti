/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Comparison

/-!
# Filtered classes of adapted orders

For any fixed exact structure, either filtered class determines the essential order
among adapted partial orders.
Together with the labelled comparisons in the essential order construction, this
identifies the equivalence relations given by standards, costandards, their respective
filtered classes and the essential order.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9 and Lemma 2.18 (1)–(5).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras.IsAdapted

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))
  [∀ i, Injective (E i)] [r : PartialOrder I] (h : IsAdapted D)
  (B : ExactStructure (ModuleCat.{v} R)) (s : PartialOrder I)
  (hs : (letI := s.toPreorder; IsAdapted D))

include h hs

/-- Two adapted orders have the same essential order exactly when they admit the same
standard-filtered modules. -/
theorem essentialOrder_eq_iff_hasFiniteFlag_standardObjects_eq :
    essentialOrder (r := r) hι = essentialOrder (r := s) hι ↔
      B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ) := by
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  rw [h.essentialOrder_eq_iff_nonempty_iso_standardQuotient hι s hs,
    hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D B s.toPreorder.toLE]
  simp only [Set.mem_univ, forall_const]

/-- Two adapted orders have the same essential order exactly when they admit the same
costandard-filtered modules. -/
theorem essentialOrder_eq_iff_hasFiniteFlag_costandardObjects_eq :
    essentialOrder (r := r) hι = essentialOrder (r := s) hι ↔
      B.hasFiniteFlag (letI := r; costandardObjects E Set.univ) =
      B.hasFiniteFlag (letI := s; costandardObjects E Set.univ) := by
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  rw [h.essentialOrder_eq_iff_nonempty_iso_costandard hι s hs,
    hasFiniteFlag_costandardObjects_eq_iff (r := r.toPreorder.toLE) D.distinct hι B
      s.toPreorder.toLE (fun i _ ↦ inferInstance)]
  simp only [Set.mem_univ, forall_const]

end TauCeti.StratifiedAlgebras.IsAdapted
