/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Essential
import TauCeti.Order.Extension.UpperSet

/-!
# Final segments of linear presentations

The upper sets of the essential order are exactly the sets of labels that can come last
in a linear presentation of the same standard stratification. We use `essentialOrder`
through its characterization as the least adapted order preserving the labelled standards.
The linear presentation need only extend this least order.

This is the order-theoretic step in the criterion for an idempotent ideal to occur in
a standard stratification, applied to the support of the idempotent.

## References

* T. Conde and J. Külshammer,
  *Exact Borel subalgebras, idempotent quotients and idempotent subalgebras*,
  [proof of Theorem 3.6](https://arxiv.org/abs/2503.10461v2), (3) implies (2).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [r : PartialOrder I]
  {D : LabelledCovers.{u, v} R I} {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

/-- A set of labels is upper for the essential order exactly when it is a final segment
of some standardly stratified linear order with the same labelled standards. -/
theorem IsStandardlyStratified.isUpperSet_essentialOrder_iff_exists_linearOrder
    (h : IsStandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) [∀ i, Injective (E i)]
    (s : Set I) :
    (letI := essentialOrder hι; IsUpperSet s) ↔
      ∃ t : LinearOrder I, (letI := t.toPartialOrder; IsStandardlyStratified D) ∧
        (∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
          (letI := t.toLE; standardQuotient D.P i))) ∧ (letI := t.toLE; IsUpperSet s) := by
  have he := h.isAdapted.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι
  constructor
  · intro hs
    obtain ⟨t, ht, hst⟩ := hs.exists_linearOrder_extension (r := essentialOrder hι)
    rw [essentialOrder_le] at ht
    obtain ⟨ha, e⟩ := (he t.toPartialOrder).mp ht
    exact ⟨t, h.of_isAdapted_of_nonempty_iso_standardQuotient t.toPreorder ha e, e, hst⟩
  · rintro ⟨t, ht, e, hst⟩
    have hle := (he t.toPartialOrder).mpr
      ⟨IsPrestandardlyStratified.isAdapted (r := t.toPreorder) ht, e⟩
    rw [← essentialOrder_le (r := r) hι] at hle
    exact fun i j hij ↦ hst (hle i j hij)

end TauCeti.StratifiedAlgebras
