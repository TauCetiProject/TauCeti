/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Pseudocostandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Refinement

/-!
# Proper costandards under refinement of an adapted preorder

Suppose the source preorder is adapted and the ambient modules at a label and at incomparable
labels are essential extensions of their simples. At strictly higher labels suppose the
ambient modules are injective and contain their simples. If maps to those higher modules
kill the marked image, a refinement preserving strict comparisons preserves the proper
costandard at the label.

Consequently two adapted partial orders with the same labelled standards have the same proper
costandards, as submodules of the chosen envelopes.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}
  {D : LabelledCovers.{u, v} R I} {L E : I → ModuleCat.{v} R} {ι : ∀ i, L i ⟶ E i}

/-- Suppose the source preorder is adapted. At `i` and incomparable labels assume essential
extensions of the corresponding simples, and at strictly higher labels assume injective
modules containing their simples. If every map from `E i` to a strictly higher ambient module
kills the mark at `i`, a refinement preserving strict comparisons leaves the proper costandard
at `i` unchanged. When the marks are essential embeddings of the labelled simples at every
label, `socle_comp_eq_zero_of_not_le` supplies this vanishing. -/
theorem IsAdapted.properCostandardSubmodule_eq_of_le_of_lt_le [r : Preorder I]
    (h : IsAdapted D) (i : I)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hess : ∀ j, ¬ j ≤ i → ¬ i ≤ j → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hmono : ∀ j, i < j → ∃ t : D.L j ⟶ E j, Mono t)
    (hE : ∀ j, i < j → Injective (E j))
    (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt)
    (hι : ∀ j, r.lt i j → ∀ f : E i ⟶ E j, ι i ≫ f = 0) :
    @properCostandardSubmodule R _ I r.toLT L E ι i =
      @properCostandardSubmodule R _ I s.toLT L E ι i := by
  have := h.isIso_pseudocostandardComparison (r := r) i hu hess hmono hE
  exact properCostandardSubmodule_eq_of_isIso_pseudocostandardComparison (r := r) ι i s.lt
    (fun j hj ↦ hlt j i hj) (fun j hij hji ↦ ((s.lt_iff_le_not_ge j i).mp hji).2 (hle i j hij)) hι

/-- Adapted partial orders with isomorphic standards at each label have the same proper
costandards, as submodules of the chosen envelopes. -/
theorem IsAdapted.properCostandardSubmodule_eq_of_nonempty_iso_standardQuotient
    [∀ i, Injective (E i)] {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))
    (r s : PartialOrder I) (hr : letI := r.toPreorder; IsAdapted D)
    (hs : letI := s.toPreorder; IsAdapted D)
    (e : ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
      (letI := s.toPreorder.toLE; standardQuotient D.P i))) (i : I) :
    (letI := r; properCostandardSubmodule ι i) = (letI := s; properCostandardSubmodule ι i) := by
  have step (q t : PartialOrder I) (hq : letI := q.toPreorder; IsAdapted D) (hle : q.le ≤ t.le) :
      (letI := q; properCostandardSubmodule ι i) = (letI := t; properCostandardSubmodule ι i) := by
    have hlt : q.lt ≤ t.lt := fun j k hjk ↦
      (letI := t; lt_of_le_of_ne (hle j k (letI := q; hjk.le)) (letI := q; hjk.ne))
    have : Std.Refl q.le := ⟨q.le_refl⟩
    exact IsAdapted.properCostandardSubmodule_eq_of_le_of_lt_le (r := q.toPreorder) hq i (hι i)
      (fun j _ _ ↦ ⟨ι j, hι j⟩) (fun j _ ↦ ⟨ι j, (hι j).mono⟩) (fun _ _ ↦ inferInstance)
      t.toPreorder hle hlt
      fun j hj ↦ socle_comp_eq_zero_of_not_le hι (r := q.toLE) i j (letI := q; hj.not_ge)
  -- Both orders refine their common essential order.
  have h := (IsAdapted.essentialOrder_eq_iff_nonempty_iso_standardQuotient
    (r := r) hι hr s hs).mpr e
  have hr' := IsAdapted.isAdapted_essentialOrder (r := r) hι hr
  refine (step (essentialOrder (r := r) hι) r hr' ?_).symm.trans
    (step (essentialOrder (r := r) hι) s hr' ?_)
  · rw [essentialOrder_le]
    exact essentialLE_le (r := r.toPreorder) hι
  · rw [h, essentialOrder_le]
    exact essentialLE_le (r := s.toPreorder) hι

end TauCeti.StratifiedAlgebras
