/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Hom

/-!
# When the costandard is proper

At a singleton stratum the comparison is invertible exactly when the costandard
has division endomorphisms. This applies in particular to partial orders. For a
larger stratum, assume that no other label there represents the given simple.
Then maps to costandards at those other labels must also vanish. Neither
assertion requires finite length.

This dualizes the criterion for a standard to be proper in terms of its
endomorphisms and maps between distinct labels in its stratum
from [Tau Ceti #62448](https://github.com/TauCetiProject/TauCeti/pull/62448).

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), dual of Lemma 1.6.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i : I} [Simple (L i)]

/-- Characterisation by the diagonal and off-diagonal maps within a stratum.
Only the representatives in the stratum need to be distinguished from the given simple. -/
theorem isIso_properCostandardToCostandard_iff_forall_isIso_of_ne_zero_and_forall_eq_zero
    [Preorder I]
    (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)
    (ei : IsEssentialMono (ι i)) (hE : ∀ j, j ≤ i → i ≤ j → Injective (E j))
    (hL : ∀ j, j ≤ i → i ≤ j → j ≠ i → Simple (L j))
    (he : ∀ j, j ≤ i → i ≤ j → j ≠ i → IsEssentialMono (ι j))
    (hd : ∀ j, j ≤ i → i ≤ j → Nonempty (L i ≅ L j) → j = i) :
    IsIso (properCostandardToCostandard h) ↔
      (∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f) ∧
      ∀ j, j ≤ i → i ≤ j → j ≠ i → ∀ f : costandard E i ⟶ costandard E j, f = 0 := by
  have := hE i le_rfl le_rfl
  rw [isIso_properCostandardToCostandard_iff_forall_eq_zero_of_costandardLift_comp_eq_zero
      h hE,
    ← forall_eq_zero_of_costandardLift_comp_eq_zero_iff_forall_isIso_of_ne_zero h ei]
  constructor
  · intro ht
    refine ⟨ht i le_rfl le_rfl, fun j hji hij hj f ↦ ht j hji hij f ?_⟩
    have := hL j hji hij hj
    exact Limits.zero_of_comp_mono (costandardι E j)
      ((he j hji hij hj).hom_eq_zero_of_not_iso
        (fun e ↦ hj (hd j hji hij e)) _)
  · rintro ⟨ha, hb⟩ j hji hij f hf
    by_cases hj : j = i
    · subst j
      exact ha f hf
    · exact hb j hji hij hj f

/-- At a singleton stratum, the comparison is invertible exactly when every nonzero
endomorphism of the costandard is invertible. -/
theorem isIso_properCostandardToCostandard_iff_forall_isIso_of_ne_zero_of_singleton_stratum
    [Preorder I] (hsingle : ∀ j, j ≤ i → i ≤ j → j = i)
    (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)
    (ei : IsEssentialMono (ι i)) [Injective (E i)] :
    IsIso (properCostandardToCostandard h) ↔
      ∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f := by
  have hE (j : I) (hji : j ≤ i) (hij : i ≤ j) : Injective (E j) := by
    obtain rfl := hsingle j hji hij
    infer_instance
  rw [isIso_properCostandardToCostandard_iff_forall_isIso_of_ne_zero_and_forall_eq_zero
    h ei hE (fun j hji hij hj ↦ (hj (hsingle j hji hij)).elim)
    (fun j hji hij hj ↦ (hj (hsingle j hji hij)).elim) (fun j hji hij _ ↦ hsingle j hji hij)]
  exact and_iff_left (fun j hji hij hj ↦ (hj (hsingle j hji hij)).elim)

/-- For partial orders only the division condition survives. -/
theorem isIso_properCostandardToCostandard_iff_forall_isIso_of_ne_zero [PartialOrder I]
    (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)
    (ei : IsEssentialMono (ι i)) [Injective (E i)] :
    IsIso (properCostandardToCostandard h) ↔
      ∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f :=
  isIso_properCostandardToCostandard_iff_forall_isIso_of_ne_zero_of_singleton_stratum
    (fun _ hji hij ↦ le_antisymm hji hij) h ei

end TauCeti.StratifiedAlgebras
