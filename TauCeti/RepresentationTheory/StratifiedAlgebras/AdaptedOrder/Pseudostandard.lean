/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Pseudostandard

/-!
# Pseudostandards and simple quotients of standard kernels

For labelled projective covers, invertibility of the comparison at a label forces all
simple quotients of the corresponding standard kernel to have strictly higher labels.
The converse holds when this kernel has a coatomic submodule lattice, in particular
when it is finitely generated.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Definition 2.5 and Lemma 2.10. The comparison here works over arbitrary rings.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

variable [Preorder I] {D : LabelledCovers.{u, v} R I}

/-- If the simple quotients of the standard kernel are strictly higher, excluding only
strictly higher labels suffices at this label. -/
theorem isIso_pseudostandardComparison_of_forall_lt (i : I)
    [IsCoatomic (Submodule R (standardKernel D.P i))]
    (h : ∀ j, ∀ f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j, f ≠ 0 → i < j) :
    IsIso (pseudostandardComparison D.P i) := by
  refine (isIso_pseudostandardComparison_iff D.P i).2
    (le_antisymm (pseudostandardKernel_le_standardKernel D.P i) ?_)
  exact @le_standardKernel_of_forall_hom_ne_zero R _ I D (LE.ofLT I) i
    (standardKernel D.P i) _ (fun j f hf ↦ by
      simpa only [pseudostandard_le_iff, not_not] using h j f hf)

/-- Invertibility at `i` forces all simple quotients of its standard kernel to have
strictly higher labels. This implication needs no coatomicity. -/
theorem forall_lt_of_isIso_pseudostandardComparison (i : I)
    (h : IsIso (pseudostandardComparison D.P i)) :
    ∀ j, ∀ f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j, f ≠ 0 → i < j := by
  rw [← (isIso_pseudostandardComparison_iff D.P i).1 h]
  intro j f hf
  simpa only [pseudostandard_le_iff, not_not] using
    @not_le_of_standardKernel_hom_ne_zero R _ I D (LE.ofLT I) i j f hf

/-- **Pseudostandard criterion via simple quotients of standard kernels.** When the standard
kernels have coatomic submodule lattices, all comparisons are isomorphisms if and only if the
simple quotients of each standard kernel all have strictly higher labels. -/
theorem higherKernelHeads_iff_isIso_pseudostandardComparison (D : LabelledCovers.{u, v} R I)
    [∀ i, IsCoatomic (Submodule R (standardKernel D.P i))] :
    HigherKernelHeads D ↔ ∀ i, IsIso (pseudostandardComparison D.P i) := by
  rw [higherKernelHeads_def]
  exact forall_congr' fun i ↦ ⟨isIso_pseudostandardComparison_of_forall_lt (D := D) i,
    forall_lt_of_isIso_pseudostandardComparison (D := D) i⟩

end TauCeti.StratifiedAlgebras
