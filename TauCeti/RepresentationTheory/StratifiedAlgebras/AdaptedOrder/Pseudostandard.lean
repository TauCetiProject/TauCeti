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

For labelled projective covers the canonical epimorphisms from pseudostandards to
standards are isomorphisms precisely when all simple quotients of each standard kernel
have strictly higher labels, provided the kernels have coatomic submodule lattices.
This holds for finitely generated kernels.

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
theorem HigherKernelHeads.isIso_pseudostandardComparison (h : HigherKernelHeads D)
    (i : I) [IsCoatomic (Submodule R (standardKernel D.P i))] :
    IsIso (pseudostandardComparison D.P i) := by
  refine (isIso_pseudostandardComparison_iff D.P i).2
    (le_antisymm (pseudostandardKernel_le_standardKernel D.P i) ?_)
  exact @le_standardKernel_of_forall_hom_ne_zero R _ I D (LE.ofLT I) i
    (standardKernel D.P i) _ (fun j f hf ↦ not_not.mpr ((higherKernelHeads_def D).mp h i j f hf))

/-- Invertibility of the pseudostandard comparisons forces all simple quotients of the
standard kernels to have strictly higher labels. -/
theorem higherKernelHeads_of_isIso_pseudostandardComparison
    (h : ∀ i, IsIso (pseudostandardComparison D.P i)) : HigherKernelHeads D := by
  rw [higherKernelHeads_def]
  intro i j
  rw [← (isIso_pseudostandardComparison_iff D.P i).1 (h i)]
  intro f hf
  exact not_not.mp (@not_le_of_standardKernel_hom_ne_zero R _ I D (LE.ofLT I) i j f hf)

/-- **Pseudostandard criterion via simple quotients of standard kernels.** When the standard
kernels have coatomic submodule lattices, all comparisons are isomorphisms if and only if the
simple quotients of each standard kernel all have strictly higher labels. -/
theorem higherKernelHeads_iff_isIso_pseudostandardComparison (D : LabelledCovers.{u, v} R I)
    [∀ i, IsCoatomic (Submodule R (standardKernel D.P i))] :
    HigherKernelHeads D ↔ ∀ i, IsIso (pseudostandardComparison D.P i) :=
  ⟨fun h i ↦ h.isIso_pseudostandardComparison i,
    higherKernelHeads_of_isIso_pseudostandardComparison⟩

end TauCeti.StratifiedAlgebras
