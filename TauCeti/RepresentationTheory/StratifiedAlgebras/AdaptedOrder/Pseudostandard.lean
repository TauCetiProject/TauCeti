/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic

/-!
# Pseudostandard quotients

The pseudostandard at a label excludes only the labels strictly above it. The usual
standard quotient also excludes incomparable labels, so it receives a canonical
epimorphism from the pseudostandard. The epimorphisms are isomorphisms precisely
when all simple quotients of each standard kernel have strictly higher labels,
provided their submodule lattices are coatomic. This holds for finitely generated kernels.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Definition 2.5 and Lemma 2.10. The comparison here works over arbitrary rings.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section Strict

variable [LT I] (P : I → ModuleCat.{v} R) (i : I)

/-- The pseudostandard kernel excludes exactly the strictly higher labels. -/
noncomputable abbrev pseudostandardKernel : Submodule R (P i) :=
  @standardKernel R _ I (LE.ofLT I) P i

/-- The pseudostandard kernel is the sum of traces from strictly higher labels. -/
theorem pseudostandardKernel_eq_traceFamily :
    pseudostandardKernel P i = Module.traceFamily R (fun j : {j // i < j} ↦ ↥(P j)) (P i) := by
  rw [pseudostandardKernel, @standardKernel_def R _ I (LE.ofLT I)]
  exact congrArg (fun p : I → Prop ↦ Module.traceFamily R (fun j : Subtype p ↦ ↥(P j)) (P i))
    (funext fun j ↦ propext (not_not (a := i < j)))

/-- The pseudostandard quotient uses the relation `j ↦ ¬ i < j` at the label `i`. -/
noncomputable abbrev pseudostandardQuotient : ModuleCat.{v} R :=
  @standardQuotient R _ I (LE.ofLT I) P i

/-- Projection from the module at a label to its pseudostandard quotient. -/
noncomputable abbrev pseudostandardQuotientπ : P i ⟶ pseudostandardQuotient P i :=
  @standardQuotientπ R _ I (LE.ofLT I) P i

end Strict

section Comparison

variable [Preorder I] (P : I → ModuleCat.{v} R) (i : I)

/-- Every strictly higher label is excluded in forming the standard quotient. -/
theorem pseudostandardKernel_le_standardKernel :
    pseudostandardKernel P i ≤ standardKernel P i :=
  standardKernel_le_of_le P (LE.ofLT I).le i fun _ h ↦ not_lt_of_ge h

/-- The canonical comparison from the pseudostandard to the standard quotient. -/
noncomputable def pseudostandardComparison : pseudostandardQuotient P i ⟶ standardQuotient P i :=
  ModuleCat.ofHom (Submodule.factor (pseudostandardKernel_le_standardKernel P i))

/-- The comparison is induced by the identity on the module at the chosen label. -/
@[simp]
theorem pseudostandardComparison_hom :
    (pseudostandardComparison P i).hom =
      Submodule.factor (pseudostandardKernel_le_standardKernel P i) := by
  rfl

/-- The comparison carries the pseudostandard projection to the standard projection. -/
@[reassoc (attr := simp)]
theorem pseudostandardQuotientπ_pseudostandardComparison :
    pseudostandardQuotientπ P i ≫ pseudostandardComparison P i = standardQuotientπ P i := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, pseudostandardComparison_hom, pseudostandardQuotientπ,
    @standardQuotientπ_hom R _ I (LE.ofLT I), standardQuotientπ_hom, Submodule.factor_comp_mk]

instance : Epi (pseudostandardComparison P i) :=
  epi_of_epi_fac (pseudostandardQuotientπ_pseudostandardComparison P i)

/-- The comparison is invertible exactly when the two trace kernels coincide. -/
theorem isIso_pseudostandardComparison_iff :
    IsIso (pseudostandardComparison P i) ↔ pseudostandardKernel P i = standardKernel P i := by
  constructor
  · intro h
    have hπ := congrArg (fun g : P i ⟶ standardQuotient P i ↦ LinearMap.ker g.hom)
      (pseudostandardQuotientπ_pseudostandardComparison P i)
    rw [ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot _
      ((ModuleCat.mono_iff_ker_eq_bot (pseudostandardComparison P i)).1 inferInstance),
      pseudostandardQuotientπ, @ker_standardQuotientπ R _ I (LE.ofLT I),
      ker_standardQuotientπ] at hπ
    exact hπ
  · intro h
    let e := @standardQuotientIsoOfKerEq R _ I (LE.ofLT I) P i _ (standardQuotientπ P i) _
      ((ker_standardQuotientπ P i).trans h.symm)
    have he : pseudostandardComparison P i = e.hom := by
      apply (cancel_epi (pseudostandardQuotientπ P i)).1
      rw [pseudostandardQuotientπ_pseudostandardComparison, pseudostandardQuotientπ,
        @standardQuotientπ_standardQuotientIsoOfKerEq_hom R _ I (LE.ofLT I)]
    rw [he]
    infer_instance

end Comparison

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
