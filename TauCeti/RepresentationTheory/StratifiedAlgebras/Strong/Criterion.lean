/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic
import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Module.ProjectiveCover.Decomposition
import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison

/-!
# Recognition of left strong stratifications

For each label the kernel of the standard projection must be a finite sum of
projective covers at strictly higher labels. Conversely these decompositions
give the required standard flags by descending induction on the preorder.
The labels in a single stratum need not coincide.

This extends the projective presentation in C. M. Ringel,
[Iyama's finiteness theorem via strongly quasi-hereditary algebras](https://arxiv.org/abs/0912.5001),
§4, to trace standards on a preorder without a division condition.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section Preorder

variable [Preorder I] {D : LabelledCovers.{u, v} R I}

/-- Finite generation of the trace kernels follows from the higher standard flags. -/
theorem IsPrestandardlyStratified.finite_standardKernel (h : IsPrestandardlyStratified D)
    (i : I) : Module.Finite R (standardKernel D.P i) := by
  refine ExactStructure.hasFiniteFlag_le (isExtensionClosed_finiteModules R) ?_ _
    ((isPrestandardlyStratified_def D).mp h i)
  intro M hM
  obtain ⟨j, -, ⟨e⟩⟩ := (standardObjects_iff D.P).mp hM
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- Under adaptedness, every finite projective standard kernel is a sum of covers
from strictly higher strata. -/
theorem IsAdapted.exists_iso_biproduct_standardKernel (h : IsAdapted D) (i : I)
    [Module.Finite R (standardKernel D.P i)]
    [Projective (ModuleCat.of R (standardKernel D.P i))] :
    ∃ (n : ℕ) (j : Fin n → I), (∀ k, i < j k) ∧
      Nonempty (ModuleCat.of R (standardKernel D.P i) ≅ ⨁ fun k ↦ D.P (j k)) :=
  D.exists_iso_biproduct_of_projective _ (s := Set.Ioi i)
    ((higherKernelHeads_def D).mp h.higherKernelHeads i)

variable (D)

/-- **Projective presentation criterion** for left strong prestandard stratification.
The finite family of labels records multiplicities by repetition. -/
theorem isLeftStronglyPrestandardlyStratified_iff_exists_iso_biproduct :
    IsLeftStronglyPrestandardlyStratified D ↔
      ∀ i, ∃ (n : ℕ) (j : Fin n → I), (∀ k, i < j k) ∧
        Nonempty (ModuleCat.of R (standardKernel D.P i) ≅ ⨁ fun k ↦ D.P (j k)) := by
  rw [isLeftStronglyPrestandardlyStratified_iff_projective]
  constructor
  · rintro ⟨h, hp⟩ i
    have := h.finite_standardKernel i
    exact h.isAdapted.exists_iso_biproduct_standardKernel i
  intro h
  refine ⟨?_, fun i ↦ ?_⟩
  · have := D.finite
    rw [isPrestandardlyStratified_def]
    intro i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      obtain ⟨n, j, hj, ⟨e⟩⟩ := h i
      let F := (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (Set.Ioi i))
      have : F.IsClosedUnderFiniteProducts := .mk'
      apply F.prop_of_iso e.symm
      refine F.prop_of_isLimit_fan (biproduct.isLimit _) fun k ↦ ?_
      apply hasFiniteFlag_of_standardKernel D.P (hj k)
      exact (ExactStructure.abelian _).hasFiniteFlag_monotone
        (standardObjects_monotone D.P (Set.Ioi_subset_Ioi (hj k).le)) _ (ih _ (hj k))
  · obtain ⟨n, j, -, ⟨e⟩⟩ := h i
    have : Projective (⨁ fun k ↦ D.P (j k)) :=
      Projective.of_isColimit_cofan (biproduct.isColimit _)
    exact e.retract.projective

/-- **Adapted-order criterion** over any ring with labelled covers. The finite
generation condition is automatic over a left Noetherian ring. -/
theorem isLeftStronglyPrestandardlyStratified_iff_isAdapted :
    IsLeftStronglyPrestandardlyStratified D ↔ IsAdapted D ∧
      ∀ i, Module.Finite R (standardKernel D.P i) ∧
        Projective (ModuleCat.of R (standardKernel D.P i)) := by
  constructor
  · intro h
    obtain ⟨hs, hp⟩ := (isLeftStronglyPrestandardlyStratified_iff_projective D).mp h
    exact ⟨hs.isAdapted, fun i ↦ ⟨hs.finite_standardKernel i, hp i⟩⟩
  · rintro ⟨h, hp⟩
    refine (isLeftStronglyPrestandardlyStratified_iff_exists_iso_biproduct D).mpr fun i ↦ ?_
    obtain ⟨hf, hproj⟩ := hp i
    exact h.exists_iso_biproduct_standardKernel i

/-- For finitely generated trace kernels, adaptedness and projectivity suffice.
This applies in particular to left Artinian rings. -/
theorem isLeftStronglyPrestandardlyStratified_iff_isAdapted_and_projective
    [∀ i, Module.Finite R (standardKernel D.P i)] :
    IsLeftStronglyPrestandardlyStratified D ↔ IsAdapted D ∧
      ∀ i, Projective (ModuleCat.of R (standardKernel D.P i)) := by
  simp only [isLeftStronglyPrestandardlyStratified_iff_isAdapted, true_and,
    ‹∀ i, Module.Finite R (standardKernel D.P i)›]

end Preorder

variable [PartialOrder I] (D : LabelledCovers.{u, v} R I)

/-- **Ringel’s presentation criterion** for trace standards. Besides the higher
projective kernels, one requires strictly lower support of each standard radical.
The support test agrees with the composition-factor test for finite-length standards. -/
theorem isLeftStronglyQuasihereditary_iff_exists_iso_biproduct :
    IsLeftStronglyQuasihereditary D ↔
      ∀ i, (∃ (n : ℕ) (j : Fin n → I), (∀ k, i < j k) ∧
        Nonempty (ModuleCat.of R (standardKernel D.P i) ≅ ⨁ fun k ↦ D.P (j k))) ∧
        D.supportedOn {j | j < i}
          (ModuleCat.of R (Module.jacobson R (standardQuotient D.P i))) := by
  rw [isLeftStronglyQuasihereditary_def,
    isLeftStronglyPrestandardlyStratified_iff_exists_iso_biproduct,
    hasDivisionStandardEnds_iff_isIso_properStandardπ, ← forall_and]
  exact forall_congr' fun i ↦ and_congr_right' (isIso_properStandardπ_iff_supportedOn_jacobson D i)

end TauCeti.StratifiedAlgebras
