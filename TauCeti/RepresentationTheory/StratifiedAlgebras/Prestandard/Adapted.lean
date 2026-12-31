/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Criterion
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Recognition

/-!
# Adaptedness and refinements of a prestandard stratification

In a prestandard stratification, the strictly higher projectives generate the standard
kernel at each label. Thus the order is adapted. This proof works without
a chain condition on submodules and allows nonsingleton strata.

Refining the preorder preserves the stratification provided strict comparisons stay
strict. The latter condition is automatic for a refinement by a partial order.

See T. Conde, [On certain strongly quasihereditary algebras](https://doi.org/10.5287/ora-qxgmokq2b),
Proposition 1.4.12, for the quasihereditary case.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section

variable [r : Preorder I]

/-- Suppose `P j` is projective whenever `i < j` and the standard at `j` is nonzero.
If the kernel at `i` has a flag by strictly higher standards, the pseudostandard
comparison at `i` is an isomorphism. The flag may use any exact structure. -/
theorem isIso_pseudostandardComparison_of_hasFiniteFlag
    (P : I → ModuleCat.{v} R) (i : I) {E : ExactStructure (ModuleCat.{v} R)}
    (hp : ∀ j, i < j → ¬ IsZero (standardQuotient P j) → Projective (P j))
    (h : E.hasFiniteFlag (standardObjects P (Set.Ioi i)) (ModuleCat.of R (standardKernel P i))) :
    IsIso (pseudostandardComparison P i) := by
  refine (isIso_pseudostandardComparison_iff P i).mpr
    (le_antisymm (pseudostandardKernel_le_standardKernel P i) ?_)
  exact @le_standardKernel_of_hasFiniteFlag R _ I (standardQuotient P) (LE.ofLT I) P i
    (Set.Ioi i) _ _ h (fun j hj _ ↦ by simpa only [LE.ofLT_le_iff, not_not, Set.mem_Ioi] using hj)
    hp (fun j _ _ ↦ ⟨standardQuotientπ P j, inferInstance⟩)

variable {D : LabelledCovers.{u, v} R I}

/-- The kernel flags of a prestandard stratification imply adaptedness. -/
theorem IsPrestandardlyStratified.isAdapted (h : IsPrestandardlyStratified D) :
    IsAdapted D :=
  isAdapted_iff_isIso_pseudostandardComparison.mpr fun i ↦
    isIso_pseudostandardComparison_of_hasFiniteFlag D.P i (fun _ _ _ ↦ inferInstance)
      ((isPrestandardlyStratified_def D).mp h i)

end

variable {D : LabelledCovers.{u, v} R I}

variable [r : PartialOrder I] in
/-- A partial order for which the labelled covers are quasihereditary is adapted. -/
theorem IsQuasihereditary.isAdapted (h : IsQuasihereditary D) :
    IsAdapted D :=
  ((isQuasihereditary_def D).mp h).1.isAdapted

variable [r : Preorder I]

/-- A refinement that keeps strict comparisons strict preserves the given
prestandard stratification. The kernel stays fixed and the allowed labels grow. -/
theorem IsPrestandardlyStratified.mono (h : IsPrestandardlyStratified D)
    (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt) :
    @IsPrestandardlyStratified R _ I s D := by
  apply (@isPrestandardlyStratified_def R _ I s D).mpr
  intro i
  rw [@IsAdapted.standardKernel_eq_of_le_of_lt_le R _ I r D
    (@IsPrestandardlyStratified.isAdapted R _ I r D h) s hle hlt i]
  have hK := (@isPrestandardlyStratified_def R _ I r D).mp h i
  refine (ExactStructure.abelian _).hasFiniteFlag_monotone ?_ _ hK
  intro M hM
  obtain ⟨j, hj, ⟨e⟩⟩ := (@standardObjects_iff R _ I r.toLE D.P _ _).mp hM
  have e' := @IsAdapted.standardQuotientPreorderRefinementIso R _ I r D
    (@IsPrestandardlyStratified.isAdapted R _ I r D h) s hle hlt j
  -- Both the strict upper set and its standard quotients use the refined preorder.
  exact (@standardObjects R _ I s.toLE D.P (@Set.Ioi I s i)).prop_of_iso (e' ≪≫ e.symm)
    (@standardObjects_standardQuotient R _ I s.toLE D.P _ j (hlt i j hj))

end TauCeti.StratifiedAlgebras
