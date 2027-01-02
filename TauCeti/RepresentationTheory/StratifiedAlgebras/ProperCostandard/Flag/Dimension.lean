/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Extensions

/-!
# Good filtration dimension

The good filtration dimension measures the length of a shortest coresolution
by modules with finite proper costandard flags. It is the resolution dimension
of the opposite module relative to the opposite flag class. Its definition and
basic properties need only a relation `<` on labels and the family of maps
used to define the proper costandards. When all proper costandards have finite
length, so does every module of finite good filtration dimension.

## References

* B. Zhu and S. Caenepeel, [On good filtration dimensions for standardly
  stratified algebras](https://arxiv.org/abs/math/0209063v3), Definition 1.2.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ i, L i ⟶ E i) {M N : ModuleCat.{v} R} {d : ℕ}

/-- The least length of a coresolution by proper costandard flags, with value
`⊥` on zero modules and `⊤` if no finite coresolution exists. -/
noncomputable def goodFiltrationDimension (M : ModuleCat.{v} R) : WithBot ℕ∞ :=
  ((ExactStructure.abelian _).hasFiniteFlag
    (properCostandardObjects ι Set.univ)).op.resolutionDimension (op M)

/-- Good filtration dimension is the resolution dimension of the opposite
module relative to the opposite class of proper costandard flags. -/
theorem goodFiltrationDimension_def (M : ModuleCat.{v} R) :
    goodFiltrationDimension ι M =
      ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.resolutionDimension (op M) := (rfl)

/-- Only the zero object has good filtration dimension `⊥`. -/
@[simp]
theorem goodFiltrationDimension_eq_bot_iff :
    goodFiltrationDimension ι M = ⊥ ↔ IsZero M := by
  rw [goodFiltrationDimension_def, ObjectProperty.resolutionDimension_eq_bot_iff]
  exact ⟨fun h ↦ h.unop, fun h ↦ h.op⟩

/-- A natural bound means that some coresolution has at most that length. -/
theorem goodFiltrationDimension_le_iff :
    goodFiltrationDimension ι M ≤ d ↔
      ∃ n ≤ d, ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength n (op M) := by
  rw [goodFiltrationDimension_def, ObjectProperty.resolutionDimension_le_iff]

/-- A natural value is the least coresolution length for a nonzero module. -/
theorem goodFiltrationDimension_eq_natCast_iff :
    goodFiltrationDimension ι M = d ↔ ¬ IsZero M ∧
      IsLeast {n : ℕ | ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength n (op M)} d := by
  rw [goodFiltrationDimension_def, ObjectProperty.resolutionDimension_eq_natCast_iff]
  exact and_congr (not_congr ⟨fun h ↦ h.unop, fun h ↦ h.op⟩) Iff.rfl

/-- Dimension at most zero is precisely the proper costandard flag condition. -/
@[simp]
theorem goodFiltrationDimension_le_zero_iff :
    goodFiltrationDimension ι M ≤ 0 ↔
      (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι Set.univ) M := by
  rw [goodFiltrationDimension_def, ObjectProperty.resolutionDimension_le_zero_iff,
    ObjectProperty.op_iff, unop_op]

/-- Infinite good filtration dimension detects the absence of a finite coresolution. -/
@[simp]
theorem goodFiltrationDimension_eq_top_iff :
    goodFiltrationDimension ι M = ⊤ ↔
      ¬ ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolution (op M) := by
  rw [goodFiltrationDimension_def, ObjectProperty.resolutionDimension_eq_top_iff]

/-- If the proper costandards have finite length, so does every module of finite
good filtration dimension. It embeds in the first term of a finite coresolution. -/
theorem isFiniteLength_of_goodFiltrationDimension_lt_top
    (hfin : ∀ i, IsFiniteLength R (properCostandard ι i))
    (hM : goodFiltrationDimension ι M < ⊤) : IsFiniteLength R M := by
  have hflag : (ExactStructure.abelian _).hasFiniteFlag
      (properCostandardObjects ι Set.univ) ≤ ModuleCat.isFiniteLength R := by
    apply ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions
    rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    exact fun i ↦ (ModuleCat.isFiniteLength_iff _).mpr (hfin i)
  have h := ObjectProperty.hasFiniteResolution.monotone (ObjectProperty.op_monotone hflag)
  rw [ObjectProperty.hasFiniteResolution.eq_of_isClosedUnderQuotients
    (P := (ModuleCat.isFiniteLength R).op)] at h
  rw [lt_top_iff_ne_top, ne_eq, goodFiltrationDimension_eq_top_iff, not_not] at hM
  simpa using h (op M) hM

/-- Good filtration dimension is invariant under isomorphism of the module. -/
theorem goodFiltrationDimension_eq_of_iso (e : M ≅ N) :
    goodFiltrationDimension ι M = goodFiltrationDimension ι N := by
  rw [goodFiltrationDimension_def, goodFiltrationDimension_def,
    ObjectProperty.resolutionDimension_eq_of_iso _ e.symm.op]

end TauCeti.StratifiedAlgebras
