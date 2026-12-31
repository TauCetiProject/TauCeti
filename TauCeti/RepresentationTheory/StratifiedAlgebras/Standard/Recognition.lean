/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Pseudostandard

/-!
# Recognizing trace kernels from flags

A flag by quotients of excluded projectives forces a submodule into the trace kernel:
each flag factor has no maps to the standard quotient. Together with lower support this
recognizes standard presentations one label at a time, before imposing a stratification.
A flag by strictly higher standards similarly identifies the pseudostandard and standard
quotients when the presenters of its nonzero factors are projective.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {V : I → ModuleCat.{v} R}

section

variable [LE I] (P : I → ModuleCat.{v} R)

/-- A submodule filtered by quotients of excluded projectives lies in the trace kernel.
Only nonzero factors need quotient presentations at excluded labels. -/
theorem le_standardKernel_of_hasFiniteFlag (i : I) {s : Set I}
    {E : ExactStructure (ModuleCat.{v} R)} {K : Submodule R (P i)}
    (hK : E.hasFiniteFlag (ObjectProperty.ofObjOn V s) (ModuleCat.of R K))
    (hs : ∀ j ∈ s, ¬ IsZero (V j) → ¬ j ≤ i)
    (hp : ∀ j ∈ s, ¬ IsZero (V j) → Projective (P j))
    (hq : ∀ j ∈ s, ¬ IsZero (V j) → ∃ q : P j ⟶ V j, Epi q) :
    K ≤ standardKernel P i := by
  rw [← ker_standardQuotientπ, LinearMap.le_ker_iff_comp_subtype_eq_zero]
  suffices ModuleCat.ofHom K.subtype ≫ standardQuotientπ P i = 0 from
    congrArg ModuleCat.Hom.hom this
  exact hom_eq_zero_of_hasFiniteFlag_quotients P i hK hs hp hq _

/-- The kernel of a map is the standard kernel if it has a flag by quotients of projectives
at excluded labels and the map kills composites from every excluded label, even outside
the flag. For an epimorphism, `standardQuotientIsoOfKerEq` identifies the target
with the standard quotient compatibly with the projections. -/
theorem ker_eq_standardKernel_of_hasFiniteFlag (i : I) {N : ModuleCat.{v} R} (p : P i ⟶ N)
    (hcomp : ∀ j, ¬ j ≤ i → ∀ f : P j ⟶ P i, f ≫ p = 0)
    {s : Set I} (hs : ∀ j ∈ s, ¬ IsZero (V j) → ¬ j ≤ i)
    (hp : ∀ j ∈ s, ¬ IsZero (V j) → Projective (P j))
    {E : ExactStructure (ModuleCat.{v} R)}
    (hk : E.hasFiniteFlag (ObjectProperty.ofObjOn V s)
      (ModuleCat.of R (LinearMap.ker p.hom)))
    (hq : ∀ j ∈ s, ¬ IsZero (V j) → ∃ q : P j ⟶ V j, Epi q) :
    LinearMap.ker p.hom = standardKernel P i :=
  le_antisymm (le_standardKernel_of_hasFiniteFlag P i hk hs hp hq)
    ((standardKernel_le_ker_iff P i p).mpr hcomp)

end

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

end TauCeti.StratifiedAlgebras
