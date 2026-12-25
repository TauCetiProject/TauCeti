/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag

/-!
# Recognizing trace kernels from flags

A flag by quotients of excluded projectives forces a submodule into the trace kernel:
each flag factor has no maps to the standard quotient. Together with lower support this
recognizes standard presentations one label at a time, before imposing a stratification.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {V : I → ModuleCat.{v} R}

section

variable [LE I] (P : I → ModuleCat.{v} R)

/-- A submodule filtered by quotients of excluded projectives lies in the trace kernel.
Only the labels allowed in this flag need quotient presentations. -/
theorem le_standardKernel_of_hasFiniteFlag (i : I) {s : Set I}
    {E : ExactStructure (ModuleCat.{v} R)} {K : Submodule R (P i)}
    (hK : E.hasFiniteFlag (ObjectProperty.ofObjOn V s) (ModuleCat.of R K))
    (hs : ∀ j ∈ s, ¬ j ≤ i) (hp : ∀ j ∈ s, Projective (P j))
    (hq : ∀ j ∈ s, ∃ q : P j ⟶ V j, Epi q) :
    K ≤ standardKernel P i := by
  rw [← ker_standardQuotientπ, LinearMap.le_ker_iff_comp_subtype_eq_zero]
  suffices ModuleCat.ofHom K.subtype ≫ standardQuotientπ P i = 0 from
    congrArg ModuleCat.Hom.hom this
  exact hom_eq_zero_of_hasFiniteFlag_quotients P i hK hs hp hq _

end

variable [Preorder I] (P : I → ModuleCat.{v} R)

/-- The kernel of a map is the standard kernel if it has a strictly higher flag and
the target receives only zero maps from excluded labels. For an epimorphism,
`standardQuotientIsoOfKerEq` identifies the target with the standard quotient
compatibly with the projections. -/
theorem ker_eq_standardKernel_of_hasFiniteFlag (i : I) {N : ModuleCat.{v} R} (p : P i ⟶ N)
    (hN : ∀ j, ¬ j ≤ i → ∀ f : P j ⟶ N, f = 0) (hp : ∀ j, i < j → Projective (P j))
    {E : ExactStructure (ModuleCat.{v} R)}
    (hk : E.hasFiniteFlag (ObjectProperty.ofObjOn V (Set.Ioi i))
      (ModuleCat.of R (LinearMap.ker p.hom)))
    (hq : ∀ j, i < j → ∃ q : P j ⟶ V j, Epi q) :
    LinearMap.ker p.hom = standardKernel P i := by
  refine le_antisymm (le_standardKernel_of_hasFiniteFlag P i hk
    (fun _ hj ↦ not_le_of_gt hj) hp hq)
    ((standardKernel_le_ker_iff P i p).mpr ?_)
  exact fun j hj f ↦ hN j hj (f ≫ p)

end TauCeti.StratifiedAlgebras
