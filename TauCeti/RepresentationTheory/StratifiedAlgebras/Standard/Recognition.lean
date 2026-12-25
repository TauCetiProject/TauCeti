/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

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
  refine hK.hom_eq_zero ?_ _
  intro Z hZ f
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff V).mp hZ
  obtain ⟨q, hq⟩ := hq j hj
  have := hp j hj
  exact (comp_eq_zero_iff_of_epi (q ≫ e.inv)).mp
    (hom_standardQuotient_eq_zero P i j (hs j hj) _)

end

variable [Preorder I] (D : LabelledCovers.{u, v} R I)

/-- A map to a lower-supported module with a strictly higher kernel flag has the
standard kernel. For an epimorphism, `standardQuotientIsoOfKerEq` gives an isomorphism
from the standard to the target commuting with the projections. -/
theorem ker_eq_standardKernel_of_hasFiniteFlag (i : I) {N : ModuleCat.{v} R} (p : D.P i ⟶ N)
    (hs : D.supportedOn (Set.Iic i) N)
    {E : ExactStructure (ModuleCat.{v} R)}
    (hk : E.hasFiniteFlag (ObjectProperty.ofObjOn V (Set.Ioi i))
      (ModuleCat.of R (LinearMap.ker p.hom)))
    (hq : ∀ j, i < j → ∃ q : D.P j ⟶ V j, Epi q) :
    LinearMap.ker p.hom = standardKernel D.P i := by
  refine le_antisymm (le_standardKernel_of_hasFiniteFlag D.P i hk
    (fun _ hj ↦ not_le_of_gt hj) (fun _ _ ↦ inferInstance) hq)
    ((standardKernel_le_ker_iff D.P i p).mpr ?_)
  exact fun j hj f ↦ (D.supportedOn_iff _ _).mp hs j hj (f ≫ p)

end TauCeti.StratifiedAlgebras
