/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head

/-!
# The final quotient of a flag on a standard module

If the possible factors each map onto their labelled simple, the head of the standard
forces the final factor to have the same label. We retain the flag on the kernel of this
quotient to recognize presentations of proper standards.

This is the simple-head argument of `hasFiniteFlag_P_iff` for a standard as source and
a variable family of quotients as factors.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (D : LabelledCovers.{u, v} R I)

/-- A flag of a nonzero standard ends in the factor at the original label if every
other allowed factor surjects onto its labelled simple. The kernel retains a flag. -/
theorem exists_epi_of_filteredBy_standardQuotient (i : I) (hi : i ≤ i)
    {V : I → ModuleCat.{v} R} {s : Set I}
    (h : filteredBy V s (standardQuotient D.P i))
    (hp : ∀ j ∈ s, i ≠ j → ∃ p : V j ⟶ D.L j, Epi p) :
    i ∈ s ∧ ∃ q : standardQuotient D.P i ⟶ V i, Epi q ∧
      filteredBy V s (ModuleCat.of R (LinearMap.ker q.hom)) := by
  let F := filteredBy V s
  let Q := i ∈ s ∧ ∃ q : standardQuotient D.P i ⟶ V i, Epi q ∧
    F (ModuleCat.of R (LinearMap.ker q.hom))
  suffices F (standardQuotient D.P i) ∧ (∀ _ : standardQuotient D.P i ≅ standardQuotient D.P i, Q)
    from this.2 (Iso.refl _)
  refine h.induction_on (motive := fun X ↦ F X ∧ ∀ _ : standardQuotient D.P i ≅ X, Q) ?_ ?_
  · intro X hX
    exact ⟨F.prop_of_isZero hX, fun e ↦ ((isZero_standardQuotient_iff D i).mp
      (hX.of_iso e) hi).elim⟩
  rintro S hS ⟨h₁, -⟩ h₃
  have hs := (abelian_conflation S).mp hS
  refine ⟨F.prop_X₂_of_shortExact hs h₁ ((abelian _).le_hasFiniteFlag _ _ h₃), ?_⟩
  intro e
  obtain ⟨j, hj, ⟨a⟩⟩ := (ObjectProperty.ofObjOn_iff V).mp h₃
  have := hs.epi_g
  have hij : i = j := by
    by_contra hne
    obtain ⟨p, hp⟩ := hp j hj hne
    exact Simple.not_isZero (D.L j) (IsZero.of_epi_eq_zero _
      (hom_standardQuotient_simple_eq_zero D i hne (e.hom ≫ S.g ≫ a.hom ≫ p)))
  subst j
  let q := e.hom ≫ S.g ≫ a.hom
  refine ⟨hj, q, inferInstance, ?_⟩
  let d := kernel.mapIso S.g q e.symm a (by simp [q])
  let c := hs.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)
  exact F.prop_of_iso (c ≪≫ d ≪≫ ModuleCat.kernelIsoKer q) h₁

end TauCeti.StratifiedAlgebras
