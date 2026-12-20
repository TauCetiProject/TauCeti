/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Cover

/-!
# Standard flags on labelled projective covers

The last nonzero factor of a standard flag on a projective cover is the standard at
the same label. The term immediately before it is isomorphic to the standard kernel.
We allow an arbitrary relation on the labels, so a flag can also contain zero factors
at labels unrelated to themselves.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (D : LabelledCovers.{u, v} R I) (i : I)

/-- A nonzero standard quotient of a labelled projective cover determines its label.
Its quotient map agrees with the canonical projection up to an isomorphism. -/
theorem eq_and_exists_iso_of_epi_standardQuotient {j : I} (hj : j ≤ j)
    (q : D.P i ⟶ standardQuotient D.P j) [Epi q] :
    i = j ∧ ∃ e : standardQuotient D.P i ≅ standardQuotient D.P j,
      standardQuotientπ D.P i ≫ e.hom = q := by
  have he : i = j := D.distinct i j ((D.nonempty_iso_simple_iff_exists_ne_zero i (D.L j)).2
    ⟨q ≫ standardHead D j hj, fun h ↦ Simple.not_isZero _ (IsZero.of_epi_eq_zero _ h)⟩)
  subst j
  obtain ⟨f, hf, _⟩ := existsUnique_standardQuotientπ_comp_eq D.P i _
    (fun k hk ↦ hom_standardQuotient_eq_zero D.P i k hk) q
  have : Epi f := epi_of_epi_fac hf
  have : IsIso f := (isIso_iff_comp_standardHead_ne_zero D i hj f).2
    (fun h ↦ Simple.not_isZero _ (IsZero.of_epi_eq_zero _ h))
  exact ⟨rfl, asIso f, hf⟩

/-- A standard flag on a labelled cover contains its own label and restricts to a
flag on the standard kernel with the same set of allowed labels. -/
theorem hasFiniteFlag_projective_iff {s : Set I} :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) (D.P i) ↔
      i ∈ s ∧ (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s)
        (ModuleCat.of R (standardKernel D.P i)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hK⟩ ↦ hasFiniteFlag_of_standardKernel D.P hi hK⟩
  let E := ExactStructure.abelian (ModuleCat.{v} R)
  let F := E.hasFiniteFlag (standardObjects D.P s)
  let K := ModuleCat.of R (standardKernel D.P i)
  suffices F (D.P i) ∧ ∀ _ : D.P i ≅ D.P i, i ∈ s ∧ F K from this.2 (Iso.refl _)
  refine h.induction_on (motive := fun X ↦ F X ∧ ∀ _ : D.P i ≅ X, i ∈ s ∧ F K) ?_ ?_
  · intro X hX
    exact ⟨F.prop_of_isZero hX, fun e ↦
      (D.projection_ne_zero i ((hX.of_iso e).eq_of_src _ _)).elim⟩
  rintro S hS ⟨h₁, ih⟩ h₃
  refine ⟨(E.isExtensionClosed_hasFiniteFlag _).prop_X₂ hS h₁ (E.le_hasFiniteFlag _ _ h₃), ?_⟩
  intro e
  have hs := (ExactStructure.abelian_conflation S).mp hS
  obtain ⟨j, hj, ⟨a⟩⟩ := (standardObjects_iff _).mp h₃
  by_cases hjj : j ≤ j
  · have := hs.epi_g
    obtain ⟨hij, b, hb⟩ := eq_and_exists_iso_of_epi_standardQuotient D i hjj
      (e.hom ≫ S.g ≫ a.hom)
    refine ⟨hij.symm ▸ hj, ?_⟩
    have hc : standardQuotientπ D.P i ≫ (b ≪≫ a.symm).hom = e.hom ≫ S.g := by
      simpa using congrArg (· ≫ a.inv) hb
    let d := kernel.mapIso (standardQuotientπ D.P i) S.g e (b ≪≫ a.symm) hc
    let c := hs.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)
    have hk := F.prop_of_iso (c ≪≫ d.symm ≪≫ ModuleCat.kernelIsoKer _) h₁
    rwa [ker_standardQuotientπ] at hk
  · have : IsIso S.f := hs.isIso_f_iff.mpr (((isZero_standardQuotient_iff D j).2 hjj).of_iso a)
    exact ih (e ≪≫ (asIso S.f).symm)

end TauCeti.StratifiedAlgebras
