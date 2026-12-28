/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Restriction
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Cover

/-!
# Standard flags on labelled projective covers

The last nonzero factor of a standard flag on a projective cover is the standard at
the same label. The term immediately before it is isomorphic to the standard kernel.
We allow an arbitrary relation on the labels, so a flag can also contain zero factors
at labels unrelated to themselves.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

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
theorem hasFiniteFlag_P_iff {s : Set I} :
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

universe t

variable {D} [HasExt.{t} (ModuleCat.{v} R)]

/-- Given any standard flag on a projective cover, the labels can be restricted to
a set containing its label and closed under outgoing first extensions between standards.
Only labels in the original flag set need to satisfy the extension condition.
Zero factors can be discarded even if the original relation is not reflexive. -/
theorem hasFiniteFlag_P_of_ext_eq_zero {i : I} {s r : Set I}
    (h : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P r) (D.P i))
    (he : ∀ k ∈ r ∩ s, ∀ j ∈ r \ s,
      ∀ x : Ext.{t} (standardQuotient D.P k) (standardQuotient D.P j) 1, x = 0)
    (hi : i ∈ s) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (r ∩ s)) (D.P i) := by
  let E := ExactStructure.abelian (ModuleCat.{v} R)
  let P := standardObjects D.P {j | j ∈ r ∧ j ≤ j}
  have hP : E.hasFiniteFlag P (D.P i) := by
    refine ExactStructure.hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag P) ?_ _ h
    intro X hX
    obtain ⟨j, hjr, ⟨e⟩⟩ := (standardObjects_iff D.P).mp hX
    by_cases hj : j ≤ j
    · exact E.le_hasFiniteFlag P _ ((standardObjects_iff D.P).mpr ⟨j, ⟨hjr, hj⟩, ⟨e⟩⟩)
    exact (E.hasFiniteFlag P).prop_of_isZero (((isZero_standardQuotient_iff D j).mpr hj).of_iso e)
  refine hP.restrict_of_epi_mem
    (Q := fun X ↦ ∀ j ∈ r, j ≤ j → ∀ q : X ⟶ standardQuotient D.P j, Epi q → j ∈ s)
    ?_ (fun _ hx j hj q hq ↦ ⟨hj.1, hx j hj.1 hj.2 q hq⟩) ?_
  · intro j _ hj q hq
    exact (eq_and_exists_iso_of_epi_standardQuotient D i hj q).1 ▸ hi
  intro S hS h₃ h₂ j hjr hjj q hq
  by_contra hj
  obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := (ExactStructure.abelian_conflation S).mp hS
  obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
    (ext_eq_zero_of_iso e (he k hk j ⟨hjr, hj⟩)) q
  exact hj (h₂ j hjr hjj g (epi_of_epi_fac hg))

end TauCeti.StratifiedAlgebras
