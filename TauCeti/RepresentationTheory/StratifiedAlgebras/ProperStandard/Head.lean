/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic

/-!
# Simple heads of proper standards

Following the construction of `standardHead`, the head of the standard descends
to an essential epimorphism from the proper standard.
In particular proper standards are indecomposable and distinguish the individual labels
even within one stratum.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The simple head of the proper standard. -/
noncomputable def properStandardHead : properStandard D i ⟶ D.L i :=
  ModuleCat.ofHom ((properStandardKernel D i).liftQ (standardHead D i le_rfl).hom
    ((properStandardKernel_le_jacobson D i).trans (ker_standardHead D i le_rfl).ge))

/-- The comparison induces the identity on the chosen simple heads. -/
@[reassoc (attr := simp)]
theorem properStandardπ_properStandardHead :
    properStandardπ D i ≫ properStandardHead D i = standardHead D i le_rfl := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, properStandardπ_hom]
  exact Submodule.liftQ_mkQ _ _ _

instance : Epi (properStandardHead D i) := by
  have : Epi (properStandardπ D i ≫ properStandardHead D i) := by
    rw [properStandardπ_properStandardHead]
    infer_instance
  exact epi_of_epi (properStandardπ D i) _

/-- The labelled projective still covers the proper standard. -/
theorem isProjectiveCover_standardQuotientπ_comp_properStandardπ :
    IsProjectiveCover (standardQuotientπ D.P i ≫ properStandardπ D i).hom := by
  have h := D.cover i
  rw [← standardQuotientπ_standardHead D i le_rfl, ← properStandardπ_properStandardHead,
    ← Category.assoc, ModuleCat.hom_comp] at h
  exact h.of_comp ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The kernel of the descended head map is superfluous. -/
theorem isSuperfluous_ker_properStandardHead :
    IsSuperfluous (LinearMap.ker (properStandardHead D i).hom) := by
  have h := (isSuperfluous_ker_standardHead D i le_rfl).map (properStandardπ D i).hom
  rwa [← properStandardπ_properStandardHead, ModuleCat.hom_comp, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)] at h

/-- The simple head is an essential quotient of the proper standard. -/
theorem isEssentialEpi_properStandardHead : IsEssentialEpi (properStandardHead D i) where
  epi := inferInstance
  epi_of_epi_comp g h := by
    rw [ModuleCat.epi_iff_surjective] at h ⊢
    exact (isSuperfluous_ker_properStandardHead D i).surjective_of_surjective_comp
      (by simpa only [ModuleCat.hom_comp] using h)

/-- The radical of the proper standard is exactly the kernel of the head map. -/
@[simp↓]
theorem ker_properStandardHead :
    LinearMap.ker (properStandardHead D i).hom = Module.jacobson R (properStandard D i) :=
  le_antisymm (isSuperfluous_ker_properStandardHead D i).le_jacobson
    (IsSemisimpleModule.jacobson_le_ker R R _ _ (properStandardHead D i).hom)

/-- Proper standards are indecomposable over any ring with the specified covers. -/
theorem isIndecomposableModule_properStandard :
    IsIndecomposableModule R (properStandard D i) :=
  isIndecomposableModule_of_isSuperfluous_ker
    ((ModuleCat.epi_iff_surjective (properStandardHead D i)).1 inferInstance)
    (isSuperfluous_ker_properStandardHead D i)

/-- Isomorphic proper standards have equal labels, including for tied labels. -/
@[simp]
theorem nonempty_iso_properStandard_iff (j : I) :
    Nonempty (properStandard D i ≅ properStandard D j) ↔ i = j := by
  constructor
  · rintro ⟨e⟩
    apply D.distinct i j
    exact ((isEssentialEpi_properStandardHead D i).nonempty_iso_iff_exists_ne_zero (D.L j)).2
      ⟨e.hom ≫ properStandardHead D j, fun h ↦ Simple.not_isZero (D.L j)
        (IsZero.of_epi_eq_zero _ h)⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

end TauCeti.StratifiedAlgebras
