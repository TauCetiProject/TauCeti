/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Hom

/-!
# Descent of morphisms within a stratum

Every map between standards in the same stratum descends to their proper standards.
Descent is additive and full, and kills precisely the nonisomorphisms. On each endomorphism
ring it induces the quotient by the nonunits, compatibly with the simple head.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

variable {i j k : I}

/-- Descent from one standard to another. The target label need only be at most
the source label, so that its strict lower set lies in that of the source. -/
noncomputable def properStandardMap (h : j ≤ i)
    (f : standardQuotient D.P i ⟶ standardQuotient D.P j) :
    properStandard D i ⟶ properStandard D j :=
  properStandardLift D i _ (((D.supportedOn_le_supportedOn_iff {a | a < j} {a | a < i}).2
    (fun _ ha ↦ lt_of_lt_of_le ha h)) _ (supportedOn_jacobson_properStandard D j))
    (f ≫ properStandardπ D j)

/-- Comparison commutes with the maps on proper standards. -/
@[reassoc (attr := simp)]
theorem properStandardπ_map (h : j ≤ i)
    (f : standardQuotient D.P i ⟶ standardQuotient D.P j) :
    properStandardπ D i ≫ properStandardMap D h f = f ≫ properStandardπ D j :=
  properStandardπ_lift _ _ _ _ _

/-- Descent preserves zero morphisms. -/
@[simp]
theorem properStandardMap_zero (h : j ≤ i) : properStandardMap D h 0 = 0 := by
  apply (cancel_epi (properStandardπ D i)).1
  simp

/-- Descent preserves sums of morphisms. -/
@[simp]
theorem properStandardMap_add (h : j ≤ i)
    (f g : standardQuotient D.P i ⟶ standardQuotient D.P j) :
    properStandardMap D h (f + g) = properStandardMap D h f + properStandardMap D h g := by
  apply (cancel_epi (properStandardπ D i)).1
  simp [Preadditive.comp_add, Preadditive.add_comp]

/-- Descent preserves identities. -/
@[simp]
theorem properStandardMap_id (i : I) :
    properStandardMap D le_rfl (𝟙 (standardQuotient D.P i)) = 𝟙 (properStandard D i) := by
  apply (cancel_epi (properStandardπ D i)).1
  simp

/-- Descent preserves composition. -/
theorem properStandardMap_comp (h : j ≤ i) (h' : k ≤ j)
    (f : standardQuotient D.P i ⟶ standardQuotient D.P j)
    (g : standardQuotient D.P j ⟶ standardQuotient D.P k) :
    properStandardMap D (h'.trans h) (f ≫ g) =
      properStandardMap D h f ≫ properStandardMap D h' g := by
  apply (cancel_epi (properStandardπ D i)).1
  simp

/-- Vanishing after descent is detected by the simple head of the target standard. -/
theorem properStandardMap_eq_zero_iff (h : j ≤ i)
    (f : standardQuotient D.P i ⟶ standardQuotient D.P j) :
    properStandardMap D h f = 0 ↔ f ≫ standardHead D j le_rfl = 0 := by
  rw [← comp_eq_zero_iff_of_epi (properStandardπ D i), properStandardπ_map]
  constructor
  · intro hf
    rw [← properStandardπ_properStandardHead, ← Category.assoc, hf, zero_comp]
  · intro hf
    apply eq_zero_of_comp_properStandardHead D j (not_lt_of_ge h)
    rwa [Category.assoc, properStandardπ_properStandardHead]

/-- On the diagonal this is the nonunit test for a standard. Between different labels
in the stratum every map is killed. -/
theorem properStandardMap_eq_zero_iff_not_isIso (h : j ≤ i)
    (f : standardQuotient D.P i ⟶ standardQuotient D.P j) :
    properStandardMap D h f = 0 ↔ ¬ IsIso f := by
  rw [properStandardMap_eq_zero_iff]
  by_cases he : i = j
  · subst j
    rw [isIso_iff_comp_standardHead_ne_zero D i le_rfl, not_ne_iff]
  refine iff_of_true ?_ (fun _ ↦ he ((nonempty_iso_standardQuotient_iff D i le_rfl j).1
    ⟨asIso f⟩))
  exact hom_standardQuotient_simple_eq_zero D i he _

/-- The canonical ring map induced by passage to the proper standard. -/
noncomputable def properStandardEndHom (i : I) :
    End (standardQuotient D.P i) →+* End (properStandard D i) where
  toFun f := End.of (properStandardMap D le_rfl f.asHom)
  map_one' := End.ext (properStandardMap_id D i)
  map_mul' _ _ := End.ext (properStandardMap_comp D le_rfl le_rfl _ _)
  map_zero' := End.ext (properStandardMap_zero D (le_refl i))
  map_add' _ _ := End.ext (properStandardMap_add D le_rfl _ _)

/-- The ring homomorphism sends an endomorphism to its descent. -/
@[simp]
theorem properStandardEndHom_asHom (i : I) (f : End (standardQuotient D.P i)) :
    (properStandardEndHom D i f).asHom = properStandardMap D le_rfl f.asHom := by
  rfl

/-- The action of a standard endomorphism on the head is unchanged by descent. -/
@[simp]
theorem properStandardHeadEndEquiv_properStandardEndHom (i : I) (f : End (standardQuotient D.P i)) :
    properStandardHeadEndEquiv D i (properStandardEndHom D i f) =
      standardHeadEndHom D i le_rfl f := by
  apply End.ext
  apply (cancel_epi (standardHead D i le_rfl)).1
  rw [standardHead_standardHeadEndHom_asHom, ← properStandardπ_properStandardHead]
  simp only [Category.assoc, properStandardHead_properStandardHeadEndEquiv_asHom,
    properStandardEndHom_asHom, properStandardπ_map_assoc]

/-- The kernel of descent consists precisely of the nonunits. -/
theorem properStandardEndHom_eq_zero_iff (i : I) (f : End (standardQuotient D.P i)) :
    properStandardEndHom D i f = 0 ↔ ¬ IsUnit f := by
  rw [← (properStandardHeadEndEquiv D i).map_eq_zero_iff,
    properStandardHeadEndEquiv_properStandardEndHom, standardHeadEndHom_eq_zero_iff]

/-- Every endomorphism of a proper standard lifts to the standard. -/
theorem properStandardEndHom_surjective (i : I) :
    Function.Surjective (properStandardEndHom D i) := by
  intro g
  obtain ⟨f, hf⟩ := standardHeadEndHom_surjective D i le_rfl (properStandardHeadEndEquiv D i g)
  exact ⟨f, (properStandardHeadEndEquiv D i).injective
    ((properStandardHeadEndEquiv_properStandardEndHom D i f).trans hf)⟩

/-- All morphisms between proper standards within a stratum lift. -/
theorem properStandardMap_surjective (h : j ≤ i) :
    Function.Surjective (properStandardMap D h) := by
  intro g
  by_cases he : i = j
  · subst j
    obtain ⟨f, hf⟩ := properStandardEndHom_surjective D i (End.of g)
    exact ⟨f.asHom, (properStandardEndHom_asHom D i f).symm.trans (congrArg End.asHom hf)⟩
  have hg : g = 0 := by
    by_contra hne
    exact (not_lt_of_ge h) (lt_of_properStandard_hom_ne_zero D j he hne)
  exact ⟨0, (properStandardMap_zero D h).trans hg.symm⟩

end TauCeti.StratifiedAlgebras
