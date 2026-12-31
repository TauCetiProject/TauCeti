/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Hom

/-!
# When a standard is proper

The comparison at a label is invertible exactly when the standard has division
endomorphisms and receives no nonzero maps from other standards in the same stratum.
For a partial order only the endomorphism test remains.

These criteria require no finite-length hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The comparison is invertible exactly when its kernel vanishes. -/
theorem isIso_properStandardπ_iff :
    IsIso (properStandardπ D i) ↔ properStandardKernel D i = ⊥ := by
  rw [isIso_iff_mono_and_epi, and_iff_left (by infer_instance), ModuleCat.mono_iff_ker_eq_bot,
    ker_properStandardπ]

/-- A standard is proper precisely when its radical has strictly lower support. -/
theorem isIso_properStandardπ_iff_supportedOn_jacobson :
    IsIso (properStandardπ D i) ↔
      D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R (standardQuotient D.P i))) := by
  have h := properStandardKernel_le_ker_iff D i (𝟙 _)
  rw [ModuleCat.hom_id, LinearMap.ker_id, le_bot_iff, Submodule.map_id] at h
  exact (isIso_properStandardπ_iff D i).trans h

/-- Test properness using the head map on morphisms from standards in the same stratum. -/
theorem isIso_properStandardπ_iff_hom :
    IsIso (properStandardπ D i) ↔
      ∀ j, j ≤ i → i ≤ j → ∀ f : standardQuotient D.P j ⟶ standardQuotient D.P i,
        f ≫ standardHead D i le_rfl = 0 → f = 0 := by
  constructor
  · intro h j _ hij f hf
    apply (comp_eq_zero_iff_of_mono (properStandardπ D i)).1
    apply eq_zero_of_comp_properStandardHead D i (not_lt_of_ge hij)
    rwa [Category.assoc, properStandardπ_properStandardHead]
  · intro h
    rw [isIso_properStandardπ_iff_supportedOn_jacobson, D.supportedOn_iff]
    intro j hj g
    by_cases hji : j ≤ i
    · let J := Module.jacobson R (standardQuotient D.P i)
      let k : ModuleCat.of R J ⟶ standardQuotient D.P i := ModuleCat.ofHom J.subtype
      have : Mono k := ModuleCat.mono_as_hom'_subtype J
      apply (comp_eq_zero_iff_of_mono k).1
      have hij : i ≤ j := not_lt_iff_le_imp_ge.mp hj hji
      have hs := (D.supportedOn_le_supportedOn_iff {l | l ≤ i} {l | l ≤ j}).2
        (fun _ hl ↦ le_trans hl hij) _ (supportedOn_standardQuotient D i)
      let f := standardQuotientLift D.P j _ ((D.supportedOn_iff _ _).1 hs) (g ≫ k)
      have hf : standardQuotientπ D.P j ≫ f = g ≫ k := standardQuotientπ_lift _ _ _ _ _
      have hk : k ≫ standardHead D i le_rfl = 0 :=
        ofHom_jacobson_subtype_standardHead D i le_rfl
      have hz : f ≫ standardHead D i le_rfl = 0 := by
        rw [← comp_eq_zero_iff_of_epi (standardQuotientπ D.P j), ← Category.assoc, hf,
          Category.assoc, hk, comp_zero]
      rw [← hf, h j hji hij f hz, comp_zero]
    · exact hom_jacobson_standardQuotient_eq_zero D.P i j hji g

/-- **Comparison criterion for preorders.** Division endomorphisms control the diagonal.
For other labels in the stratum one must also test vanishing of incoming morphisms. -/
theorem isIso_properStandardπ_iff_division_and_hom :
    IsIso (properStandardπ D i) ↔
      (∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f) ∧
        ∀ j, j ≤ i → i ≤ j → j ≠ i →
          ∀ f : standardQuotient D.P j ⟶ standardQuotient D.P i, f = 0 := by
  rw [isIso_properStandardπ_iff_hom]
  constructor
  · intro h
    refine ⟨fun f hf ↦ (isIso_iff_comp_standardHead_ne_zero D i le_rfl f).2
      (mt (h i le_rfl le_rfl f) hf), ?_⟩
    intro j hji hij hne f
    exact h j hji hij f (hom_standardQuotient_simple_eq_zero D j hne _)
  · rintro ⟨hd, ho⟩ j hji hij f hf
    by_cases he : j = i
    · subst j
      by_contra hne
      exact (isIso_iff_comp_standardHead_ne_zero D i le_rfl f).1 (hd f hne) hf
    · exact ho j hji hij he f

section PartialOrder

variable {Λ : Type w} [PartialOrder Λ] (C : LabelledCovers.{u, v} R Λ)

/-- For singleton strata, a standard is proper exactly when every nonzero
endomorphism is invertible. No composition series is required. -/
theorem isIso_properStandardπ_iff_forall_isIso_of_ne_zero (a : Λ) :
    IsIso (properStandardπ C a) ↔
      ∀ f : standardQuotient C.P a ⟶ standardQuotient C.P a, f ≠ 0 → IsIso f := by
  rw [isIso_properStandardπ_iff_division_and_hom]
  exact and_iff_left (fun _ h k hne ↦ (hne (le_antisymm h k)).elim)

/-- If every nonzero endomorphism of the standard at a label is invertible,
the kernel of its simple head map is supported on strictly lower labels. -/
theorem supportedOn_ker_standardHead (a : Λ)
    (h : ∀ f : standardQuotient C.P a ⟶ standardQuotient C.P a, f ≠ 0 → IsIso f) :
    C.supportedOn {b | b < a}
      (ModuleCat.of R (LinearMap.ker (standardHead C a le_rfl).hom)) := by
  rw [ker_standardHead]
  exact (isIso_properStandardπ_iff_supportedOn_jacobson C a).mp
    ((isIso_properStandardπ_iff_forall_isIso_of_ne_zero C a).mpr h)

/-- The division condition for a partially ordered family is equivalent to all
canonical comparisons with proper standards being isomorphisms. -/
theorem hasDivisionStandardEnds_iff_isIso_properStandardπ :
    HasDivisionStandardEnds C ↔ ∀ a, IsIso (properStandardπ C a) := by
  rw [hasDivisionStandardEnds_def]
  refine forall_congr' fun a ↦ ?_
  rw [isIso_properStandardπ_iff_forall_isIso_of_ne_zero, isZero_standardQuotient_iff]
  exact and_iff_right (not_not.mpr le_rfl)

end PartialOrder

end TauCeti.StratifiedAlgebras
