/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Detecting standard flags on upper sets

Suppose first extensions from standards in an upper set to standards outside it vanish.
Among standard-filtered objects one can recognize those filtered by the upper set
by testing maps to the excluded standards. Applied to the strict upper set of a label,
this detects the kernel condition for prestandard stratification.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

section Restrict

variable {R : Type u} [Ring R] {I : Type w} [LE I] (P : I → ModuleCat.{v} R)
  [HasExt.{t} (ModuleCat.{v} R)] {s : Set I} {M : ModuleCat.{v} R}

/-- Restricting the factors needs only the indicated first extension vanishing.
Neither upward closure nor projectivity is required in this direction. -/
theorem standardFlag_of_hom_eq_zero
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ) M)
    (he : ∀ i ∈ s, ∀ j ∉ s, ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1,
      x = 0)
    (hh : ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M := by
  have h : standardObjects P Set.univ ≤ standardObjects P s ⊔ standardObjects P sᶜ := by
    intro X hX
    obtain ⟨i, -, e⟩ := (standardObjects_iff _).mp hX
    by_cases hi : i ∈ s
    · exact Or.inl ((standardObjects_iff _).mpr ⟨i, hi, e⟩)
    · exact Or.inr ((standardObjects_iff _).mpr ⟨i, hi, e⟩)
  refine ((ExactStructure.abelian _).hasFiniteFlag_monotone h M hM).of_leftOrthogonal ?_ ?_
  · intro Y f hY
    obtain ⟨j, hj, ⟨e⟩⟩ := (standardObjects_iff _).mp hY
    exact (comp_eq_zero_iff_of_mono e.hom).mp (hh j hj _)
  · intro S hS h₃ Y hY f
    obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp h₃
    obtain ⟨j, hj, ⟨d⟩⟩ := (standardObjects_iff _).mp hY
    refine ((ExactStructure.abelian_conflation S).mp hS).exists_f_comp_eq_of_ext_eq_zero
      ?_ f
    exact fun x ↦ (extAddEquivOfIso e d 1).map_eq_zero_iff.mp (he i hi j hj _)

end Restrict

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (P : I → ModuleCat.{v} R)
  [HasExt.{t} (ModuleCat.{v} R)] {s : Set I} {M : ModuleCat.{v} R}

/-- If first extensions across the cut vanish, the standards in the upper set
generate exactly the standard-filtered objects left orthogonal to the other standards. -/
theorem standardFlag_iff_hom_eq_zero (hs : IsUpperSet s)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ) M)
    (hp : ∀ i ∈ s, Projective (P i))
    (he : ∀ i ∈ s, ∀ j ∉ s,
      ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M ↔
      ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0 :=
  ⟨fun h _ hj ↦ hom_eq_zero_of_standardFlag P h hp
      (fun _ hi hij ↦ hj (hs hij hi)),
    standardFlag_of_hom_eq_zero P hM he⟩

/-- If the kernel is standard-filtered, directed first extensions force all its
factors to lie strictly above the label. -/
theorem standardKernel_flag_of_ext_eq_zero [∀ i, Projective (P i)] (i : I)
    (hK : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ)
      (ModuleCat.of R (standardKernel P i)))
    (he : ∀ i j, ¬ i < j →
      ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P (Set.Ioi i))
      (ModuleCat.of R (standardKernel P i)) :=
  (standardFlag_iff_hom_eq_zero P (IsUpperSet.Ioi i) hK (fun _ _ ↦ inferInstance)
    (fun k hk j hj ↦ he k j fun hkj ↦ hj (lt_trans hk hkj))).mpr fun j hj ↦
    (ext_standardQuotient_eq_zero_iff P hj).mp (he i j hj)

end TauCeti.StratifiedAlgebras
