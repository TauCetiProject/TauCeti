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

/-- A standard-filtered module with no nonzero maps to standards outside `s` has a flag
by standards in `s` if first extensions from standards in `s` to those outside vanish.
Neither upward closure nor projectivity is required in this direction. -/
theorem hasFiniteFlag_standardObjects_of_hom_eq_zero
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ) M)
    (he : ∀ i ∈ s, ∀ j ∉ s, ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1,
      x = 0)
    (hh : ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M := by
  rw [standardObjects_univ_eq_sup_compl P s] at hM
  refine hM.of_leftOrthogonal ?_ ?_
  · intro Y f hY
    obtain ⟨j, hj, ⟨e⟩⟩ := (standardObjects_iff _).mp hY
    exact (comp_eq_zero_iff_of_mono e.hom).mp (hh j hj _)
  · intro S hS h₃ Y hY f
    obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp h₃
    obtain ⟨j, hj, ⟨d⟩⟩ := (standardObjects_iff _).mp hY
    refine ((ExactStructure.abelian_conflation S).mp hS).exists_f_comp_eq_of_ext_eq_zero
      ?_ f
    exact fun x ↦ (extAddEquivOfIso e d 1).map_eq_zero_iff.mp (he i hi j hj _)

/-- If first extensions across the cut vanish, the standards in the upper set
generate exactly the standard-filtered objects left orthogonal to the other standards. -/
theorem hasFiniteFlag_standardObjects_iff_hom_eq_zero (hs : IsUpperSet s)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ) M)
    (hp : ∀ i ∈ s, ¬ IsZero (standardQuotient P i) → Projective (P i))
    (he : ∀ i ∈ s, ∀ j ∉ s,
      ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M ↔
      ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0 :=
  ⟨fun h _ hj ↦ hom_eq_zero_of_hasFiniteFlag_standardObjects P h hp
      (fun _ hi _ hij ↦ hj (hs hij hi)),
    hasFiniteFlag_standardObjects_of_hom_eq_zero P hM he⟩

end Restrict

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (P : I → ModuleCat.{v} R)
  [HasExt.{t} (ModuleCat.{v} R)]

/-- A standard-filtered kernel at `i` has a flag by strictly higher standards if first
extensions from `i` and the strictly higher labels to labels outside that upper set vanish. -/
theorem hasFiniteFlag_standardObjects_Ioi_standardKernel_of_ext_eq_zero
    [∀ i, Projective (P i)] (i : I)
    (hK : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P Set.univ)
      (ModuleCat.of R (standardKernel P i)))
    (he : ∀ k ∈ insert i (Set.Ioi i), ∀ j ∉ Set.Ioi i,
      ∀ x : Ext.{t} (standardQuotient P k) (standardQuotient P j) 1, x = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P (Set.Ioi i))
      (ModuleCat.of R (standardKernel P i)) :=
  hasFiniteFlag_standardObjects_of_hom_eq_zero P hK
    (fun k hk ↦ he k (Set.mem_insert_of_mem i hk)) fun j hj ↦
    (ext_standardQuotient_eq_zero_iff P hj).mp (he i (Set.mem_insert _ _) j hj)

end TauCeti.StratifiedAlgebras
