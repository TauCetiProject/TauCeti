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

Suppose first extensions from standards in a set to standards outside it vanish.
When the set is upward closed among labels with nonzero standards and the corresponding
presenters in the set are projective, maps to the excluded standards detect whether a
standard-filtered module has a flag using only the set. Applied to the strict upper set
of a label, this detects the kernel condition for prestandard stratification.

The flags can use any exact structure on the module category. Its conflations are
short exact sequences, so ordinary first-extension vanishing gives the required lifts.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

section Restrict

variable {R : Type u} [Ring R] {I : Type w} [LE I] (P : I → ModuleCat.{v} R)
  {E : ExactStructure (ModuleCat.{v} R)} [HasExt.{t} (ModuleCat.{v} R)]
  {s : Set I} {M : ModuleCat.{v} R}

/-- A standard-filtered module with no nonzero maps to standards outside `s` has a flag
by standards in `s` if first extensions from standards in `s` to those outside vanish.
Neither upward closure nor projectivity is required in this direction. -/
theorem hasFiniteFlag_standardObjects_of_hom_eq_zero
    (hM : E.hasFiniteFlag (standardObjects P Set.univ) M)
    (he : ∀ i ∈ s, ∀ j ∉ s, ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1,
      x = 0)
    (hh : ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0) :
    E.hasFiniteFlag (standardObjects P s) M := by
  rw [standardObjects_univ_eq_sup_compl P s] at hM
  refine hM.of_leftOrthogonal ?_ ?_
  · intro Y f hY
    obtain ⟨j, hj, ⟨e⟩⟩ := (standardObjects_iff _).mp hY
    exact (comp_eq_zero_iff_of_mono e.hom).mp (hh j hj _)
  · intro S hS h₃ Y hY f
    obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp h₃
    obtain ⟨j, hj, ⟨d⟩⟩ := (standardObjects_iff _).mp hY
    refine (E.shortExact_of_conflation hS).exists_f_comp_eq_of_ext_eq_zero ?_ f
    exact fun x ↦ (extAddEquivOfIso e d 1).map_eq_zero_iff.mp (he i hi j hj _)

/-- Suppose first extensions across the cut vanish and the presenters of nonzero
standards in `s` are projective. Then the standards in `s` generate exactly the
standard-filtered objects left orthogonal to the other standards if `s` is upward
closed among the labels with nonzero standards. -/
theorem hasFiniteFlag_standardObjects_iff_hom_eq_zero
    (hs : ∀ i ∈ s, ∀ j ∉ s, ¬ IsZero (standardQuotient P i) →
      ¬ IsZero (standardQuotient P j) → ¬ i ≤ j)
    (hM : E.hasFiniteFlag (standardObjects P Set.univ) M)
    (hp : ∀ i ∈ s, ¬ IsZero (standardQuotient P i) → Projective (P i))
    (he : ∀ i ∈ s, ∀ j ∉ s,
      ∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) :
    E.hasFiniteFlag (standardObjects P s) M ↔
      ∀ j ∉ s, ∀ f : M ⟶ standardQuotient P j, f = 0 := by
  refine ⟨?_, hasFiniteFlag_standardObjects_of_hom_eq_zero P hM he⟩
  intro h j hj f
  by_cases hz : IsZero (standardQuotient P j)
  · exact hz.eq_of_tgt _ _
  exact hom_eq_zero_of_hasFiniteFlag_standardObjects P h hp
    (fun i hi hne ↦ hs i hi j hj hne hz) f

end Restrict

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (P : I → ModuleCat.{v} R)
  {E : ExactStructure (ModuleCat.{v} R)} [HasExt.{t} (ModuleCat.{v} R)]

/-- A standard-filtered kernel at `i` has a flag by strictly higher standards if first
extensions from `i` and the strictly higher labels to labels outside that upper set vanish.
Only the presenter at `i` needs to be projective. -/
theorem hasFiniteFlag_standardObjects_Ioi_standardKernel_of_ext_eq_zero
    (i : I) [Projective (P i)]
    (hK : E.hasFiniteFlag (standardObjects P Set.univ) (ModuleCat.of R (standardKernel P i)))
    (he : ∀ k ∈ insert i (Set.Ioi i), ∀ j ∉ Set.Ioi i,
      ∀ x : Ext.{t} (standardQuotient P k) (standardQuotient P j) 1, x = 0) :
    E.hasFiniteFlag (standardObjects P (Set.Ioi i)) (ModuleCat.of R (standardKernel P i)) :=
  hasFiniteFlag_standardObjects_of_hom_eq_zero P hK
    (fun k hk ↦ he k (Set.mem_insert_of_mem i hk)) fun j hj ↦
    (ext_standardQuotient_eq_zero_iff P hj).mp (he i (Set.mem_insert _ _) j hj)

end TauCeti.StratifiedAlgebras
