/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.RelativeProjective
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.RelativeInjective

/-!
# First extensions from standards to proper costandards

The proper costandard at `j` is injective with respect to inclusions whose
quotient is supported strictly below `j`. Extend a map to the ambient injective.
Each defining test for the proper costandard then factors through the quotient,
where it vanishes. This handles the increasing-label case of first-extension
orthogonality without a stratification assumption. Relative projectivity
handles the reverse inequality.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2(vi), for the totally ordered case.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R}
variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}
  {i j : I}

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- If `i < j`, every first extension from the standard at `i` to the proper
costandard at `j` vanishes. Outside the strict lower set of `j`, essential
embeddings into the ambient modules suffice independently of the marks. -/
theorem ext_standardQuotient_properCostandard_eq_zero_of_lt [Injective (E j)]
    (hu : ∀ k, ¬ k < j → ∃ t : D.L k ⟶ E k, IsEssentialMono t) (hij : i < j)
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  have hS := (standardKernel D.P i).shortExact_quotientShortComplex
  exact hS.ext_eq_zero_of_exists_f_comp_eq
    (exists_comp_properCostandard_of_shortExact ι hS
      (fun k hk ↦ D.hom_eq_zero_of_supportedOn (hu k hk).choose_spec
        (supportedOn_standardQuotient D i) (fun h ↦ hk (lt_of_le_of_lt h hij)))) x

/-- First extensions vanish for comparable labels even without a stratification.
In particular this suffices for a total preorder, including tied labels. -/
theorem ext_standardQuotient_properCostandard_eq_zero_of_comparable
    [Injective (E j)] (hu : ∀ k, ¬ k < j → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ k, ¬ k ≤ j → Injective (E k))
    (hij : i ≤ j ∨ j ≤ i)
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  by_cases h : j ≤ i
  · exact ext_standardQuotient_eq_zero_of_supportedOn
      ((D.supportedOn_le_supportedOn_iff _ _).mpr (fun _ hk ↦ le_trans hk h) _
        (supportedOn_properCostandard_of_mono j
          (fun k hk ↦ (hu k (fun h ↦ hk h.le)).imp fun _ ht ↦ ht.mono) hE)) x
  exact ext_standardQuotient_properCostandard_eq_zero_of_lt hu
    (lt_of_le_not_ge (hij.resolve_right h) h) x

end TauCeti.StratifiedAlgebras
