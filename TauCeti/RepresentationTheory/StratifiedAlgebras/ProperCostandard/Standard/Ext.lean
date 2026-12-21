/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.RelativeProjective
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Relative injectivity of proper costandards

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

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}

section

variable [LT I] (ι : ∀ i, L i ⟶ E i) {j : I} [Injective (E j)]

/-- A map into the proper costandard extends across a monomorphism if its cokernel
has no maps to any of the excluded ambient modules. -/
theorem exists_comp_properCostandard_of_shortExact {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (h : ∀ k, ¬ k < j → ∀ f : S.X₃ ⟶ E k, f = 0)
    (a : S.X₁ ⟶ properCostandard ι j) :
    ∃ b : S.X₂ ⟶ properCostandard ι j, S.f ≫ b = a := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨g, hg⟩ := Injective.factors (a ≫ properCostandardι ι j) S.f
  have ht : ∀ k, ¬ k < j → ∀ f : E j ⟶ E k, ι j ≫ f = 0 → g ≫ f = 0 := by
    intro k hk f hf
    have hz : S.f ≫ g ≫ f = 0 := by
      rw [← Category.assoc, hg, Category.assoc,
        properCostandardι_comp_eq_zero ι j hk f hf, comp_zero]
    obtain ⟨b, hb⟩ := hS.exact.desc' _ hz
    rw [← hb, h k hk b, comp_zero]
  refine ⟨properCostandardLift ι j g ht, ?_⟩
  apply (cancel_mono (properCostandardι ι j)).mp
  rw [Category.assoc, properCostandardLift_ι, hg]

end

variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}
  {i j : I}

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- For increasing labels, the projective presentation of the standard and
relative injectivity of the proper costandard give first-extension vanishing. -/
theorem ext_standardQuotient_properCostandard_eq_zero_of_lt [Injective (E j)]
    (hι : ∀ k, IsEssentialMono (ι k)) (hij : i < j)
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  have hS := (standardKernel D.P i).shortExact_quotientShortComplex
  exact hS.ext_eq_zero_of_exists_f_comp_eq
    (exists_comp_properCostandard_of_shortExact ι hS
      (fun k hk ↦ D.hom_eq_zero_of_supportedOn (hι k) (supportedOn_standardQuotient D i)
        (fun h ↦ hk (lt_of_le_of_lt h hij)))) x

variable [∀ k, Injective (E k)]

omit [HasExt (ModuleCat.{v} R)] in
/-- A proper costandard is supported on the weak lower set of its label. -/
theorem supportedOn_properCostandard (hι : ∀ k, IsEssentialMono (ι k)) (j : I) :
    D.supportedOn {k | k ≤ j} (properCostandard ι j) := by
  have := (hι j).mono
  refine (D.supportedOn_iff _ _).mpr fun k hk f ↦ ?_
  obtain ⟨a, ha⟩ := exists_comp_properCostandardSocle (hι k)
    (fun h ↦ hk h.le) (𝟙 (D.P k)) f
  have hz := (D.supportedOn_iff {j} _).mp ((D.supportedOn_simple_iff {j} j).mpr rfl)
    k (fun e ↦ hk (le_of_eq e)) a
  rw [← ha, hz, zero_comp]

/-- First extensions vanish for comparable labels even without a stratification.
In particular this suffices for a total preorder, including tied labels. -/
theorem ext_standardQuotient_properCostandard_eq_zero_of_comparable
    (hι : ∀ k, IsEssentialMono (ι k)) (hij : i ≤ j ∨ j ≤ i)
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  by_cases h : j ≤ i
  · exact ext_standardQuotient_eq_zero_of_supportedOn
      ((D.supportedOn_le_supportedOn_iff _ _).mpr (fun _ hk ↦ le_trans hk h) _
        (supportedOn_properCostandard hι j)) x
  exact ext_standardQuotient_properCostandard_eq_zero_of_lt hι
    (lt_of_le_not_ge (hij.resolve_right h) h) x

end TauCeti.StratifiedAlgebras
