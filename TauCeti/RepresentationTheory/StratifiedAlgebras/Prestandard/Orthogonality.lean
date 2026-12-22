/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Ext
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Orthogonality of standards and proper costandards

For a prestandard stratification, testing first extensions from the standards
in an upper set detects vanishing in all positive degrees from their finite flags.
In particular, this test applies to proper costandards. A first extension can
be nonzero only if the target label lies strictly above the source, by the
higher standard flag of the kernel and Hom orthogonality. Relative injectivity
rules out that last case.

The proof works with a preorder, including distinct simples in a single stratum.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2, for the totally ordered case.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §4.1, Theorem 2, for preorders over an
  algebraically closed field.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  {D : LabelledCovers.{u, v} R I} [HasExt.{t} (ModuleCat.{v} R)]
  {N : ModuleCat.{v} R} {s : Set I} {i j : I}

namespace IsPrestandardlyStratified

/-- If first extensions from all standards in an upper set into `N` vanish, then
extensions from each of these standards into `N` vanish in every positive degree. -/
theorem ext_eq_zero_of_isUpperSet (h : IsPrestandardlyStratified D)
    (hs : IsUpperSet s)
    (hN : ∀ k ∈ s, ∀ x : Ext.{t} (standardQuotient D.P k) N 1, x = 0)
    (hi : i ∈ s) {n : ℕ} (x : Ext.{t} (standardQuotient D.P i) N (n + 1)) :
    x = 0 := by
  induction n generalizing i with
  | zero => exact hN i hi x
  | succ n ih =>
    by_contra hx
    obtain ⟨k, hik, y, hy⟩ := h.exists_gt_ext_ne_zero hx
    exact hy (ih (hs hik.le hi) y)

/-- The positive right perpendicular of the standard flags on an upper set
is determined by degree one on the generators. -/
theorem positiveExtRightOrthogonal_hasFiniteFlag_standardObjects_iff
    (h : IsPrestandardlyStratified D)
    (hs : IsUpperSet s) :
    ((ExactStructure.abelian _).hasFiniteFlag
      (standardObjects D.P s)).positiveExtRightOrthogonal.{t} N ↔
      ∀ k ∈ s, ∀ x : Ext.{t} (standardQuotient D.P k) N 1, x = 0 := by
  constructor
  · intro hN k hk x
    exact ObjectProperty.extRightOrthogonal_iff.mp
      (ObjectProperty.positiveExtRightOrthogonal_iff.mp hN 0)
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P hk)) x
  · intro hN
    refine ObjectProperty.positiveExtRightOrthogonal_iff.mpr fun n ↦
      ObjectProperty.extRightOrthogonal_iff.mpr ?_
    intro M hM x
    by_contra hx
    obtain ⟨k, hk, y, hy⟩ := exists_standardQuotient_ext_ne_zero hM hx
    exact hy (h.ext_eq_zero_of_isUpperSet hs hN hk y)

variable {E : I → ModuleCat.{v} R} {ι : ∀ k, D.L k ⟶ E k}
  [∀ k, Injective (E k)]

/-- Standards and proper costandards are orthogonal in every positive degree. -/
theorem ext_standardQuotient_properCostandard_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ k, IsEssentialMono (ι k)) {n : ℕ}
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) (n + 1)) :
    x = 0 := by
  refine h.ext_eq_zero_of_isUpperSet isUpperSet_univ ?_ (Set.mem_univ i) x
  intro k _ y
  by_cases hkj : k < j
  · exact ext_standardQuotient_properCostandard_eq_zero_of_lt hι hkj y
  by_contra hy
  obtain ⟨l, hkl, z, hz⟩ := h.exists_gt_ext_ne_zero hy
  exact hz (Ext.addEquiv₀.map_eq_zero_iff.mp
    (hom_standardQuotient_properCostandard_eq_zero hι (fun e : l = j ↦ hkj (e ▸ hkl))
      (Ext.addEquiv₀ z)))

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
