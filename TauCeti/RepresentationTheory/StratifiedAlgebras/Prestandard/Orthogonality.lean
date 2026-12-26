/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Ext
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Orthogonality of standards and proper costandards

For a prestandard stratification, we apply the upper-set vanishing criterion
to the full set of labels and a proper costandard target. A first extension can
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
  {i j : I}

namespace IsPrestandardlyStratified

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
