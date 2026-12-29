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

The head sequence of a standard then rules out first extensions from its simple
head to proper costandards outside its support. Both results work for preorders,
including distinct simples in a single stratum.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2, for the totally ordered case.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §4.1, Theorem 2, for preorders over an
  algebraically closed field.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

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

/-- If the standard at `j` is supported on `s`, there are no first extensions
from the simple at `j` to a proper costandard with label outside `s`. -/
theorem ext_simple_properCostandard_eq_zero_of_supportedOn
    (h : IsPrestandardlyStratified D) {s : Set I}
    (hι : ∀ i, IsEssentialMono (ι i)) (hi : i ∉ s)
    (hΔ : D.supportedOn s (standardQuotient D.P j))
    (x : Ext.{t} (D.L j) (properCostandard ι i) 1) : x = 0 := by
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (standardHead D j le_rfl))
    inferInstance inferInstance
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs _ x
    (h.ext_standardQuotient_properCostandard_eq_zero hι _) (add_zero 1)
  have hy0 := D.hom_eq_zero_of_supportedOn (isEssentialMono_properCostandardSocle ι i (hι i))
    ((D.supportedOn s).prop_of_mono (kernel.ι (standardHead D j le_rfl)) hΔ) hi
    (Ext.addEquiv₀ y)
  have hy' : y = 0 := Ext.addEquiv₀.map_eq_zero_iff.mp hy0
  rw [hy', Ext.comp_zero] at hy
  exact hy.symm

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
