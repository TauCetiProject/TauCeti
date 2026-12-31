/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.ExceptionalSequence
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains

/-!
# Exceptional sequences of standard modules

In any linear extension of a quasihereditary order the original trace standards
form an exceptional sequence. A nonzero map between standards respects the order
by `le_of_standardQuotient_hom_ne_zero`, and a nonzero extension of positive degree
strictly increases the label by `IsPrestandardlyStratified.lt_of_positive_ext_ne_zero`.

For a total order, exceptionality supplies the first-extension test in
`isPrestandardlyStratified_iff`. Thus quasiheredity can be tested using the
exceptional sequence and arbitrary standard flags of the labelled projectives.

## References

* H. Krause, [Highest weight categories and recollements](https://arxiv.org/abs/1506.01485v3),
  the exceptionality assertion of Proposition 5.7.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  [HasExt.{t} (ModuleCat.{v} R)]

/-- The standards form an exceptional sequence in any linear extension of `I`.
More generally, `e` can select any family of labels with no later label below or
equal to an earlier one. The standards use the original partial order on `I`. -/
theorem IsQuasihereditary.isExceptionalSequence {D : LabelledCovers.{u, v} R I}
    (h : IsQuasihereditary D) {J : Type w'} [LT J] (e : J → I)
    (he : ∀ ⦃i j⦄, j < i → ¬ e i ≤ e j) :
    IsExceptionalSequence.{t} (standardQuotient D.P ∘ e) := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  have hdiv := (hasDivisionStandardEnds_def D).mp hd
  refine ⟨fun i ↦ (hdiv (e i)).1, fun i ↦ (hdiv (e i)).2, ?_, ?_⟩
  · intro i n x
    by_contra hx
    exact lt_irrefl _ (hs.lt_of_positive_ext_ne_zero hx)
  · intro i j hji n x
    cases n with
    | zero =>
      apply Ext.addEquiv₀.map_eq_zero_iff.mp
      by_contra hf
      exact he hji (le_of_standardQuotient_hom_ne_zero D.P hf)
    | succ n =>
      by_contra hx
      exact he hji (hs.lt_of_positive_ext_ne_zero hx).le

/-- For a total order, quasiheredity is equivalent to exceptionality of the standards
and the existence of a standard flag on every labelled projective cover. There is
no order restriction on the factors of these flags. -/
theorem isQuasihereditary_iff_isExceptionalSequence_and_hasFiniteFlag
    [Std.Total (α := I) (· ≤ ·)] (D : LabelledCovers.{u, v} R I) :
    IsQuasihereditary D ↔ IsExceptionalSequence.{t} (standardQuotient D.P) ∧
      ∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) (D.P i) := by
  constructor
  · intro h
    exact ⟨h.isExceptionalSequence id (fun _ _ hji ↦ hji.not_ge),
      ((isPrestandardlyStratified_iff D).mp ((isQuasihereditary_def D).mp h).1).1⟩
  · rintro ⟨he, hp⟩
    refine (isQuasihereditary_def D).mpr ⟨(isPrestandardlyStratified_iff D).mpr ⟨hp, ?_⟩,
      (hasDivisionStandardEnds_def D).mpr fun i ↦ ⟨he.not_isZero i, he.isIso_of_ne_zero i⟩⟩
    intro i j hij x
    have hji := (total_of (· ≤ ·) j i).elim id (not_lt_iff_le_imp_ge.mp hij)
    exact he.positive_ext_eq_zero_of_le hji x

end TauCeti.StratifiedAlgebras
