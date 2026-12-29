/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Limits of derived complete modules

Derived `I`-complete modules are closed under arbitrary limits in `ModuleCat R`.
For any ideal `I` and any index category, the vertex of a limiting cone over a diagram
of derived `I`-complete modules is derived `I`-complete. This extends closure under products
(`TauCeti.IsDerivedComplete.pi`) and kernels (`TauCeti.IsDerivedComplete.ker`) to general diagrams.

## Main results

* `CategoryTheory.Limits.IsLimit.isDerivedComplete` proves that a limiting cone of derived complete
  modules for an arbitrary ideal has a derived complete vertex.

* `TauCeti.ComplexTower.isDerivedComplete_homology_of_isLimit` proves derived completeness of
  homology of a limit by applying the Milnor sequence in two adjacent degrees.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes* (2015), §3.4,
  paragraph after Definition 3.4.1 and Proposition 3.4.4.
* `TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic` for the Milnor sequence.
* For the cochain interpretation, see `TauCeti.ModuleTower.subsingleton_limOne_iff`,
  `TauCeti.ModuleTower.derivedLimitIsoLimComplex` and
  `TauCeti.derivedComplete_iff_isDerivedComplete_homology`.
* The Stacks Project Authors, *The Stacks Project*, More on Algebra, Lemma 15.94.1
  ([Tag 091P](https://stacks.math.columbia.edu/tag/091P)), for the telescope criterion.
-/

public section

open CategoryTheory CategoryTheory.Limits

open TauCeti

universe u v w t

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
  {F : J ⥤ ModuleCat.{t} R}

/-- If every module in `F` is derived `I`-complete, then so is the vertex of any limiting cone. -/
theorem CategoryTheory.Limits.IsLimit.isDerivedComplete {I : Ideal R} {c : Cone F}
    (hc : IsLimit c) (h : ∀ j, IsDerivedComplete I (F.obj j)) :
    IsDerivedComplete I c.pt := by
  rw [isDerivedComplete_iff]
  intro f hf
  rw [← seqTelescope_const]
  exact hc.bijective_seqTelescope fun j ↦ by
    rw [seqTelescope_const]
    exact (h j).bijective hf

namespace TauCeti.ComplexTower

/-- If the difference map is surjective in each degree and the homology of every stage is
derived complete in two adjacent degrees, then the homology of the limit in the second degree
is derived complete. The two outer terms of the Milnor sequence are a quotient of a product
and an inverse limit, respectively. -/
theorem isDerivedComplete_homology_of_isLimit {ι : Type*} {c : ComplexShape ι}
    {C : ComplexTower.{t} R c} {s : Cone C} (hs : IsLimit s)
    (hC : ∀ k, Function.Surjective (C.term k).shift) {i j : ι} (hij : c.Rel i j)
    {I : Ideal R} (hi : ∀ n, IsDerivedComplete I ((C.obj n).homology i))
    (hj : ∀ n, IsDerivedComplete I ((C.obj n).homology j)) :
    IsDerivedComplete I (s.pt.homology j) := by
  have hp : IsDerivedComplete I (C.homology i).Product :=
    IsDerivedComplete.pi fun n ↦ hi (Opposite.op n)
  exact IsDerivedComplete.of_exact (limOneToConeHomology_injective hs hC hij)
    (exact_limOneToConeHomology_coneHomologyToLim hs hC hij)
    (coneHomologyToLim_surjective hs hC j) (hp.quotient_range hp (C.homology i).shift)
    ((C.homology j).isLimitLimCone.isDerivedComplete hj)

end TauCeti.ComplexTower
