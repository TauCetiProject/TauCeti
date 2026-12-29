/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Limits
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

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes* (2015), §3.4,
  paragraph after Definition 3.4.1.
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
