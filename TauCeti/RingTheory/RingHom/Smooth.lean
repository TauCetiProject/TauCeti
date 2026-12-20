/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.Algebra.Category.Ring.FinitePresentation

/-!
# Smooth ring maps out of filtered colimits

For a small filtered colimit of commutative rings `A = colim Aᵢ`,
`RingHom.Smooth.preIndSpreads` shows that every smooth `A`-algebra is the base change of
a smooth `Aᵢ`-algebra for some `i`. The transition maps need not be injective.

Geometrically, an affine scheme smooth over `Spec A` has a smooth affine model over
some `Spec Aᵢ`. The model is chosen as part of the descent.

## References

* Judith Ludwig and Christian Merten, `Algebra.Smooth.exists_subalgebra_fg` in Mathlib,
  for the smooth model over a finite type ring
  ([Stacks Project, Tag 00TP](https://stacks.math.columbia.edu/tag/00TP)).
* `RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType` in Tau Ceti,
  for passage from this model to a stage of the diagram.
-/

public section

universe u

open CategoryTheory

namespace RingHom

/-- A smooth map out of a small filtered colimit of commutative rings is the pushout
of a smooth map out of one stage. -/
instance Smooth.preIndSpreads :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty Smooth : MorphismProperty CommRingCat.{u}) := by
  refine Smooth.isStableUnderBaseChange.preIndSpreads_of_exists_finiteType ?_
  intro A B _ _ _ hf
  have := smooth_algebraMap.mp hf
  obtain ⟨A₀, B₀, _, _, hfg, hs, e⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
    (Subalgebra.fg_iff_finiteType A₀).mp hfg, smooth_algebraMap.mpr hs, e⟩

end RingHom
