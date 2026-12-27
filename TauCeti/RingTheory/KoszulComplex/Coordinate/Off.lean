/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.NoCommonZero
public import TauCeti.RingTheory.KoszulComplex.Coordinate.Open.Basic

/-!
# Linear equations off the common kernel

The restricted coordinate complex is the smooth Koszul complex on the open
domain. If the domain misses the common kernel, `exactAt_of_noCommonZero`
therefore applies in every degree.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

/-- The equations on an open set are the linear combination of the restricted coordinates. -/
theorem equationsOn_eq_linearCombination :
    equationsOn L U = Fintype.linearCombination C^∞⟮𝓘(ℝ, E), U; ℝ⟯
      (fun i ↦ ContMDiffMap.restrictAlgHom U (ContMDiffMap.Hyperplane.coordinate (L i))) := by
  apply LinearMap.ext
  intro w
  rw [equationsOn_apply, Fintype.linearCombination_apply]
  rfl

end TauCeti.koszulComplex.Smooth
