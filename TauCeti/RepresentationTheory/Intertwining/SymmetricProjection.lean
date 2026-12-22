/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Intertwining symmetric projections

For a representation `ρ` of a monoid on an inner product space, an intertwining map `p` from `ρ`
to itself that is a symmetric projection is the orthogonal projection onto its range, and that
orthogonal projection commutes with the action. No unitarity of `ρ` is needed.

These lemmas are extracted from TauCetiProject/TauCeti#50604 by sqrt-of-2, where they were
inline steps of the spreading argument.

## Main statements

* `Representation.IntertwiningMap.apply_eq_starProjection_range`: an intertwining symmetric
  projection is the orthogonal projection onto its range.
* `Representation.IntertwiningMap.starProjection_range_apply_comm`: this orthogonal projection
  commutes with the action.
-/

public section

namespace Representation.IntertwiningMap

variable {𝕜 G T : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
  {ρ : Representation 𝕜 G T} {p : ρ.IntertwiningMap ρ}

/-- An intertwining symmetric projection is the orthogonal projection onto its range. -/
theorem apply_eq_starProjection_range (hp : p.toLinearMap.IsSymmetricProjection)
    [p.range.toSubmodule.HasOrthogonalProjection] (x : T) :
    p x = p.range.toSubmodule.starProjection x := by
  obtain ⟨_, hproj⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp
  have hp' : p.toLinearMap = p.range.toSubmodule.starProjection.toLinearMap := by
    simpa only [IntertwiningMap.range_toSubmodule] using hproj
  exact DFunLike.congr_fun hp' x

/-- The orthogonal projection onto the range of an intertwining symmetric projection commutes with
the action. -/
theorem starProjection_range_apply_comm (hp : p.toLinearMap.IsSymmetricProjection)
    [p.range.toSubmodule.HasOrthogonalProjection] (g : G) (x : T) :
    p.range.toSubmodule.starProjection (ρ g x) = ρ g (p.range.toSubmodule.starProjection x) := by
  simpa only [apply_eq_starProjection_range hp] using IntertwiningMap.isIntertwining ρ ρ p g x

end Representation.IntertwiningMap
