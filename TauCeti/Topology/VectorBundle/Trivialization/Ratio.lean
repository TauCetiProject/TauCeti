/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Quotients of coordinates in a bundle with model fibre `𝕜`

A linear trivialization of a vector bundle with model fibre the scalar field `𝕜` reads each vector
of a fibre as a scalar. Changing the trivialization multiplies these scalars in a fibre by one
nonzero factor, the scalar coordinate change
(`Bundle.Trivialization.apply_coordChangeL_eq_scalarCoordChange_mul`). So the quotient of the
coordinates of two vectors of a fibre does not depend on the trivialization
(`Bundle.Trivialization.snd_div_snd_eq`): it is a function on the bundle, as for the quotient of
two sections of a line bundle.
-/

public section

open Bundle

namespace Bundle.Trivialization

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace 𝕜 E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]

/-- In a bundle with model fibre `𝕜`, two linear trivializations give the same quotient of the
coordinates of two vectors of a fibre. -/
theorem snd_div_snd_eq (e e' : Trivialization 𝕜 (π 𝕜 E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (v w : E b) :
    (e ⟨b, v⟩).2 / (e ⟨b, w⟩).2 = (e' ⟨b, v⟩).2 / (e' ⟨b, w⟩).2 := by
  -- the coordinates in `e'` are those in `e` times the scalar coordinate change
  set q := ContinuousLinearEquiv.refl 𝕜 𝕜
  have h (u : E b) : (e' ⟨b, u⟩).2 = e.scalarCoordChange e' q q b * (e ⟨b, u⟩).2 := by
    rw [← e.coordChangeL_apply_snd 𝕜 e' (p := ⟨b, u⟩) hb hb']
    exact e.apply_coordChangeL_eq_scalarCoordChange_mul e' q q b _
  rw [h v, h w, mul_div_mul_left _ _ (e.scalarCoordChange_ne_zero e' q q b)]

end Bundle.Trivialization
