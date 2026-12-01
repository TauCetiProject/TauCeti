/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Character agreement on a double coset

A function which transforms by characters on the left and the right can be nonzero at a
representative only if the two characters agree on its stabilizing pairs. In a Bessel amplitude
this eliminates the non-agreeing reductions after unfolding establishes the transformation law.

This cancellation is the algebraic step of `New.Filling.amplitudeSum_eq_zero_of_not_agrees` in
[lsernau/grh-lean, `New/Spanning/Unfolding/AmplitudeSums.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean
-/

public section

namespace TauCeti

/-- The value of a bi-equivariant function vanishes at a point with a stabilizing pair on which
its characters disagree. The stabilizing equation `u * s = s * v` corresponds to the action by
left translation and right inverse translation. -/
theorem eq_zero_of_ne_characters_of_mul_eq_mul {k G E : Type*} [CommRing k] [IsDomain k]
    [Group G] [AddCommGroup E] [Module k E] [Module.IsTorsionFree k E] {H K : Subgroup G}
    (χ : H →* kˣ) (ψ : K →* kˣ) (A : G → E)
    (hA : ∀ (s : G) (u : H) (v : K),
      A ((u : G) * s * (v : G)⁻¹) = ((χ u : k) * ((ψ v)⁻¹ : kˣ)) • A s)
    {s : G} {u : H} {v : K} (hfix : (u : G) * s = s * (v : G)) (hne : χ u ≠ ψ v) :
    A s = 0 := by
  have he := hA s u v
  rw [hfix, mul_inv_cancel_right] at he
  have hscalar : (χ u : k) * ((ψ v)⁻¹ : kˣ) ≠ 1 := by
    intro h
    exact hne (mul_inv_eq_one.mp (Units.ext h))
  have hann : ((χ u : k) * ((ψ v)⁻¹ : kˣ) - 1) • A s = 0 := by
    rw [sub_smul, one_smul, ← he, sub_self]
  exact (smul_eq_zero.mp hann).resolve_left (sub_ne_zero.mpr hscalar)

end TauCeti
