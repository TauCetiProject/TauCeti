/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat

/-!
# Adjacent-swap averaging at pro-`p` Iwahori level

Let `K` be a valued field with valuation subring `𝒪`, `m` a finite linear order, and
`I₁ ⊆ GL_m(K)` the image of `TauCeti.iwahoriOne m 𝒪`.

## Main results

* `Representation.map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit`: for
  `a ⋖ b`, an `I₁`-invariant `φ : V →ₗ[R] W`, and `z` fixed by integral `x_{ab}(r)`, `e_{I₁}` drops
  out of `φ (ρ (permutationGL (swap a b)) (e_{I₁} z))`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.IsExponent.apply_permGL_swap_compactMean_of_forall_transvectionGL`.
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m]

/-- For adjacent indices `a ⋖ b`, an `I₁`-invariant linear map `φ : V →ₗ[R] W`, and a vector `z`
fixed by all integral upper transvections `x_{ab}(r)` (`r ∈ 𝒪`), the pro-`p` Iwahori average drops
out of `φ (ρ (permutationGL (swap a b)) (e_{I₁} z))`. -/
theorem map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit {W : Type*}
    [AddCommMonoid W] [Module R W] (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) (φ : V →ₗ[R] W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ v : V, φ (ρ g v) = φ v)
    {z : V} (hz : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne (r : K)) z = z) :
    φ (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI z)) =
      φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  refine map_apply_smoothAverage_of_factor ρ _ hI φ hφ fun k hk ↦ ?_
  obtain ⟨r, hr⟩ := TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne
    (A := (Valued.v (R := K)).valuationSubring) hab hk
  refine ⟨k * TauCeti.transvectionUnit hab.ne (r : K), (TauCeti.transvectionUnit hab.ne (r : K))⁻¹,
    (mul_inv_cancel_right _ _).symm, hr, ?_⟩
  simpa [TauCeti.transvectionUnit_inv] using hz (-r)

end Representation
