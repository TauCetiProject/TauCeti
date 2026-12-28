/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Approximation
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom

/-!
# Strict inclusions under tilting

A continuous homomorphism from a perfectoid Tate ring to a complete Hausdorff uniform
Tate ring is a topological embedding if and only if its tilt is. This includes maps
between perfectoid Tate rings. Neither ring needs to be nonzero.

The gauges are normalized by a compatible system of roots and its image. Sharp
preserves these gauges, so an isometry on tilts gives equality of gauges on sharps.
For any nonzero input, sharp approximation makes the residual strictly smaller.
Contractivity and the ultrametric inequality then give equality on the original input.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017,
  Theorem 2.4.3 and Lemma 2.8.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory II*, Lemma 3.3.23.
-/

public section

open TauCeti.Huber Topology

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [Fact p.Prime] {A B : Type*}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsUniform A]
  [Fact (IsTopologicallyNilpotent (p : A))] [IsPerfectoidTateRing p A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))]

/-- Preservation of the spectral gauges is equivalent to preservation on the tilts.
It suffices for the pseudouniformisers themselves to match. -/
theorem gauge_map_eq_iff [IsTateRing (uniformTilt p A)] [IsUniform (uniformTilt p A)]
    [IsTateRing (uniformTilt p B)] [IsUniform (uniformTilt p B)]
    (ϖ : PseudoUniformizerRoots p A) (ψ : PseudoUniformizerRoots p B)
    (f : A →+* B) (hf : Continuous f) (h : f (ϖ.root 0) = ψ.root 0) :
    (∀ y, ψ.tiltRoots.gauge (map f hf y) = ϖ.tiltRoots.gauge y) ↔
      ∀ a, ψ.gauge (f a) = ϖ.gauge a := by
  simp only [← gauge_sharp_tiltRoots, coeff_map]
  refine ⟨fun he a ↦ ?_, fun he _ ↦ he _⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨y, hy, hya⟩ := exists_gauge_sub_sharp_le ϖ a
  have ha₀ := (apply_nonneg ϖ.gauge a).lt_of_ne' (mt ϖ.gauge_eq_zero_iff.mp ha)
  have hsmall : ψ.gauge (f (a - coeff p A 0 y)) < ψ.gauge (f (coeff p A 0 y)) := by
    rw [he y, hya]
    exact ((ϖ.gauge_map_le ψ f hf h _).trans hy).trans_lt
      (mul_lt_of_lt_one_left ha₀ (ϖ.gauge_lt_one_iff.mpr Fact.out))
  have heq := ψ.isNonarchimedean_gauge.add_eq_left_of_lt (map_neg_eq_map _) hsmall
  rwa [← map_add, add_sub_cancel, he y, hya] at heq

/-- **Strict inclusions correspond under tilting.** A continuous homomorphism from a
perfectoid Tate ring to a complete Hausdorff uniform Tate ring is a topological embedding
exactly when its tilt is. The target need not be perfectoid. -/
@[simp]
theorem isEmbedding_map_iff (f : A →+* B) (hf : Continuous f) :
    IsEmbedding (map (p := p) f hf) ↔ IsEmbedding f := by
  obtain ⟨ϖ⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let ψ := ϖ.map f hf
  have h : f (ϖ.root 0) = ψ.root 0 := (ϖ.root_map f hf 0).symm
  let := (RingHom.id A).isTateRing_uniformTilt (p := p) continuous_id
  let := f.isTateRing_uniformTilt (p := p) hf
  let := (RingHom.id A).isPerfectoidTateRing_uniformTilt (p := p) continuous_id
  let := f.isPerfectoidTateRing_uniformTilt (p := p) hf
  let := IsPerfectoidTateRing.isUniform p (R := uniformTilt p A)
  let := IsPerfectoidTateRing.isUniform p (R := uniformTilt p B)
  have ht : map f hf (ϖ.tiltRoots.root 0) = ψ.tiltRoots.root 0 := by
    simp [ψ]
  rw [isEmbedding_iff_isInducing, isEmbedding_iff_isInducing,
    ϖ.tiltRoots.isInducing_iff_gauge_eq ψ.tiltRoots _ ht,
    ϖ.isInducing_iff_gauge_eq ψ f h]
  exact gauge_map_eq_iff ϖ ψ f hf h

end TauCeti.Perfectoid.uniformTilt
