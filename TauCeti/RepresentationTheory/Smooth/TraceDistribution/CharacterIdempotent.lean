/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Hecke.CharacterIdempotent
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CentralCharacter

/-!
# The trace of the idempotent attached to a character of a subgroup

Let `Z` be a closed normal subgroup of a topological group `G`, for instance its centre, let `H` be
an open subgroup of `G` which contains `Z` and is compact modulo `Z`, and let `ψ` be a smooth
character of `H` with values in `ℝ` or `ℂ`. For a Haar measure `μ` on `G ⧸ Z`, the function

`e_H^ψ(g) = ψ(g)⁻¹ / vol(H / Z)` for `g ∈ H`, and `e_H^ψ(g) = 0` otherwise

(`Subgroup.characterIdempotent`) is a test function with central character `ω⁻¹`, where `ω` is the
restriction of `ψ` to `Z`. On a smooth representation `ρ` of `G` on which `Z` acts through `ω`, it
acts as a projection onto the space of vectors on which `H` acts through `ψ`. So its trace is the
dimension of this space, if `ρ` has finite-dimensional invariants.

## Main results

* `Representation.traceDistributionMod_characterIdempotentMod`: the trace of `ρ(e_H^ψ)` is the
  dimension of the space of vectors on which `H` acts through `ψ`, which is finite
  (`Representation.finiteDimensional_of_isProj_leftSmoothEnd`).

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.
-/

public section

open LocallyConstant MeasureTheory Subgroup TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {G 𝕜 V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z H : Subgroup G} [Z.Normal] [T2Space (G ⧸ Z)] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ψ : H →* 𝕜ˣ} {ω : Z →* 𝕜ˣ} [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 G V)
  [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants] (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
  (hG : HasCofinalUnitProOrder 𝕜 G) (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure]
  (hH : IsOpen (H : Set G)) (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z)))
  (hψ : IsSmoothCharacter ψ) (hZ : Z ≤ H) (hω : ∀ z : Z, ω z = ψ ⟨z, hZ z.property⟩)

/-- **The trace of the idempotent `e_H^ψ`** on `ρ` is the dimension of the space of vectors on which
`H` acts through `ψ`. -/
theorem traceDistributionMod_characterIdempotentMod :
    ρ.traceDistributionMod hρ hG (characterIdempotentMod H μ hH hHc hψ hZ hω)
        (ofMeasureRCLike 𝕜 μ) = Module.finrank 𝕜 (charEigenspace (ρ.comp H.subtype) ψ) := by
  rw [traceDistributionMod_apply]
  exact smoothTrace_eq_finrank_of_isProj hG
    (ρ.isProj_integratedActionMod_characterIdempotentMod hρ μ hH hHc hψ hZ hω)

end Representation
