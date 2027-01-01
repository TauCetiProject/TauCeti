/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Semisimple
import TauCeti.RepresentationTheory.Intertwining.Subgroup
import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke

/-!
# Projectivity and injectivity for a fixed central character

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, and `H` an open subgroup of a
topological group `G` such that `H ⊔ Z(G)` has finite index in `G`. Assume that the compact open
subgroups of `H` form a neighbourhood basis of `1`. Let `σ` be a smooth representation of `G` whose
restriction to `H` is compact, for instance a representation that is compact modulo the centre, if
`H ∩ Z(G)` is compact
(`Representation.HasCompactMatrixCoefficientsModCenter.comp_subtype`). If the centre of `G` is not
compact, such a `σ` is usually not projective among the smooth representations of `G`. But it is
projective among those on which the centre acts by a given character. This file proves that if the
centre acts on `σ` and on a smooth representation `τ` through the same scalars, then maps from `σ`
to a quotient of `τ` lift to `τ`. If the restriction of `σ` to `H` is admissible, then maps from a
subrepresentation of `τ` to `σ` extend to `τ`.

As a representation of `H`, `σ` has both properties. A lift or an extension which is equivariant
under `H` is equivariant under `H ⊔ Z(G)`, since the centre acts by the same scalars on both sides.
It can then be averaged over the finite set `G ⧸ (H ⊔ Z(G))`. Instead of the centre one can take any
subgroup that acts by scalars. Of the smoothness of `τ` only that of its restriction to `H` is used,
so that `H` need not be open.

## Main results

* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_apply_eq_smul`:
  lifting along surjections for a fixed central character.
* `Representation.HasCompactMatrixCoefficients.exists_comp_eq_of_injective_of_apply_eq_smul`:
  extension along injections for a fixed central character.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5 and Chapter II, §3.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, Theorem 5.4.1.
-/

public section

namespace Representation

variable {𝕜 G U U' W : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U'] [AddCommGroup W] [Module 𝕜 W]
  {τ : Representation 𝕜 G U} {τ' : Representation 𝕜 G U'} {σ : Representation 𝕜 G W}
  {H Z : Subgroup G} [(H ⊔ Z).FiniteIndex] [HasCompactMatrixCoefficients (σ.comp H.subtype)]
  {ω : Z → 𝕜}

/-- **Lifting for a fixed central character.** Let `H` and `Z` be subgroups of `G`, for instance `Z`
the centre, such that `H ⊔ Z` has finite index and the compact open subgroups of `H` form a
neighbourhood basis of `1`. Let `σ` be a representation of `G` whose restriction to `H` is compact,
and `p : τ → τ'` a surjective intertwining map from a representation `τ` that is smooth on `H`, for
instance a smooth one, and on which `Z` acts by the same scalars as on `σ`. Then every intertwining
map from `σ` to `τ'` lifts to `τ`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_apply_eq_smul
    (hH : TauCeti.HasCofinalUnitProOrder 𝕜 H)
    (hσ : ∀ (z : Z) w, σ z w = ω z • w) (hτ : ∀ (z : Z) v, τ z v = ω z • v)
    [IsSmooth (τ.comp H.subtype)] (p : IntertwiningMap τ τ') (hp : Function.Surjective p)
    (f : IntertwiningMap σ τ') :
    ∃ g : IntertwiningMap σ τ, p.comp g = f := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_surjective hH
    (p.res H.subtype) (by simpa using hp) (f.res H.subtype)
  obtain ⟨g₁, hg₁⟩ := g.exists_forall_apply_eq_of_apply_eq_smul hσ hτ
  obtain ⟨g', hg'⟩ := IntertwiningMap.exists_comp_comp_eq_of_isUnit_index
    (H := H ⊔ Z) (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero).isUnit
    (IntertwiningMap.id σ) p f g₁ fun w ↦ by
      rw [IntertwiningMap.id_apply, hg₁]
      simpa using congr($hg w)
  exact ⟨g', IntertwiningMap.ext <| by
    simpa only [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_id, LinearMap.comp_id]
      using congrArg IntertwiningMap.toLinearMap hg'⟩

/-- **Extension for a fixed central character.** Let `H` and `Z` be subgroups of `G`, for instance
`Z` the centre, such that `H ⊔ Z` has finite index and the compact open subgroups of `H` form a
neighbourhood basis of `1`. Let `σ` be a representation of `G` whose restriction to `H` is compact
and admissible, and `i : τ' → τ` an injective intertwining map to a representation `τ` that is
smooth on `H`, for instance a smooth one, and on which `Z` acts by the same scalars as on `σ`. Then
every intertwining map from `τ'` to `σ` extends to `τ`. -/
theorem HasCompactMatrixCoefficients.exists_comp_eq_of_injective_of_apply_eq_smul
    [IsAdmissible (σ.comp H.subtype)] (hH : TauCeti.HasCofinalUnitProOrder 𝕜 H)
    (hσ : ∀ (z : Z) w, σ z w = ω z • w) (hτ : ∀ (z : Z) v, τ z v = ω z • v)
    [IsSmooth (τ.comp H.subtype)] (i : IntertwiningMap τ' τ) (hi : Function.Injective i)
    (f : IntertwiningMap τ' σ) :
    ∃ g : IntertwiningMap τ σ, g.comp i = f := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  obtain ⟨g, hg⟩ := HasCompactMatrixCoefficients.exists_comp_eq_of_injective hH
    (i.res H.subtype) (by simpa using hi) (f.res H.subtype)
  obtain ⟨g₁, hg₁⟩ := g.exists_forall_apply_eq_of_apply_eq_smul hτ hσ
  obtain ⟨g', hg'⟩ := IntertwiningMap.exists_comp_comp_eq_of_isUnit_index
    (H := H ⊔ Z) (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero).isUnit
    i (IntertwiningMap.id σ) f g₁ fun w ↦ by
      rw [IntertwiningMap.id_apply, hg₁]
      simpa using congr($hg w)
  exact ⟨g', IntertwiningMap.ext <| by
    simpa only [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_id, LinearMap.id_comp]
      using congrArg IntertwiningMap.toLinearMap hg'⟩

end Representation
