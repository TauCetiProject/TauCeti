/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Topology.Algebra.PointTopology.Basic
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.PointTopology.Dynamic

/-!
# Contraction of dynamic unipotent subgroups over a discretely valued field

Let `E` be a field with a discrete valuation, `𝒪[E]` its valuation ring with maximal ideal `𝓂[E]`,
and `λ` a cocharacter of an affine group `G` over a commutative ring `R` of which `E` is an algebra,
for instance `R = E` or `R = 𝒪[E]`. Let `ϖ ≠ 0` lie in `𝓂[E]`, for instance a uniformizer.
Conjugation by powers of `λ(ϖ)` contracts `U(λ)(E)` to the identity, and conjugation by powers of
`λ(ϖ)⁻¹` contracts `U(-λ)(E)` to the identity. This is the case of powers of `ϖ` in
`TauCeti.Cocharacter.tendsto_pointsHom_conj_nhds_one`, which holds over any topological semiring.

## Main results

* `TauCeti.Cocharacter.exists_mem_maximalIdeal_coe_eq_unit`: there are such elements `ϖ`.
* `TauCeti.Cocharacter.tendsto_pow_conj_nhds_one`: powers of `λ(ϖ)` contract `U(λ)(E)`.
* `TauCeti.Cocharacter.tendsto_inv_pow_conj_nhds_one`: powers of `λ(ϖ)⁻¹` contract `U(-λ)(E)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
-/

public section

open Filter Topology ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.Cocharacter

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
  [IsDiscreteValuationRing 𝒪[E]] {R H : Type*} [CommRing R] [Algebra R E] [CommRing H]
  [HopfAlgebra R H] {l : H →ₐc[R] LaurentPolynomial R} {ϖ : 𝒪[E]} {t : Eˣ}

omit [TopologicalSpace E] [IsValuativeTopology E] in
variable (E) in
/-- There are elements `ϖ ≠ 0` of the maximal ideal of `𝒪[E]`, as they are needed in
`TauCeti.Cocharacter.tendsto_pow_conj_nhds_one`: a uniformizer is one. The unit `t` of `E` is the
element `ϖ`. -/
theorem exists_mem_maximalIdeal_coe_eq_unit :
    ∃ (ϖ : 𝒪[E]) (t : Eˣ), ϖ ∈ 𝓂[E] ∧ (ϖ : E) = t := by
  obtain ⟨ϖ, t, hϖ, ht⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[E] E
  exact ⟨ϖ, t, (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit,
    (Algebra.algebraMap_ofSubsemiring_apply _ ϖ).symm.trans ht⟩

/-- **Powers of `λ(ϖ)` contract `U(λ)(E)` to the identity**, for an element `ϖ ≠ 0` of the maximal
ideal of the valuation ring of a discretely valued field `E` and a cocharacter `λ` of an affine
group over a commutative ring `R` of which `E` is an algebra, for instance `R = E` or
`R = 𝒪[E]`. -/
theorem tendsto_pow_conj_nhds_one (hϖ : ϖ ∈ 𝓂[E]) (ht : (ϖ : E) = t)
    {n : WithConv (H →ₐ[R] E)} (hn : n ∈ unipotent E l) :
    Tendsto (fun k : ℕ ↦ pointsHom E l t ^ k * n * (pointsHom E l t ^ k)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ ((t ^ k : Eˣ) : E)) atTop (𝓝 0) := by
    refine (hasBasis_nhds_zero_maximalIdeal_pow E).tendsto_right_iff.mpr fun m _ ↦ ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    exact ⟨ϖ ^ k, Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ k), by simp [ht]⟩
  simpa only [map_pow] using tendsto_pointsHom_conj_nhds_one h hn

/-- **Powers of `λ(ϖ)⁻¹` contract `U(-λ)(E)` to the identity**, for an element `ϖ ≠ 0` of the
maximal ideal. -/
theorem tendsto_inv_pow_conj_nhds_one (hϖ : ϖ ∈ 𝓂[E]) (ht : (ϖ : E) = t)
    {n : WithConv (H →ₐ[R] E)} (hn : n ∈ unipotent E l.oppositeCocharacter) :
    Tendsto (fun k : ℕ ↦ (pointsHom E l t ^ k)⁻¹ * n * pointsHom E l t ^ k) atTop (𝓝 1) := by
  simpa only [pointsHom_oppositeCocharacter, map_inv, inv_pow, inv_inv] using
    tendsto_pow_conj_nhds_one hϖ ht hn

end TauCeti.Cocharacter
