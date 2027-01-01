/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.DiscreteDecomposition
import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Integrated
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Factorization of the constituents of `L²(H \ G, ω)` for a product group

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G` with `H \ G`
compact, let `ω` be a unitary character of `H`, and let `ρ` be a right invariant measure on `H \ G`,
finite on compact sets. Suppose that `G` is the product of two topological groups `G₁` and `G₂`. The
subgroup `H` need not be a product. Then every irreducible unitary representation of `G` that occurs
in `L²(H \ G, ω; ρ)`, which means that it has a nonzero bounded intertwining map to this space, is
an external tensor product of irreducible unitary representations of `G₁` and `G₂`, because
functions on `G` that are continuous of compact support act on it by compact operators.

For automorphic forms, `G` is the group of adelic points of a reductive group, `G₁` is the group of
adelic points with trivial component at a place, and `G₂` is the group of points over the completion
at this place.

## Main results

* `TauCeti.EquivariantL2.isCompactOperator_integratedOperatorCc_of_ne_zero`: the operators of
  functions that are continuous of compact support are compact.
* `TauCeti.EquivariantL2.exists_unitarilyEquivalent_externalTensorCompletion`: the factorization.
* `TauCeti.EquivariantL2.unitarilyEquivalent_of_ne_zero_restrict`: uniqueness of the component at a
  factor of `G`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations, and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183.
* I. M. Gelfand, M. I. Graev, I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapter 3.
-/

public section

open MeasureTheory Measure MulAction
open scoped CompactlySupported ContRepresentation

namespace TauCeti.EquivariantL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
  [IsClosed (H : Set G)] {ω : H →* unitary ℂ} {ρ : Measure (orbitRel.Quotient H G)}
  [IsFiniteMeasureOnCompacts ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
  [CompactSpace (orbitRel.Quotient H G)]

/-- If `H \ G` is compact, then functions that are continuous of compact support act by compact
operators on each irreducible unitary representation that occurs in `L²(H \ G, ω; ρ)`. -/
theorem isCompactOperator_integratedOperatorCc_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {T : π →ⁱL rightTranslation G ℂ ω ρ} (hT : T ≠ 0) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (φ : C_c(G, ℂ)) :
    IsCompactOperator (ContRepresentation.integratedOperatorCc π hπ μ φ) := by
  have hcont := continuous_rightTranslation_apply_of_isClosed (ω := ω) (ρ := ρ) (E := ℂ)
  let R := ContRepresentation.integratedOperatorCc (rightTranslation G ℂ ω ρ) hcont μ φ
  have hR : IsCompactOperator R := by
    rw [show ⇑R = _ from funext (ContRepresentation.integratedOperatorCc_apply _ hcont μ φ)]
    exact isCompactOperator_integral_smul_rightTranslation φ.continuous φ.hasCompactSupport
  -- `T` is bounded below and intertwines the two operators.
  obtain ⟨K, hK⟩ := hirr.exists_antilipschitzWith_of_ne_zero hu isUnitary_rightTranslation hT
  have hRT : IsCompactOperator (R ∘L T.toContinuousLinearMap) := hR.comp_clm _
  refine hRT.of_norm_le_mul_norm (C := K) fun v ↦ ?_
  rw [← T.comp_integratedOperatorCc μ hπ hcont φ]
  exact T.toContinuousLinearMap.bound_of_antilipschitz hK _

/-- **Factorization of the constituents of `L²(H \ G, ω; ρ)`.** Let `G` be the product of `G₁` and
`G₂`, by an isomorphism `e` of topological groups with restrictions `i` and `j` to the factors. If
`H \ G` is compact, then each irreducible unitary representation `π` of `G` that occurs in
`L²(H \ G, ω; ρ)` is unitarily equivalent to an external tensor product of irreducible unitary
representations of `G₁` and `G₂`, realized on closed subspaces of the space of `π`. By
`ContRepresentation.unitarilyEquivalent_externalTensorCompletion_iff` the two factors are unique up
to unitary equivalence. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    {T : π →ⁱL rightTranslation G ℂ ω ρ} (hT : T ≠ 0) {G₁ G₂ : Type*} [Group G₁]
    [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂] (e : G₁ × G₂ ≃ₜ* G) {i : G₁ →* G}
    {j : G₂ →* G} (hi : ∀ g, e (g, 1) = i g) (hj : ∀ h, e (1, h) = j h) :
    ∃ (N : Subrepresentation (π.restrict i).toRepresentation)
      (M : Subrepresentation (π.restrict j).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict i).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict j).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict i).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict j).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent
        (π.restrict (e : G₁ × G₂ →* G)) := by
  have hπ := hirr.continuous_apply_of_ne_zero hu isUnitary_rightTranslation
    continuous_rightTranslation_apply_of_isClosed hT
  exact hirr.exists_unitarilyEquivalent_externalTensorCompletion_restrict hu hπ haar
    (isCompactOperator_integratedOperatorCc_of_ne_zero hirr hu hπ hT haar) e hi hj

/-- **The component of a constituent of `L²(H \ G, ω; ρ)` at a factor of `G` is unique.** Let `G` be
the product of `G₁` and `G₂`, by an isomorphism `e` of topological groups with restriction `j` to
the second factor. If `H \ G` is compact and `π` is an irreducible unitary representation of `G`
that occurs in `L²(H \ G, ω; ρ)`, then any two irreducible unitary representations of `G₂` that
occur in the restriction of `π` are unitarily equivalent. -/
theorem unitarilyEquivalent_of_ne_zero_restrict {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    {T : π →ⁱL rightTranslation G ℂ ω ρ} (hT : T ≠ 0) {G₁ G₂ : Type*} [Group G₁]
    [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂] (e : G₁ × G₂ ≃ₜ* G) {j : G₂ →* G}
    (hj : ∀ h, e (1, h) = j h) {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {σ : ContRepresentation ℂ G₂ X} {τ : ContRepresentation ℂ G₂ Y}
    (hirrσ : σ.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hirrτ : τ.IsTopologicallyIrreducible) (hτ : τ.IsUnitary)
    {A : σ →ⁱL π.restrict j} (hA : A ≠ 0) {B : τ →ⁱL π.restrict j} (hB : B ≠ 0) :
    σ.UnitarilyEquivalent τ := by
  obtain ⟨N, M, hN, hM, -, hirrM, he⟩ := exists_unitarilyEquivalent_externalTensorCompletion hirr hu
    hT e (i := (e : G₁ × G₂ →* G).comp (.inl G₁ G₂)) (fun _ ↦ rfl) hj
  obtain rfl : (e : G₁ × G₂ →* G).comp (.inr G₁ G₂) = j := MonoidHom.ext hj
  have : CompleteSpace N.toSubmodule := hN.completeSpace_coe
  have : CompleteSpace M.toSubmodule := hM.completeSpace_coe
  have huM := (hu.restrict ((e : G₁ × G₂ →* G).comp (.inr G₁ G₂))).subrepresentation
    M.contRepresentation_apply_mem_toSubmodule
  -- Both representations occur in the restriction of the external tensor product.
  obtain ⟨E⟩ := (he.symm.restrict (.inr G₁ G₂)).nonempty_equiv
  exact (hirrσ.unitarilyEquivalent_of_externalTensorCompletion_inr hσ hirrM huM
    (T := E.toContIntertwiningMap.comp A) fun h ↦ hA <| DFunLike.ext _ _ fun x ↦
      E.injective ((DFunLike.congr_fun h x).trans (map_zero E).symm)).trans
    (hirrτ.unitarilyEquivalent_of_externalTensorCompletion_inr hτ hirrM huM
      (T := E.toContIntertwiningMap.comp B) fun h ↦ hB <| DFunLike.ext _ _ fun x ↦
        E.injective ((DFunLike.congr_fun h x).trans (map_zero E).symm)).symm

end TauCeti.EquivariantL2
