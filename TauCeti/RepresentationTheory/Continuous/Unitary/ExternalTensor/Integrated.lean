/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Factorization
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.VonNeumann
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Factoring representations with compact integrated operators

Let `π` be an irreducible unitary representation of a product `G × H` of locally compact groups. In
general `π` need not be an external tensor product of representations of `G` and of `H`. This file
shows that it is one if all operators `π(f) = ∫ f(g, h) π(g, h)` for `f ∈ C_c(G × H)` are compact:
for a suitable product `f = a ⊗ b` the operator `π(f) = π|_G(a) π|_H(b)` is compact and nonzero, and
the criterion of `TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Factorization`
applies to it.

## Main results

In the namespace `ContRepresentation.IsTopologicallyIrreducible`:

* `exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_comp`: the
  factorization from one compact and nonzero operator `π|_G(a) π|_H(b)`.
* `exists_unitarilyEquivalent_externalTensorCompletion_of_forall_isCompactOperator_prod`: the
  factorization for a product `G × H`.
* `exists_unitarilyEquivalent_externalTensorCompletion_restrict`: the factorization for a group `G`
  with an isomorphism `G₁ × G₂ ≃ₜ* G`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016, §7.3.
* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, 179–183.
-/

public section

open MeasureTheory Measure
open scoped CompactlySupported

namespace ContRepresentation.IsTopologicallyIrreducible

/-- **Factorization from one product of integrated operators.** Let `π` be an irreducible unitary
strongly continuous representation of `G × H`. If for some `a ∈ C_c(G)` and `b ∈ C_c(H)` the
operator `π|_G(a) π|_H(b)` is compact and not zero, then `π` is unitarily equivalent to the external
tensor product of an irreducible representation of `G` and one of `H`, realized on closed subspaces
of the space of `π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_comp
    {G H V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {π : ContRepresentation ℂ (G × H) V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hG : ∀ v, Continuous fun g ↦ π.restrict (.inl G H) g v)
    (hH : ∀ v, Continuous fun h ↦ π.restrict (.inr G H) h v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (m : Measure H) [IsFiniteMeasureOnCompacts m]
    {a : C_c(G, ℂ)} {b : C_c(H, ℂ)}
    (hc : IsCompactOperator (integratedOperatorCc (π.restrict (.inl G H)) hG μ a ∘L
      integratedOperatorCc (π.restrict (.inr G H)) hH m b))
    (h0 : integratedOperatorCc (π.restrict (.inl G H)) hG μ a ∘L
      integratedOperatorCc (π.restrict (.inr G H)) hH m b ≠ 0) :
    ∃ (N : Subrepresentation (π.restrict (.inl G H)).toRepresentation)
      (M : Subrepresentation (π.restrict (.inr G H)).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (.inl G H)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (.inr G H)).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (.inl G H)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (.inr G H)).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent π := by
  rw [← ContinuousLinearMap.mul_def] at hc h0
  refine hirr.exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_mul hu
    (integratedOperatorCc_mem_adjoin_range _ hG μ a) (fun g ↦ ?_) hc h0
  -- The operator of `b` lies in the von Neumann algebra of `H`, which commutes with `G`.
  refine (VonNeumannAlgebra.mem_commutant_iff.1
    ((hu.restrict (.inr G H)).mem_commutant_adjoin_range_iff.2 fun h ↦ ?_) _
    (integratedOperatorCc_mem_adjoin_range _ hH m b)).symm
  simp [restrict_apply, ← map_mul]

/-- **Irreducible unitary representations with compact integrated operators factor.** Let `π` be an
irreducible unitary strongly continuous representation of `G × H` such that the operators `π(f)` are
compact for all `f ∈ C_c(G × H)`. Then `π` is unitarily equivalent to the external tensor product of
an irreducible representation of `G` and one of `H`, realized on closed subspaces of the space of
`π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_of_forall_isCompactOperator_prod
    {G H V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [RegularSpace G] [LocallyCompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    [Group H] [TopologicalSpace H] [RegularSpace H] [LocallyCompactSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopologyEither G H]
    {π : ContRepresentation ℂ (G × H) V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun p ↦ π p v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [SFinite μ]
    (m : Measure H) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] [SFinite m]
    (hc : ∀ f : C_c(G × H, ℂ), IsCompactOperator (integratedOperatorCc π hπ (μ.prod m) f)) :
    ∃ (N : Subrepresentation (π.restrict (.inl G H)).toRepresentation)
      (M : Subrepresentation (π.restrict (.inr G H)).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (.inl G H)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (.inr G H)).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (.inl G H)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (.inr G H)).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent π := by
  have hG := continuous_restrict_apply (φ := .inl G H) hπ (.prodMk_left (1 : H))
  have hH := continuous_restrict_apply (φ := .inr G H) hπ (.prodMk_right (1 : G))
  have := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨b, hb⟩ := exists_integratedOperatorCc_apply_ne_zero (π.restrict (.inr G H)) hH m hv
  obtain ⟨a, ha⟩ := exists_integratedOperatorCc_apply_ne_zero (π.restrict (.inl G H)) hG μ hb
  let f : C_c(G × H, ℂ) := ⟨⟨fun p ↦ a p.1 * b p.2, by fun_prop⟩,
    TauCeti.hasCompactSupport_fst_mul_snd a.hasCompactSupport b.hasCompactSupport⟩
  have hf := integratedOperatorCc_eq_comp_of_prod π hπ μ m (a := a) (b := b) (f := f) fun _ _ ↦ rfl
  exact hirr.exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_comp hu hG hH
    μ m (hf ▸ hc f) fun h ↦ ha (by simpa using DFunLike.congr_fun h v)

/-- **Irreducible unitary representations factor along a product decomposition of the group.** Let
`π` be an irreducible unitary strongly continuous representation of `G` such that the operators
`π(f)` are compact for all `f ∈ C_c(G)`, and let `e : G₁ × G₂ ≃ₜ* G` be an isomorphism that
restricts to `i` on `G₁` and to `j` on `G₂`. Then `π` is, as a representation of `G₁ × G₂`,
unitarily equivalent to the external tensor product of an irreducible representation of `G₁`
occurring in `π ∘ i` and an irreducible representation of `G₂` occurring in `π ∘ j`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_restrict
    {G G₁ G₂ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    {π : ContRepresentation ℂ G V} (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G) [μ.IsHaarMeasure]
    (hc : ∀ f : C_c(G, ℂ), IsCompactOperator (integratedOperatorCc π hπ μ f))
    (e : G₁ × G₂ ≃ₜ* G) {i : G₁ →* G} {j : G₂ →* G} (hi : ∀ g, e (g, 1) = i g)
    (hj : ∀ h, e (1, h) = j h) :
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
  obtain rfl : (e : G₁ × G₂ →* G).comp (.inl G₁ G₂) = i := MonoidHom.ext hi
  obtain rfl : (e : G₁ × G₂ →* G).comp (.inr G₁ G₂) = j := MonoidHom.ext hj
  -- The factors inherit the topological properties of `G`.
  have : SecondCountableTopology (G₁ × G₂) := e.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace (G₁ × G₂) := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : IsTopologicalGroup (G₁ × G₂) := e.toHomeomorph.isInducing.isTopologicalGroup e
  have h₁ : Topology.IsInducing (MonoidHom.inl G₁ G₂) :=
    (isEmbedding_prodMkLeft (1 : G₂)).isInducing
  have h₂ : Topology.IsInducing (MonoidHom.inr G₁ G₂) :=
    (isEmbedding_prodMkRight (1 : G₁)).isInducing
  have : IsTopologicalGroup G₁ := h₁.isTopologicalGroup _
  have : IsTopologicalGroup G₂ := h₂.isTopologicalGroup _
  have : SecondCountableTopology G₁ := h₁.secondCountableTopology
  have : SecondCountableTopology G₂ := h₂.secondCountableTopology
  have : LocallyCompactSpace G₁ :=
    (isOpenQuotientMap_fst (X := G₁) (Y := G₂)).locallyCompactSpace
  have : LocallyCompactSpace G₂ :=
    (isOpenQuotientMap_snd (X := G₁) (Y := G₂)).locallyCompactSpace
  borelize G₁ G₂
  have hπe := continuous_restrict_apply (φ := (e : G₁ × G₂ →* G)) hπ e.continuous
  have hirr' : (π.restrict (e : G₁ × G₂ →* G)).IsTopologicallyIrreducible :=
    (π.isTopologicallyIrreducible_restrict_iff e.surjective).2 hirr
  exact hirr'.exists_unitarilyEquivalent_externalTensorCompletion_of_forall_isCompactOperator_prod
    (hu.restrict _) hπe haar haar
    fun f ↦ isCompactOperator_integratedOperatorCc_restrict π hπ μ hc _ e f

end ContRepresentation.IsTopologicallyIrreducible
