/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Factorization
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.Continuous.Unitary.VonNeumann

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

* `exists_unitarilyEquivalent_externalTensorCompletion_of_forall_integratedOperatorCc`: the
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

/-- **Irreducible unitary representations with compact integrated operators factor.** Let `π` be an
irreducible unitary strongly continuous representation of `G × H` such that the operators `π(f)` are
compact for all `f ∈ C_c(G × H)`. Then `π` is unitarily equivalent to the external tensor product of
an irreducible representation of `G` and one of `H`, realized on closed subspaces of the space of
`π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_of_forall_integratedOperatorCc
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
  let f : C_c(G × H, ℂ) := ⟨⟨fun p ↦ a p.1 * b p.2, by fun_prop⟩, by
    refine .intro' (a.hasCompactSupport.isCompact.prod b.hasCompactSupport.isCompact)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) fun p hp ↦ ?_
    by_contra h0
    exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul h0),
      subset_tsupport _ (right_ne_zero_of_mul h0)⟩⟩
  have hf := integratedOperatorCc_eq_comp_of_prod π hπ μ m (a := a) (b := b) (f := f) fun _ _ ↦ rfl
  rw [← ContinuousLinearMap.mul_def] at hf
  refine hirr.exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_mul hu
    (integratedOperatorCc_mem_adjoin_range _ hG μ a) (fun g ↦ ?_) (hf ▸ hc f)
    fun h ↦ ha (by simpa using DFunLike.congr_fun h v)
  refine (VonNeumannAlgebra.mem_commutant_iff.1
    ((hu.restrict (.inr G H)).mem_commutant_adjoin_range_iff.2 fun h ↦ ?_) _
    (integratedOperatorCc_mem_adjoin_range _ hH m b)).symm
  simp [restrict_apply, ← map_mul]

/-- If all the integrated operators of `π` for a Haar measure on `G` are compact, then so are those
of the representation of an isomorphic group. -/
private theorem isCompactOperator_integratedOperatorCc_restrict {G G' V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G'] [BorelSpace G']
    {π : ContRepresentation ℂ G V} (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G)
    [μ.IsHaarMeasure] (hc : ∀ f : C_c(G, ℂ), IsCompactOperator (integratedOperatorCc π hπ μ f))
    (ν : Measure G') [ν.IsHaarMeasure] (e : G' ≃ₜ* G) (f : C_c(G', ℂ)) :
    IsCompactOperator (integratedOperatorCc (π.restrict (e : G' →* G))
      (continuous_restrict_apply hπ e.continuous) ν f) := by
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
  let f' : C_c(G, ℂ) := ⟨⟨f ∘ e.symm, f.continuous.comp e.symm.continuous⟩,
    f.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph⟩
  rw [integratedOperatorCc_restrict π hπ (ν.map e) e.continuous ⟨e.continuous.measurable, rfl⟩
    (f := f') fun p ↦ by simp [f']]
  have hν : integratedOperatorCc π hπ (ν.map e) f' =
      haarScalarFactor (ν.map e) μ • integratedOperatorCc π hπ μ f' := by
    ext v
    rw [smul_apply, integratedOperatorCc_apply, integratedOperatorCc_apply,
      ← integral_smul_nnreal_measure]
    exact congrArg (fun m ↦ ∫ g, f' g • π g v ∂m) (isMulLeftInvariant_eq_smul (ν.map e) μ)
  rw [hν]
  exact IsCompactOperator.smul (hc f') _

/-- **Irreducible unitary representations factor along a product decomposition of the group.** Let
`π` be an irreducible unitary strongly continuous representation of `G` such that the operators
`π(f)` are compact for all `f ∈ C_c(G)`, and let `e : G₁ × G₂ ≃ₜ* G` be an isomorphism that
restricts to `i` on `G₁` and to `j` on `G₂`. Then `π` is, as a representation of `G₁ × G₂`,
unitarily equivalent to the external tensor product of an irreducible representation of `G₁`
occurring in `π ∘ i` and an irreducible representation of `G₂` occurring in `π ∘ j`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_restrict
    {G G₁ G₂ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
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
  have : T2Space (G₁ × G₂) := e.toHomeomorph.isEmbedding.t2Space
  have : SecondCountableTopology (G₁ × G₂) := e.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace (G₁ × G₂) := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : IsTopologicalGroup (G₁ × G₂) := e.toHomeomorph.isInducing.isTopologicalGroup e
  have h₁ : Topology.IsClosedEmbedding (MonoidHom.inl G₁ G₂) :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
      (.prodMk_left 1)
  have h₂ : Topology.IsClosedEmbedding (MonoidHom.inr G₁ G₂) :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
      (.prodMk_right 1)
  have : IsTopologicalGroup G₁ := h₁.isInducing.isTopologicalGroup _
  have : IsTopologicalGroup G₂ := h₂.isInducing.isTopologicalGroup _
  have : T2Space G₁ := h₁.isEmbedding.t2Space
  have : T2Space G₂ := h₂.isEmbedding.t2Space
  have : SecondCountableTopology G₁ := h₁.isInducing.secondCountableTopology
  have : SecondCountableTopology G₂ := h₂.isInducing.secondCountableTopology
  have : LocallyCompactSpace G₁ := h₁.locallyCompactSpace
  have : LocallyCompactSpace G₂ := h₂.locallyCompactSpace
  borelize G₁ G₂
  have hπe := continuous_restrict_apply (φ := (e : G₁ × G₂ →* G)) hπ e.continuous
  have hirr' : (π.restrict (e : G₁ × G₂ →* G)).IsTopologicallyIrreducible :=
    (π.isTopologicallyIrreducible_restrict_iff e.surjective).2 hirr
  exact hirr'.exists_unitarilyEquivalent_externalTensorCompletion_of_forall_integratedOperatorCc
    (hu.restrict _) hπe haar haar
    fun f ↦ isCompactOperator_integratedOperatorCc_restrict hπ μ hc _ e f

end ContRepresentation.IsTopologicallyIrreducible
