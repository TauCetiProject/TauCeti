/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Adelic
public import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Factorization
import TauCeti.RepresentationTheory.Continuous.Unitary.VonNeumann

/-!
# The archimedean and finite components of an irreducible unitary representation

Let `G` be a real Lie group and `Gf` a locally profinite group, for instance the archimedean points
and the finite-adelic points of a reductive group. An irreducible unitary representation `π` of
`G × Gf` on which the adelic test functions `C_c^∞(G) ⊗ C_c^∞(Gf)` act by compact operators is an
external tensor product `π_∞ ⊠̂ π_f` of irreducible unitary representations of `G` and of `Gf`. The
compactness hypothesis holds for example for the constituents of `L²(Γ \ (G × Gf))` if `Γ` is a
discrete cocompact subgroup. It is not assumed that `π` is admissible.

## Main results

In the namespace `ContRepresentation.IsTopologicallyIrreducible`:

* `exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_tmul`: the
  factorization from one pure tensor `a ⊗ f` acting by a nonzero compact operator.
* `exists_unitarilyEquivalent_externalTensorCompletion_of_forall_isCompactOperator`: the
  factorization when all adelic test functions act by compact operators.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations, and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183.
* I. M. Gelfand, M. I. Graev, I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapter 3.
-/

public section

open MeasureTheory TauCeti
open scoped ContDiff Manifold TensorProduct

namespace ContRepresentation.IsTopologicallyIrreducible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Factorization from a pure tensor.** An irreducible unitary representation `π` of `G × Gf` for
which some pure tensor `a ⊗ f` acts by a nonzero compact operator is unitarily equivalent to an
external tensor product of irreducible unitary representations of `G` and `Gf`, realized on closed
subspaces of the space of `π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_tmul
    {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [MeasurableSpace Gf] [OpensMeasurableSpace Gf]
    [SecondCountableTopologyEither G Gf] {π : ContRepresentation ℂ (G × Gf) V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun p ↦ π p v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (m : Measure Gf) [IsFiniteMeasureOnCompacts m] [SFinite m]
    {a : LieTestFunction I G} {f : LocallyConstant.compactlySupported ℂ Gf ℂ}
    (hc : IsCompactOperator (adelicIntegratedOperator π hπ μ m (a ⊗ₜ[ℂ] f)))
    (h0 : adelicIntegratedOperator π hπ μ m (a ⊗ₜ[ℂ] f) ≠ 0) :
    ∃ (N : Subrepresentation (π.restrict (.inl G Gf)).toRepresentation)
      (M : Subrepresentation (π.restrict (.inr G Gf)).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (.inl G Gf)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (.inr G Gf)).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (.inl G Gf)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (.inr G Gf)).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent π := by
  rw [adelicIntegratedOperator_tmul, lieIntegratedOperator_eq_integratedOperatorCc,
    locallyConstantIntegratedOperator_eq_integratedOperatorCc] at hc h0
  refine hirr.exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_mul hu
    (integratedOperatorCc_mem_adjoin_range _ _ μ _) (fun g ↦ ?_) hc h0
  -- The operator of `f` lies in the von Neumann algebra of `Gf`, which commutes with `G`.
  refine (VonNeumannAlgebra.mem_commutant_iff.1
    ((hu.restrict (.inr G Gf)).mem_commutant_adjoin_range_iff.2 fun h ↦ ?_) _
    (integratedOperatorCc_mem_adjoin_range _ _ m _)).symm
  rw [restrict_apply, MonoidHom.inr_apply, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
    mul_one, one_mul, mul_one, one_mul]

/-- **Factorization into archimedean and finite components.** Let `G` be a finite-dimensional Lie
group and `Gf` a locally profinite group. An irreducible unitary representation `π` of `G × Gf` on
which every adelic test function acts by a compact operator is unitarily equivalent to an external
tensor product `π_∞ ⊠̂ π_f` of irreducible unitary representations of `G` and `Gf`, realized on
closed subspaces of the space of `π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_of_forall_isCompactOperator
    [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [NonarchimedeanGroup Gf]
    [WeaklyLocallyCompactSpace Gf] [MeasurableSpace Gf] [BorelSpace Gf]
    [SecondCountableTopologyEither G Gf] {π : ContRepresentation ℂ (G × Gf) V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun p ↦ π p v)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [SFinite μ]
    (m : Measure Gf) [m.IsHaarMeasure] [SFinite m]
    (hc : ∀ F : AdelicTestFunction I G Gf,
      IsCompactOperator (adelicIntegratedOperator π hπ μ m F)) :
    ∃ (N : Subrepresentation (π.restrict (.inl G Gf)).toRepresentation)
      (M : Subrepresentation (π.restrict (.inr G Gf)).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (.inl G Gf)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (.inr G Gf)).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (.inl G Gf)).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (.inr G Gf)).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent π := by
  obtain ⟨a, f, h0⟩ : ∃ (a : LieTestFunction I G) (f : LocallyConstant.compactlySupported ℂ Gf ℂ),
      adelicIntegratedOperator π hπ μ m (a ⊗ₜ[ℂ] f) ≠ 0 := by
    by_contra! h
    -- Otherwise every test function acts by zero, although the vectors `π(F) v` approximate `v`.
    have hzero : adelicIntegratedOperator (I := I) π hπ μ m = 0 := TensorProduct.ext' h
    have := hirr.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa [hzero] using
      mem_closure_range_adelicIntegratedOperator (I := I) μ π hπ m v)
  exact hirr.exists_unitarilyEquivalent_externalTensorCompletion_of_isCompactOperator_tmul hu hπ μ m
    (hc _) h0

end ContRepresentation.IsTopologicallyIrreducible
