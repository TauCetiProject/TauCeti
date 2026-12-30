/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Hom.ContinuousEvalConst
public import Mathlib.Topology.Algebra.Monoid

/-!
# Pointwise convergence of star algebra homomorphisms

Open the scope `TauCeti.PointwiseTopology` to give `A →⋆ₙₐ[R] B` and `A →⋆ₐ[R] B` the topology
of pointwise convergence, following the convention for monoid homomorphisms in
`TauCeti.Topology.Algebra.PointwiseTopology.Basic`. For a normed target this is the point-norm
topology. It makes sense without a topology on the source.

For Hausdorff targets with continuous operations the homomorphism laws are closed conditions
in the function space. Among nonunital homomorphisms, preservation of the unit alone cuts
out the subspace of unital homomorphisms.
-/

public section

open Topology Filter

namespace TauCeti.PointwiseTopology

/-- The pointwise topology on possibly nonunital star algebra homomorphisms. -/
scoped instance nonUnitalStarAlgHomTopology {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [Star A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B] [Star B] [TopologicalSpace B] :
    TopologicalSpace (A →⋆ₙₐ[R] B) :=
  .induced DFunLike.coe Pi.topologicalSpace

/-- The pointwise topology on unital star algebra homomorphisms. -/
scoped instance starAlgHomTopology {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Star A] [Semiring B] [Algebra R B] [Star B]
    [TopologicalSpace B] : TopologicalSpace (A →⋆ₐ[R] B) :=
  .induced DFunLike.coe Pi.topologicalSpace

end TauCeti.PointwiseTopology

open scoped TauCeti.PointwiseTopology

namespace NonUnitalStarAlgHom

variable {R A B : Type*} [Monoid R]
  [NonUnitalNonAssocSemiring A] [DistribMulAction R A] [Star A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction R B] [Star B] [TopologicalSpace B]

/-- The pointwise topology is induced by the inclusion in the full function space. -/
theorem isEmbedding_coeFn : IsEmbedding (DFunLike.coe : (A →⋆ₙₐ[R] B) → A → B) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

instance : ContinuousEvalConst (A →⋆ₙₐ[R] B) A B :=
  ⟨fun a ↦ (continuous_apply a).comp isEmbedding_coeFn.continuous⟩

instance [T2Space B] : T2Space (A →⋆ₙₐ[R] B) :=
  isEmbedding_coeFn.t2Space

/-- Continuity of a family can be checked at each element of the source. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → A →⋆ₙₐ[R] B} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ f x a :=
  isEmbedding_coeFn.isInducing.continuous_iff.trans continuous_pi_iff

/-- Convergence of a family can be checked at each element of the source. -/
theorem tendsto_iff_forall_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → A →⋆ₙₐ[R] B} {φ : A →⋆ₙₐ[R] B} :
    Tendsto f l (𝓝 φ) ↔ ∀ a, Tendsto (fun i ↦ f i a) l (𝓝 (φ a)) :=
  isEmbedding_coeFn.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A pointwise limit of star algebra homomorphisms is a star algebra homomorphism. -/
theorem isClosedEmbedding_coeFn [T2Space B] [ContinuousAdd B] [ContinuousMul B]
    [ContinuousConstSMul R B] [ContinuousStar B] :
    IsClosedEmbedding (DFunLike.coe : (A →⋆ₙₐ[R] B) → A → B) := by
  refine ⟨isEmbedding_coeFn, isClosed_of_closure_subset fun f hf ↦ ?_⟩
  refine ⟨{ addMonoidHomOfMemClosureRangeCoe f hf, mulHomOfMemClosureRangeCoe f hf with
    map_smul' := (isClosed_setOfPred_map_smul A B (id : R → R)).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr map_smul) hf
    map_star' := fun a ↦ ?_ }, rfl⟩
  exact (isClosed_eq (continuous_apply (star a)) (continuous_apply a).star).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr fun φ ↦ map_star φ a) hf

end NonUnitalStarAlgHom

namespace StarAlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Star A]
  [Semiring B] [Algebra R B] [Star B] [TopologicalSpace B]

/-- The pointwise topology is induced by the inclusion in the full function space. -/
theorem isEmbedding_coeFn : IsEmbedding (DFunLike.coe : (A →⋆ₐ[R] B) → A → B) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

instance : ContinuousEvalConst (A →⋆ₐ[R] B) A B :=
  ⟨fun a ↦ (continuous_apply a).comp isEmbedding_coeFn.continuous⟩

instance [T2Space B] : T2Space (A →⋆ₐ[R] B) :=
  isEmbedding_coeFn.t2Space

/-- Continuity of a unital family can be checked at each element of the source. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → A →⋆ₐ[R] B} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ f x a :=
  isEmbedding_coeFn.isInducing.continuous_iff.trans continuous_pi_iff

/-- Convergence of a unital family can be checked at each element of the source. -/
theorem tendsto_iff_forall_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → A →⋆ₐ[R] B} {φ : A →⋆ₐ[R] B} :
    Tendsto f l (𝓝 φ) ↔ ∀ a, Tendsto (fun i ↦ f i a) l (𝓝 (φ a)) :=
  isEmbedding_coeFn.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Forgetting preservation of the unit is continuous. -/
@[fun_prop]
theorem continuous_toNonUnitalStarAlgHom :
    Continuous (toNonUnitalStarAlgHom : (A →⋆ₐ[R] B) → A →⋆ₙₐ[R] B) :=
  NonUnitalStarAlgHom.continuous_iff.mpr fun a ↦ by
    simp only [coe_toNonUnitalStarAlgHom]
    exact continuous_eval_const a

/-- Unital maps form a closed subspace of the possibly nonunital maps. -/
theorem isClosedEmbedding_toNonUnitalStarAlgHom [T1Space B] :
    IsClosedEmbedding (toNonUnitalStarAlgHom : (A →⋆ₐ[R] B) → A →⋆ₙₐ[R] B) := by
  refine ⟨.of_comp continuous_toNonUnitalStarAlgHom
    NonUnitalStarAlgHom.isEmbedding_coeFn.continuous ?_, ?_⟩
  · simpa only [Function.comp_def, coe_toNonUnitalStarAlgHom] using
      (isEmbedding_coeFn (R := R) (A := A) (B := B))
  · have hr : Set.range (toNonUnitalStarAlgHom : (A →⋆ₐ[R] B) → A →⋆ₙₐ[R] B) =
        {φ | φ 1 = 1} := by
      ext φ
      constructor
      · rintro ⟨ψ, rfl⟩
        simp
      · intro h
        simp only [Set.mem_ofPred_eq] at h
        refine ⟨{ φ with toFun := φ, map_one' := h, commutes' := fun r ↦ ?_ }, ?_⟩
        · simpa only [Algebra.smul_def, mul_one, h] using map_smul φ r (1 : A)
        · ext
          rfl
    rw [hr]
    exact isClosed_singleton.preimage (continuous_eval_const (1 : A))

/-- Unital star algebra homomorphisms form a closed subspace of the function space. -/
theorem isClosedEmbedding_coeFn [T2Space B] [ContinuousAdd B] [ContinuousMul B]
    [ContinuousStar B] :
    IsClosedEmbedding (DFunLike.coe : (A →⋆ₐ[R] B) → A → B) := by
  simpa only [Function.comp_def, coe_toNonUnitalStarAlgHom] using
    (NonUnitalStarAlgHom.isClosedEmbedding_coeFn.comp
      (isClosedEmbedding_toNonUnitalStarAlgHom (R := R) (A := A) (B := B)))

end StarAlgHom
