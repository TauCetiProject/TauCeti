/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Huber.BanachModule.CompletedTensor
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Topology.Maps.Strict.Module
import TauCeti.Analysis.Normed.Module.Bases.ModelSpace
import TauCeti.Analysis.Normed.Operator.RingOpNorm.OpenMapping
import TauCeti.RingTheory.Huber.BanachModule.BaseChange
import TauCeti.RingTheory.Huber.BanachModule.ProductNorm
import TauCeti.RingTheory.Huber.BanachModule.ZeroAtInfty
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Completed tensor products over a nonarchimedean field: kernels and strictness

Let `K` be a complete nontrivially normed field and let `V`, `W`, `X` be ultrametric Banach spaces
over `K`. For a continuous linear map `f : V → W`, this file proves that `- ⊗̂_K X`

* preserves closed embeddings (`isClosedEmbedding_map_id`);
* preserves surjections (`map_id_surjective`);
* preserves kernels: `ker f ⊗̂ X → V ⊗̂ X` is injective with range `ker (f ⊗̂ X)`
  (`injective_kerMap_of_field`, `ker_map_of_field`), without a strictness hypothesis on `f`;
* preserves strictness (`isStrictMap_map_of_field`).

## Proof outline

Almost norm-preserving extensions of linear maps to finitely many further vectors bound the
product seminorm of `V ⊗ X` by the one of `W ⊗ X` when `V` is closed in `W`. This gives the closed
embeddings. Hence each element of `V ⊗̂ X` comes from `V ⊗̂ X₀` for a closed subspace `X₀` of `X` of
countable type (`exists_isClosedEmbedding_mem_range_map_id`). Such an `X₀` is isomorphic to a space
`C₀(S, K)`, and `V ⊗̂ C₀(S, K)` is `C₀(S, V)`, where `f` acts coordinatewise. So kernels and
preimages are computed coordinate by coordinate.

For spaces `V` of countable type and strict exact sequences, see also
`TauCeti.strictExact_completedTensor_of_countableType`, which uses a splitting.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, Astérisque 371 (2015),
  §2.2, Lemma 2.2.9.
-/

public section

open Filter Set Submodule Topology TensorProduct
open scoped ZeroAtInfty NNReal

namespace TauCeti.Huber.BanachModule.CompletedTensor

variable {K V W X : Type*} [NontriviallyNormedField K] [CompleteSpace K]

/-- The maps `f ⊗̂ id` and `id ⊗̂ j` commute. -/
private theorem map_id_map_comm {K V W X Y : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [AddCommGroup Y] [Module K Y] [TopologicalSpace Y]
    (f : V →L[K] W) (j : Y →L[K] X) (y : CompletedTensor K V Y) :
    map f (.id K X) (map (.id K V) j y) = map (.id K W) j (map f (.id K Y) y) := by
  simp only [← ContinuousLinearMap.comp_apply, ← map_comp, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

section ClosedEmbedding

variable [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W] [IsUltrametricDist W]
  [SeminormedAddCommGroup X] [NormedSpace K X]

/-- A closed embedding `i : V → W` has continuous linear retractions on `V + G`, for all
finite-dimensional `G`, with a common bound. -/
private theorem exists_retraction_norm_le {i : V →L[K] W} (hi : IsClosedEmbedding i) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : Submodule K W, FiniteDimensional K G →
      ∃ ψ : W →ₗ[K] V, ψ ∘ₗ (i : V →ₗ[K] W) = .id ∧ ∀ x ∈ G, ‖ψ x‖ ≤ C * ‖x‖ := by
  obtain ⟨c, hc⟩ := i.antilipschitz_of_isEmbedding hi.isEmbedding
  let e := LinearEquiv.ofInjective (i : V →ₗ[K] W) hi.injective
  let φ : LinearMap.range (i : V →ₗ[K] W) →L[K] V :=
    e.symm.toLinearMap.mkContinuous c fun y ↦ by
      obtain ⟨v, rfl⟩ := e.surjective y
      simpa [e] using ZeroHomClass.bound_of_antilipschitz i hc v
  have hD : IsClosed (LinearMap.range (i : V →ₗ[K] W) : Set W) := by
    rw [LinearMap.coe_range]
    exact hi.isClosed_range
  refine ⟨2 * ‖φ‖ + 1, by positivity, fun G _ ↦ ?_⟩
  obtain ⟨ψ, hψ, hb⟩ :=
    Submodule.exists_linearMap_comp_subtype_eq_norm_le _ G hD φ one_lt_two
  refine ⟨ψ, LinearMap.ext fun v ↦ ?_, fun x hx ↦ (hb x (mem_sup_right hx)).trans ?_⟩
  · calc ψ (i v) = φ (e v) := DFunLike.congr_fun hψ (e v)
      _ = v := by simp [φ]
  · gcongr
    linarith

/-- For a closed embedding `i : V → W`, the product seminorm on `V ⊗ X` is bounded by a multiple
of the product seminorm on `W ⊗ X`. -/
private theorem exists_productSeminorm_le_mul_tensorProduct_map {i : V →L[K] W}
    (hi : IsClosedEmbedding i) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : V ⊗[K] X, BanachModule.productSeminorm K V X u ≤
      C * BanachModule.productSeminorm K W X
        (TensorProduct.map (i : V →ₗ[K] W) (.id : X →ₗ[K] X) u) := by
  obtain ⟨C, hC, hψ⟩ := exists_retraction_norm_le hi
  refine ⟨C, hC, fun u ↦ ?_⟩
  by_contra! h
  obtain ⟨n, w, x, hu, hlt⟩ := productSeminorm_lt_iff.1 ((lt_div_iff₀' hC).2 h)
  obtain ⟨ψ, hψi, hb⟩ := hψ (span K (range w)) (.span_of_finite K (finite_range w))
  have hu' : ∑ j, ψ (w j) ⊗ₜ[K] x j = u := by
    have := congrArg (TensorProduct.map ψ (.id : X →ₗ[K] X)) hu
    rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp, hψi, LinearMap.id_comp,
      TensorProduct.map_id, LinearMap.id_apply, map_sum] at this
  refine ((lt_div_iff₀' hC).1 hlt).not_ge ?_
  conv_lhs => rw [← hu']
  refine productSeminorm_sum_tmul_le_of_le _ _ _ (by positivity) fun j hj ↦ ?_
  calc ‖ψ (w j)‖ * ‖x j‖ ≤ C * ‖w j‖ * ‖x j‖ := by
        gcongr
        exact hb _ (subset_span (mem_range_self j))
    _ = C * (‖w j‖₊ * ‖x j‖₊ : ℝ≥0) := by simp [mul_assoc]
    _ ≤ _ := by
        gcongr
        exact Finset.le_sup (f := fun j ↦ ‖w j‖₊ * ‖x j‖₊) hj

/-- **Completed tensoring over a complete field preserves closed embeddings** of normed spaces
into ultrametric ones. -/
theorem isClosedEmbedding_map_id {i : V →L[K] W} (hi : IsClosedEmbedding i) :
    IsClosedEmbedding (map i (.id K X)) := by
  obtain ⟨C, hC, h⟩ := exists_productSeminorm_le_mul_tensorProduct_map (X := X) hi
  have hle (z : CompletedTensor K V X) :
      productSeminorm K V X z ≤ C * productSeminorm K W X (map i (.id K X) z) := by
    refine (denseRange_toCompletion K V X).induction_on z (isClosed_le ?_ ?_) fun u ↦ ?_
    · exact continuous_productSeminorm
    · exact continuous_const.mul
        (continuous_productSeminorm.comp (map i (.id K X)).continuous)
    · simpa using h u
  let := productNormedAddCommGroup K V X
  let := productNormedAddCommGroup K W X
  have hanti : AntilipschitzWith ⟨C, hC.le⟩ (map i (.id K X)) :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun z ↦ by
      rw [norm_productNormedAddCommGroup, norm_productNormedAddCommGroup]
      exact hle z
  exact hanti.isClosedEmbedding (map i (.id K X)).uniformContinuous

/-- Completed tensoring on the left preserves closed embeddings. -/
theorem isClosedEmbedding_id_map {i : V →L[K] W} (hi : IsClosedEmbedding i) :
    IsClosedEmbedding (map (.id K X) i) := by
  have h : ⇑(map (.id K X) i) = comm K W X ∘ map i (.id K X) ∘ comm K X V := by
    ext z
    simp [comm_map_apply]
  rw [h]
  exact (comm K W X).toHomeomorph.isClosedEmbedding.comp
    ((isClosedEmbedding_map_id hi).comp (comm K X V).toHomeomorph.isClosedEmbedding)

end ClosedEmbedding

section CountableType

variable [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] [CompleteSpace X]

/-- Countably many vectors of an ultrametric Banach space lie in a closed subspace that is
isomorphic to `C₀(S, K)` for a set `S` of natural numbers. -/
private theorem exists_isClosedEmbedding_forall_mem_range {s : Set X} (hs : s.Countable) :
    ∃ (S : Set ℕ) (j : C₀(S, K) →L[K] X),
      IsClosedEmbedding j ∧ s ⊆ LinearMap.range (j : C₀(S, K) →ₗ[K] X) := by
  obtain ⟨w, hw⟩ := (hs.insert 0).exists_eq_range (insert_nonempty 0 s)
  let Y := (span K (range w)).topologicalClosure
  have hY : IsClosed (Y : Set X) := isClosed_topologicalClosure _
  have hwY (n : ℕ) : w n ∈ Y := le_topologicalClosure _ (subset_span (mem_range_self n))
  have hv : Dense (span K (range fun n ↦ (⟨w n, hwY n⟩ : Y)) : Set Y) := by
    refine Subtype.dense_iff.2 fun x hx ↦ ?_
    have : ((↑) : Y → X) '' (span K (range fun n ↦ (⟨w n, hwY n⟩ : Y)) : Set Y) =
        span K (range w) := by
      rw [← Y.coe_subtype, ← map_coe, map_span, ← range_comp]
      rfl
    exact closure_mono this.ge hx
  have := hY.completeSpace_coe
  obtain ⟨S, e, he⟩ := exists_isTOrthogonalBasis_of_dense_span hv (t := 1 / 2) (by norm_num)
  obtain ⟨E⟩ := he.nonempty_equivZeroAtInfty (by norm_num)
  refine ⟨S, Y.subtypeL.comp (E.symm : C₀(S, K) →L[K] Y),
    hY.isClosedEmbedding_subtypeVal.comp E.symm.toHomeomorph.isClosedEmbedding, fun x hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ : x ∈ range w := hw ▸ mem_insert_of_mem 0 hx
  exact ⟨E ⟨w n, hwY n⟩, by simp⟩

variable [NormedAddCommGroup V] [NormedSpace K V]

/-- **Reduction to countable type.** Each element of `V ⊗̂_K X` comes from `V ⊗̂_K X₀` for a
closed subspace `X₀` of `X` that is isomorphic to `C₀(S, K)`, with `S` a set of natural numbers. -/
theorem exists_isClosedEmbedding_mem_range_map_id (z : CompletedTensor K V X) :
    ∃ (S : Set ℕ) (j : C₀(S, K) →L[K] X),
      IsClosedEmbedding j ∧ z ∈ range (map (.id K V) j) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → V ⊗[K] X,
      Tendsto (fun n ↦ toCompletion K V X (a n)) atTop (𝓝 z) := by
    let := productNormedAddCommGroup K V X
    obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_toCompletion K V X z)
    choose a ha using hb
    exact ⟨a, by simpa only [ha] using hlim⟩
  have hfin (n : ℕ) : ∃ s : Finset X, a n ∈ LinearMap.range ((span K (s : Set X)).subtype.lTensor V)
      := by
    obtain ⟨N, hN, h⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite {a n} (finite_singleton _)
    obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 hN
    exact ⟨s, h rfl⟩
  choose s hs using hfin
  obtain ⟨S, j, hj, hsj⟩ := exists_isClosedEmbedding_forall_mem_range (K := K)
    (countable_iUnion fun n ↦ (s n).countable_toSet)
  refine ⟨S, j, hj, (isClosedEmbedding_id_map hj).isClosed_range.mem_of_tendsto ha
    (.of_forall fun n ↦ ?_)⟩
  have hle : LinearMap.range ((span K (s n : Set X)).subtype.lTensor V) ≤
      LinearMap.range ((j : C₀(S, K) →ₗ[K] X).lTensor V) := by
    have h := span_le.2 ((subset_iUnion (fun n ↦ (s n : Set X)) n).trans hsj)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property
      (j : C₀(S, K) →ₗ[K] X).rangeRestrict (Submodule.inclusion h)
      (LinearMap.surjective_rangeRestrict _)
    have : (span K (s n : Set X)).subtype = (j : C₀(S, K) →ₗ[K] X) ∘ₗ g := by
      ext x
      exact (congrArg Subtype.val (DFunLike.congr_fun hg x)).symm
    rw [this, LinearMap.lTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨b, hb⟩ := hle (hs n)
  exact ⟨toCompletion K V _ b, by rw [map_toCompletion, ← hb]; rfl⟩

end CountableType

section Coordinates

variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace K W] [IsUltrametricDist W] [CompleteSpace W]
  {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

variable (K V S) in
/-- The coordinates `V ⊗̂_K C₀(S, K) ≃ C₀(S, V)`, with `v ⊗ x ↦ (x i • v)_i`. -/
private noncomputable def coordEquiv : CompletedTensor K V C₀(S, K) ≃L[K] C₀(S, V) :=
  (comm K V C₀(S, K)).trans
    (zeroAtInftyEquiv S ⟨1, fun a v ↦ by simpa using norm_smul_le a v⟩)

omit [CompleteSpace K] in
/-- A map `g ⊗̂ C₀(S, K)` acts coordinatewise. -/
private theorem coordEquiv_map_apply (g : V →L[K] W) (y : CompletedTensor K V C₀(S, K)) (i : S) :
    coordEquiv K W S (map g (.id K _) y) i = g (coordEquiv K V S y i) := by
  have h : (ZeroAtInftyContinuousMap.evalCLM K i).comp
      ((coordEquiv K W S : CompletedTensor K W C₀(S, K) →L[K] _).comp (map g (.id K _))) =
      g.comp ((ZeroAtInftyContinuousMap.evalCLM K i).comp
        (coordEquiv K V S : CompletedTensor K V C₀(S, K) →L[K] _)) :=
    CompletedTensor.ext fun v x ↦ by simp [coordEquiv]
  simpa using DFunLike.congr_fun h y

omit [CompleteSpace K] in
/-- An element of `W ⊗̂ C₀(S, K)` is in the range of `g ⊗̂ C₀(S, K)` if its coordinates lift to a
null family in `V`. -/
private theorem mem_range_map_of_coordEquiv (g : V →L[K] W) (y : CompletedTensor K W C₀(S, K))
    (c : S → V) (hc : Tendsto c (cocompact S) (𝓝 0)) (h : ∀ i, g (c i) = coordEquiv K W S y i) :
    y ∈ range (map g (.id K C₀(S, K))) := by
  refine ⟨(coordEquiv K V S).symm ⟨⟨c, continuous_of_discreteTopology⟩, hc⟩,
    (coordEquiv K W S).injective ?_⟩
  ext i
  rw [coordEquiv_map_apply, ContinuousLinearEquiv.apply_symm_apply, ← h]
  rfl

end Coordinates

section Exact

variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace K W] [IsUltrametricDist W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] [CompleteSpace X]

omit [CompleteSpace W] in
/-- **Completed tensoring over a complete nonarchimedean field preserves kernels**
(Kedlaya–Liu, Lemma 2.2.9(b)): the kernel of `f ⊗̂ X` is the image of `ker f ⊗̂ X`. The map `f` need
not be strict. -/
theorem ker_map_of_field (f : V →L[K] W) :
    (map f (.id K X)).ker = (map f.ker.subtypeL (.id K X)).range := by
  have := f.isClosed_ker.completeSpace_coe
  apply le_antisymm
  · intro z hz
    obtain ⟨S, j, hj, y, rfl⟩ := exists_isClosedEmbedding_mem_range_map_id z
    have hy : map f (.id K _) y = 0 := by
      apply (isClosedEmbedding_id_map (X := W) hj).injective
      rw [← map_id_map_comm, map_zero]
      exact hz
    have hc (i : S) : coordEquiv K V S y i ∈ f.ker := by
      have h := coordEquiv_map_apply (W := UniformSpace.Completion W)
        (UniformSpace.Completion.toComplL.comp f) y i
      rw [← ContinuousLinearMap.id_comp (.id K C₀(S, K)), map_comp, ContinuousLinearMap.comp_apply,
        hy, map_zero, map_zero] at h
      exact UniformSpace.Completion.coe_injective W (by simpa using h.symm)
    obtain ⟨y', rfl⟩ := mem_range_map_of_coordEquiv f.ker.subtypeL y (fun i ↦ ⟨_, hc i⟩)
      (tendsto_subtype_rng.2 (coordEquiv K V S y).zero_at_infty') fun _ ↦ rfl
    exact ⟨map (.id K _) j y', map_id_map_comm _ _ _⟩
  · rintro _ ⟨z, rfl⟩
    have h : (map f (.id K X)).comp (map f.ker.subtypeL (.id K X)) = 0 :=
      CompletedTensor.ext fun v x ↦ by simp
    exact DFunLike.congr_fun h z

omit [CompleteSpace V] [IsUltrametricDist W] [CompleteSpace W] [IsUltrametricDist X]
  [CompleteSpace X] in
/-- The natural map `ker f ⊗̂ X → V ⊗̂ X` is injective (Kedlaya–Liu, Lemma 2.2.9(b)). It is a closed
embedding by `isClosedEmbedding_map_id`. -/
theorem injective_kerMap_of_field (f : V →L[K] W) :
    Function.Injective (map f.ker.subtypeL (.id K X)) :=
  (isClosedEmbedding_map_id f.isClosed_ker.isClosedEmbedding_subtypeVal).injective

/-- Completed tensoring over a complete nonarchimedean field preserves surjections of ultrametric
Banach spaces. -/
theorem map_id_surjective {q : V →L[K] W} (hq : Function.Surjective q) :
    Function.Surjective (map q (.id K X)) := by
  intro z
  obtain ⟨S, j, -, y, rfl⟩ := exists_isClosedEmbedding_mem_range_map_id z
  obtain ⟨C, -, hC⟩ := q.exists_preimage_norm_le_of_isTate hq
  choose c hqc hc using fun i ↦ hC (coordEquiv K W S y i)
  have hlim : Tendsto c (cocompact S) (𝓝 0) := by
    refine squeeze_zero_norm hc ?_
    simpa using (coordEquiv K W S y).zero_at_infty'.norm.const_mul C
  obtain ⟨y', rfl⟩ := mem_range_map_of_coordEquiv q y c hlim hqc
  exact ⟨map (.id K V) j y', map_id_map_comm _ _ _⟩

omit [CompleteSpace W] in
/-- **Completed tensoring over a complete nonarchimedean field preserves strict maps**
(Kedlaya–Liu, Lemma 2.2.9). -/
theorem isStrictMap_map_of_field {f : V →L[K] W} (hf : IsStrictMap f) :
    IsStrictMap (map f (.id K X)) := by
  let e := ContinuousLinearEquiv.quotKerEquivRange (fₗ := (f : V →ₗ[K] W)) hf
  have hR : CompleteSpace f.range :=
    (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance
  have hcl : IsClosed (f.range : Set W) := (completeSpace_coe_iff_isComplete.1 hR).isClosed
  have hcomp : map f (.id K X) =
      (map f.range.subtypeL (.id K X)).comp (map f.rangeRestrict (.id K X)) := by
    rw [← map_comp, ContinuousLinearMap.id_comp]
    rfl
  have hrange : IsClosed (range (map f (.id K X))) := by
    rw [hcomp, ContinuousLinearMap.coe_comp,
      (map_id_surjective f.surjective_rangeRestrict).range_comp]
    exact (isClosedEmbedding_map_id hcl.isClosedEmbedding_subtypeVal).isClosed_range
  let := productNormedAddCommGroup K V X
  let := productNormedAddCommGroup K W X
  have := isBoundedSMul_productNormedAddCommGroup (A := K) (V := V) (W := X)
  have := isBoundedSMul_productNormedAddCommGroup (A := K) (V := W) (W := X)
  exact (map f (.id K X)).isStrictMap_of_isClosed_range_of_isTate hrange

end Exact

end TauCeti.Huber.BanachModule.CompletedTensor
