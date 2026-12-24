/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Completions of linearly topologized modules

A topological module is linearly topologized if its open submodules form a basis of neighbourhoods
of zero (Mathlib's `IsLinearTopology`). This property passes from a dense submodule to the whole
module, hence to completions. A complete linearly topologized module is moreover the inverse limit
of its discrete quotients; this file proves the existence part, in the following form. Let `G` be a
complete additive group with surjections `g i : G → Q i` whose kernels form a basis of
neighbourhoods of zero. Then every family `y i ∈ Q i` compatible along the inclusions between these
kernels is the family of images of an element of `G`.

## Main results

* `Submodule.range_sup_eq_top_of_denseRange`: the range of a linear map with dense range and an
  open submodule span the target.
* `IsDenseInducing.exists_isOpen_comap_eq`: for an inducing linear map with dense range, every open
  submodule of the source is the preimage of an open submodule of the target.
* `IsLinearTopology.of_isDenseInducing`: a topological module with a dense linearly topologized
  submodule is linearly topologized.
* `UniformSpace.Completion.instIsLinearTopology`: the completion of a linearly topologized module
  is linearly topologized.
* `AddMonoidHom.exists_forall_eq_of_hasBasis_ker`: in a complete group, compatible families in a
  cofinal system of discrete quotients are realized by an element.
-/

public section

open Filter Topology Uniformity UniformSpace

section Dense

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]

omit [TopologicalSpace M] in
/-- The range of a linear map with dense range and an open submodule span the target. -/
theorem Submodule.range_sup_eq_top_of_denseRange (f : M →ₗ[R] N) (hf : DenseRange f)
    {P : Submodule R N} (hP : IsOpen (P : Set N)) : LinearMap.range f ⊔ P = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_mem_open (hP.preimage (continuous_sub_left y))
    ⟨y, by simp⟩
  exact Submodule.mem_sup.2 ⟨f x, ⟨x, rfl⟩, y - f x, hx, by simp⟩

/-- If a linear map is inducing with dense range, then every open submodule of the source is the
preimage of an open submodule of the target, namely of the closure of its image. -/
theorem IsDenseInducing.exists_isOpen_comap_eq [ContinuousConstSMul R N]
    {f : M →ₗ[R] N} (hf : IsDenseInducing f) {U : Submodule R M} (hU : IsOpen (U : Set M)) :
    ∃ P : Submodule R N, IsOpen (P : Set N) ∧ P.comap f = U := by
  refine ⟨(U.map f).topologicalClosure, ?_, SetLike.coe_injective ?_⟩
  · refine (U.map f).topologicalClosure.toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    simpa using hf.closure_image_mem_nhds (hU.mem_nhds U.zero_mem)
  · have := hf.toIsInducing.isTopologicalAddGroup f
    have hc : IsClosed (U : Set M) := U.toAddSubgroup.isClosed_of_isOpen hU
    simpa [hc.closure_eq] using (hf.toIsInducing.closure_eq_preimage_closure_image U).symm

/-- A topological module is linearly topologized if it contains a linearly topologized module as a
dense subspace: the closures of the open submodules of the latter are neighbourhoods of zero. -/
theorem IsLinearTopology.of_isDenseInducing [ContinuousConstSMul R N] [IsLinearTopology R M]
    (f : M →ₗ[R] N) (hf : IsDenseInducing f) : IsLinearTopology R N := by
  refine isLinearTopology_iff_hasBasis_submodule.2 ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨P, hP, hPS⟩ ↦
    mem_of_superset hP hPS⟩⟩
  obtain ⟨C, ⟨hC, hCc⟩, hCS⟩ := (closed_nhds_basis (0 : N)).mem_iff.1 hS
  obtain ⟨P, hP, hPC⟩ := (IsLinearTopology.hasBasis_submodule R (M := M)).mem_iff.1
    (hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hC))
  refine ⟨(P.map f).topologicalClosure, ?_, (closure_minimal ?_ hCc).trans hCS⟩
  · simpa [Submodule.topologicalClosure_coe] using hf.closure_image_mem_nhds hP
  · simpa using hPC

end Dense

section Completion

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [UniformSpace M]
  [IsUniformAddGroup M]

/-- The completion of a linearly topologized module is linearly topologized. -/
instance UniformSpace.Completion.instIsLinearTopology [UniformContinuousConstSMul R M]
    [IsLinearTopology R M] : IsLinearTopology R (Completion M) :=
  .of_isDenseInducing (Completion.toComplL (S := R) (α := M)).toLinearMap
    Completion.isDenseInducing_coe

variable {ι G : Type*} {Q : ι → Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
  [CompleteSpace G] [∀ i, AddCommGroup (Q i)]

/-- **A complete group is the limit of its discrete quotients.** Let `g i : G → Q i` be surjections
from a complete group whose kernels form a basis of neighbourhoods of zero. A family `y i ∈ Q i`
that is compatible, in the sense that `g i x = y i` implies `g j x = y j` whenever
`ker (g i) ≤ ker (g j)`, comes from an element of `G`. This element is unique when `G` is
Hausdorff. -/
theorem AddMonoidHom.exists_forall_eq_of_hasBasis_ker (g : ∀ i, G →+ Q i)
    (hg : ∀ i, Function.Surjective (g i))
    (hb : (𝓝 (0 : G)).HasBasis (fun _ ↦ True) fun i ↦ ((g i).ker : Set G)) (y : ∀ i, Q i)
    (hy : ∀ i j, (g i).ker ≤ (g j).ker → ∀ x, g i x = y i → g j x = y j) :
    ∃ x, ∀ i, g i x = y i := by
  have hker (i j) (hij : (g i).ker ≤ (g j).ker) : g i ⁻¹' {y i} ⊆ g j ⁻¹' {y j} := hy i j hij
  have hd : Directed (· ≥ ·) fun i ↦ g i ⁻¹' {y i} := fun i j ↦ by
    obtain ⟨k, -, hk⟩ := hb.mem_iff.1
      (inter_mem (hb.mem_of_mem (i := i) trivial) (hb.mem_of_mem (i := j) trivial))
    exact ⟨k, hker k i fun x hx ↦ (hk hx).1, hker k j fun x hx ↦ (hk hx).2⟩
  have : Nonempty ι := hb.nonempty
  have hF : (⨅ i, 𝓟 (g i ⁻¹' {y i})).HasBasis (fun _ ↦ True) fun i ↦ g i ⁻¹' {y i} :=
    hasBasis_iInf_principal hd
  have hne : (⨅ i, 𝓟 (g i ⁻¹' {y i})).NeBot := hF.neBot_iff.2 fun {i} _ ↦ hg i (y i)
  have hc : Cauchy (⨅ i, 𝓟 (g i ⁻¹' {y i})) := by
    refine ⟨hne, ?_⟩
    rw [uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap, hb.tendsto_right_iff]
    intro i _
    filter_upwards [prod_mem_prod (hF.mem_of_mem (i := i) trivial) (hF.mem_of_mem (i := i) trivial)]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp_all [AddMonoidHom.mem_ker]
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  refine ⟨x, fun i ↦ ?_⟩
  have hx' : {z | g i z = g i x} ∈ 𝓝 x := by
    rw [← map_add_left_nhds_zero x]
    exact mem_map.2 (mem_of_superset (hb.mem_of_mem (i := i) trivial) fun z hz ↦ by simpa using hz)
  obtain ⟨z, hz, hz'⟩ := hne.nonempty_of_mem (inter_mem (hx hx') (hF.mem_of_mem (i := i) trivial))
  exact hz.symm.trans hz'

end Completion
