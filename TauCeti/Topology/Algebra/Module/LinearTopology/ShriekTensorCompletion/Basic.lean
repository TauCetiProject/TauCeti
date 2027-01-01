/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.Topology.Algebra.LinearMapCompletion
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Topology.Algebra.Module.LinearTopology.Completion
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The completed tensor product `V ⊗^! W` of linearly topologized modules

Let `V` and `W` be topological modules over a commutative ring `R`; no topology on `R` is involved.
The tensor product `V ⊗[R] W` carries the linear topology in which the kernels of the maps

`V ⊗ W → (V / U) ⊗ (W / T)`, for `U ⊆ V` and `T ⊆ W` open submodules,

form a basis of neighbourhoods of zero. This kernel is the submodule spanned by the pure tensors
`u ⊗ w` with `u ∈ U` and `v ⊗ t` with `t ∈ T`. The completed tensor product
`TauCeti.ShriekTensorCompletion R V W` is the completion of `V ⊗[R] W` for this topology. It is the
tensor product written `V ⊗^! W` (read "shriek") in the literature on Tate modules and on the
geometric Langlands correspondence, a notation used below in docstrings only. There it is defined as
the inverse limit of the discrete modules `(V / U) ⊗ (W / T)`. That description is
`TauCeti.ShriekTensorCompletion.limitEquiv` in the file `ShriekTensorCompletion.Limit`.

The same literature uses other completions of `V ⊗[R] W`, for finer topologies: one through which
all jointly continuous bilinear maps factor, and two that depend on the order of the factors. They
differ from `V ⊗^! W` in general and are not treated here. In this file and its companions "the
completed tensor product" always means `V ⊗^! W`.

**Universal property.** For a complete Hausdorff module `M`, continuous linear maps from the
completed tensor product to `M` are the same as bilinear maps `B : V × W → M` for which the linear
map `V ⊗[R] W → M` is continuous (`TauCeti.ShriekTensorCompletion.liftEquiv`). If `M` is linearly
topologized, this condition on `B` says that for every open submodule `P` of `M` there are open
submodules `U` and `T` with `B(U, W) ⊆ P` and `B(V, T) ⊆ P`
(`TauCeti.ShriekTensorCompletion.continuous_tensorProduct_iff`). If moreover `V` and `W` are
topological additive groups with their additive uniformities, it says that `B` is *uniformly*
continuous on `V × W`
(`TauCeti.ShriekTensorCompletion.uniformContinuous_iff_continuous_tensorLift`), which gives the
universal property for uniformly continuous bilinear maps
(`TauCeti.ShriekTensorCompletion.uniformLiftEquiv`). A jointly continuous bilinear map, such as the
multiplication of Laurent series, need not extend.

The topology on `V ⊗[R] W` and the structure deduced from it are instances scoped to the namespace
`TauCeti.ShriekTensorCompletion`, since other topologies on tensor products are in use. The
structure of a linearly topologized module on the completed tensor product is available without this
scope.

More generally, scalars which act on the first factor `V`, continuously and commuting with `R`, act
on `V ⊗[R] W` and on `V ⊗^! W`.

## Main definitions

* `TauCeti.ShriekTensorCompletion.instTopologicalSpace`: the topology on `V ⊗[R] W`.
* `TauCeti.ShriekTensorCompletion R V W`: the completed tensor product.
* `TauCeti.ShriekTensorCompletion.mk`: the bilinear map `(v, w) ↦ v ⊗ w` into the completed tensor
  product.
* `TauCeti.ShriekTensorCompletion.map`: the map induced by continuous linear maps of the factors,
  and `TauCeti.ShriekTensorCompletion.congr` its version for equivalences.
* `TauCeti.ShriekTensorCompletion.lift`, `TauCeti.ShriekTensorCompletion.liftEquiv`: the universal
  property, and `TauCeti.ShriekTensorCompletion.uniformLiftEquiv` its form for uniformly continuous
  bilinear maps.

## Main results

* `TauCeti.ShriekTensorCompletion.hasBasis_nhds_zero_tensorProduct`,
  `TauCeti.ShriekTensorCompletion.isOpen_tensorProduct_iff`,
  `TauCeti.ShriekTensorCompletion.continuous_tensorProduct_iff`: neighbourhoods of zero, open
  submodules and continuous linear maps for the topology of `V ⊗[R] W`.
* `TauCeti.ShriekTensorCompletion.uniformContinuous_iff_continuous_tensorLift`: the linear map
  defined by a bilinear map is continuous exactly when the bilinear map is uniformly continuous.
* `TauCeti.ShriekTensorCompletion.uniformContinuous_bilinear_iff`: uniform continuity of a bilinear
  map in terms of open submodules.
* `TauCeti.ShriekTensorCompletion.continuousLinearMap_ext`: a continuous linear map from the
  completed tensor product is determined by its values on pure tensors.
* `TauCeti.ShriekTensorCompletion.map_apply_smul_of_map_smul`: the induced maps are linear for
  compatible scalar actions on the first factors.

## References

* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §19.1.
-/

public section

open Filter Topology TensorProduct Uniformity UniformSpace

namespace TauCeti

namespace ShriekTensorCompletion

section Topology

variable {R V W V' W' M : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- The topology on `V ⊗[R] W` in which the kernels of the maps to `(V / U) ⊗ (W / T)`, for `U` and
`T` open submodules, form a basis of neighbourhoods of zero
(`TauCeti.ShriekTensorCompletion.hasBasis_nhds_zero_tensorProduct`): the coarsest topology for which
all these maps are continuous with discrete target. -/
scoped instance instTopologicalSpace : TopologicalSpace (V ⊗[R] W) :=
  ⨅ p : {p : Submodule R V × Submodule R W // IsOpen (p.1 : Set V) ∧ IsOpen (p.2 : Set W)},
    TopologicalSpace.induced (TensorProduct.map p.val.1.mkQ p.val.2.mkQ) ⊥

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (V ⊗[R] W) := by
  refine isTopologicalAddGroup_iInf fun p ↦ ?_
  let _ : TopologicalSpace ((V ⧸ p.val.1) ⊗[R] (W ⧸ p.val.2)) := ⊥
  have : DiscreteTopology ((V ⧸ p.val.1) ⊗[R] (W ⧸ p.val.2)) := ⟨rfl⟩
  exact isTopologicalAddGroup_induced (TensorProduct.map p.val.1.mkQ p.val.2.mkQ)

variable (R V W) in
/-- The kernels of the maps `V ⊗ W → (V / U) ⊗ (W / T)`, for `U` and `T` open submodules, form a
basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_tensorProduct : (𝓝 (0 : V ⊗[R] W)).HasBasis
    (fun p : Submodule R V × Submodule R W ↦ IsOpen (p.1 : Set V) ∧ IsOpen (p.2 : Set W))
    fun p ↦ (LinearMap.ker (TensorProduct.map p.1.mkQ p.2.mkQ) : Set (V ⊗[R] W)) := by
  let I := {p : Submodule R V × Submodule R W // IsOpen (p.1 : Set V) ∧ IsOpen (p.2 : Set W)}
  have h : 𝓝 (0 : V ⊗[R] W) = ⨅ p : I,
      𝓟 (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ) : Set (V ⊗[R] W)) := by
    rw [nhds_iInf]
    refine iInf_congr fun p ↦ ?_
    let _ : TopologicalSpace ((V ⧸ p.val.1) ⊗[R] (W ⧸ p.val.2)) := ⊥
    have : DiscreteTopology ((V ⧸ p.val.1) ⊗[R] (W ⧸ p.val.2)) := ⟨rfl⟩
    rw [nhds_induced, map_zero, nhds_discrete, ← principal_singleton, comap_principal]
    exact congr_arg 𝓟 (Set.ext fun z ↦ by simp)
  have : Nonempty I := ⟨⟨⊤, ⊤⟩, by simp, by simp⟩
  have hd : Directed (· ≥ ·) fun p : I ↦
      (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ) : Set (V ⊗[R] W)) := fun p q ↦
    ⟨⟨⟨p.val.1 ⊓ q.val.1, p.val.2 ⊓ q.val.2⟩, p.property.1.inter q.property.1,
      p.property.2.inter q.property.2⟩,
      TensorProduct.ker_map_mkQ_mono inf_le_left inf_le_left,
      TensorProduct.ker_map_mkQ_mono inf_le_right inf_le_right⟩
  rw [h]
  exact (hasBasis_iInf_principal hd).to_hasBasis (fun p _ ↦ ⟨p.val, p.property, subset_rfl⟩)
    fun p hp ↦ ⟨⟨p, hp⟩, trivial, subset_rfl⟩

scoped instance instIsLinearTopology : IsLinearTopology R (V ⊗[R] W) :=
  .mk_of_hasBasis R (hasBasis_nhds_zero_tensorProduct R V W)

scoped instance instContinuousConstSMul : ContinuousConstSMul R (V ⊗[R] W) :=
  IsLinearTopology.continuousConstSMul R _

/-- The kernel of `V ⊗ W → (V / U) ⊗ (W / T)` is open for open submodules `U` and `T`. -/
theorem isOpen_ker_tensorMap_mkQ {U : Submodule R V} {T : Submodule R W} (hU : IsOpen (U : Set V))
    (hT : IsOpen (T : Set W)) :
    IsOpen (LinearMap.ker (TensorProduct.map U.mkQ T.mkQ) : Set (V ⊗[R] W)) :=
  (LinearMap.ker _).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_tensorProduct R V W).mem_of_mem (i := (U, T)) ⟨hU, hT⟩)

/-- A submodule of `V ⊗[R] W` is open exactly when it contains `U ⊗ W` and `V ⊗ T` for some open
submodules `U` of `V` and `T` of `W`. -/
theorem isOpen_tensorProduct_iff {P : Submodule R (V ⊗[R] W)} : IsOpen (P : Set (V ⊗[R] W)) ↔
    ∃ (U : Submodule R V) (T : Submodule R W), IsOpen (U : Set V) ∧ IsOpen (T : Set W) ∧
      (∀ u ∈ U, ∀ w, u ⊗ₜ w ∈ P) ∧ ∀ v, ∀ t ∈ T, v ⊗ₜ t ∈ P := by
  simp_rw [← TensorProduct.ker_map_mkQ_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨U, T, hU, hT, h⟩ ↦ P.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset ((isOpen_ker_tensorMap_mkQ hU hT).mem_nhds (zero_mem _)) h)⟩
  obtain ⟨p, hp, h⟩ := (hasBasis_nhds_zero_tensorProduct R V W).mem_iff.1 (h.mem_nhds P.zero_mem)
  exact ⟨p.1, p.2, hp.1, hp.2, h⟩

/-- A linear map from `V ⊗[R] W` to a linearly topologized module is continuous exactly when, for
every open submodule `P` of the target, it maps `U ⊗ W` and `V ⊗ T` into `P` for some open
submodules `U` and `T`. -/
theorem continuous_tensorProduct_iff [ContinuousAdd M] [IsLinearTopology R M]
    {f : V ⊗[R] W →ₗ[R] M} : Continuous f ↔ ∀ P : Submodule R M, IsOpen (P : Set M) →
      ∃ (U : Submodule R V) (T : Submodule R W), IsOpen (U : Set V) ∧ IsOpen (T : Set W) ∧
        (∀ u ∈ U, ∀ w, f (u ⊗ₜ w) ∈ P) ∧ ∀ v, ∀ t ∈ T, f (v ⊗ₜ t) ∈ P := by
  refine ⟨fun hf P hP ↦ (isOpen_tensorProduct_iff (P := P.comap f)).1 (hP.preimage hf),
    fun h ↦ continuous_of_continuousAt_zero f ?_⟩
  rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff]
  exact fun P hP ↦ ((isOpen_tensorProduct_iff (P := P.comap f)).2 (h P hP)).mem_nhds
    (zero_mem (P.comap f))

/-- The tensor product of two continuous linear maps is continuous. -/
theorem continuous_tensorMap (f : V →L[R] V') (g : W →L[R] W') :
    Continuous (TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W')) := by
  refine continuous_tensorProduct_iff.2 fun P hP ↦ ?_
  obtain ⟨U, T, hU, hT, hUP, hTP⟩ := isOpen_tensorProduct_iff.1 hP
  exact ⟨U.comap (f : V →ₗ[R] V'), T.comap (g : W →ₗ[R] W'), hU.preimage f.continuous,
    hT.preimage g.continuous, fun u hu w ↦ by simpa using hUP _ hu (g w),
    fun v t ht ↦ by simpa using hTP (f v) _ ht⟩

/-- If the linear map `V ⊗[R] W → M` defined by a bilinear map `B` is continuous, then so is the one
defined by `(v, w) ↦ B (f v) (g w)`, for continuous linear maps `f` and `g`. -/
theorem continuous_tensorLift_compl₁₂ {B : V →ₗ[R] W →ₗ[R] M}
    (hB : Continuous (TensorProduct.lift B)) (f : V' →L[R] V) (g : W' →L[R] W) :
    Continuous (TensorProduct.lift (B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W))) := by
  simpa [LinearMap.compl₁₂, ← TensorProduct.lift_comp_map] using hB.comp (continuous_tensorMap f g)

/-- If the linear map `V ⊗[R] W → M` defined by a bilinear map `B` is continuous, then so is the one
defined by `(v, w) ↦ h (B v w)`, for a continuous linear map `h`. -/
theorem continuous_tensorLift_compr₂ {M' : Type*} [AddCommGroup M'] [Module R M']
    [TopologicalSpace M'] {B : V →ₗ[R] W →ₗ[R] M} (hB : Continuous (TensorProduct.lift B))
    (h : M →L[R] M') : Continuous (TensorProduct.lift (B.compr₂ (h : M →ₗ[R] M'))) := by
  simpa [TensorProduct.lift_compr₂] using h.continuous.comp hB

variable (R V W) in
/-- The symmetry of the algebraic tensor product is continuous. -/
theorem continuous_tensorComm : Continuous (TensorProduct.comm R V W) := by
  refine (continuous_tensorProduct_iff
    (f := (TensorProduct.comm R V W).toLinearMap)).2 fun P hP ↦ ?_
  obtain ⟨T, U, hT, hU, hTP, hUP⟩ := isOpen_tensorProduct_iff.1 hP
  exact ⟨U, T, hU, hT, fun u hu w ↦ by simpa using hUP w u hu,
    fun v t ht ↦ by simpa using hTP t ht v⟩

variable (V) in
/-- For fixed `w` the map `v ↦ v ⊗ w` is continuous. -/
theorem continuous_tmul_const [SeparatelyContinuousAdd V] (w : W) :
    Continuous fun v : V ↦ v ⊗ₜ[R] w := by
  refine continuous_iff_continuousAt.2 fun v ↦
    ((hasBasis_nhds_zero_tensorProduct R V W).nhds_of_zero _).tendsto_right_iff.2 fun p hp ↦ ?_
  filter_upwards [(hp.1.preimage (continuous_add_const (-v))).mem_nhds (by simp)] with v' hv'
  have h : v' - v ∈ p.1 := by simpa [sub_eq_add_neg] using hv'
  simp [← sub_tmul, (Submodule.Quotient.eq _).2 h]

variable (W) in
/-- For fixed `v` the map `w ↦ v ⊗ w` is continuous. -/
theorem continuous_const_tmul [SeparatelyContinuousAdd W] (v : V) :
    Continuous fun w : W ↦ v ⊗ₜ[R] w := by
  simpa [Function.comp_def] using
    (continuous_tensorComm R W V).comp (continuous_tmul_const (R := R) W v)

/-- If zero is an open point of `V` and of `W`, then `V ⊗[R] W` is discrete. -/
theorem discreteTopology_tensorProduct_of_isOpen_singleton_zero (hV : IsOpen ({0} : Set V))
    (hW : IsOpen ({0} : Set W)) : DiscreteTopology (V ⊗[R] W) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [← Submodule.bot_coe (R := R), isOpen_tensorProduct_iff]
  exact ⟨⊥, ⊥, by simpa using hV, by simpa using hW, by simp, by simp⟩

/-- The tensor product of two discrete modules is discrete. -/
scoped instance instDiscreteTopology [DiscreteTopology V] [DiscreteTopology W] :
    DiscreteTopology (V ⊗[R] W) :=
  discreteTopology_tensorProduct_of_isOpen_singleton_zero (isOpen_discrete _) (isOpen_discrete _)

/-- The additive uniformity of the topology. -/
scoped instance instUniformSpace : UniformSpace (V ⊗[R] W) :=
  IsTopologicalAddGroup.rightUniformSpace _

scoped instance instIsUniformAddGroup : IsUniformAddGroup (V ⊗[R] W) :=
  isUniformAddGroup_of_addCommGroup

scoped instance instUniformContinuousConstSMul : UniformContinuousConstSMul R (V ⊗[R] W) :=
  uniformContinuousConstSMul_of_continuousConstSMul R _

end Topology

section LeftScalars

variable {A R V W : Type*} [CommRing R] [Semiring A]
  [AddCommGroup V] [Module R V] [Module A V] [SMulCommClass R A V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

/-- If the elements of `A` act continuously on `V`, they act continuously on `V ⊗[R] W`. -/
scoped instance instContinuousConstSMulLeft [ContinuousConstSMul A V] :
    ContinuousConstSMul A (V ⊗[R] W) where
  continuous_const_smul a := by
    have := SMulCommClass.symm R A V
    have h := continuous_tensorMap (W := W) (W' := W)
      (⟨DistribSMul.toLinearMap R V a, continuous_const_smul a⟩ : V →L[R] V) (.id R W)
    exact h.congr (tensorProductMap_toLinearMap_eq_smul a)

/-- If the elements of `A` act continuously on `V`, they act uniformly continuously on
`V ⊗[R] W`. -/
scoped instance instUniformContinuousConstSMulLeft [ContinuousConstSMul A V] :
    UniformContinuousConstSMul A (V ⊗[R] W) :=
  uniformContinuousConstSMul_of_continuousConstSMul A _

/-- If the topology of `V` is linear over `A`, then so is the topology of `V ⊗[R] W`. -/
scoped instance instIsLinearTopologyLeft {A : Type*} [Ring A] [Module A V] [SMulCommClass R A V]
    [ContinuousAdd V] [IsLinearTopology A V] :
    IsLinearTopology A (V ⊗[R] W) := by
  have := SMulCommClass.symm R A V
  -- The open `R`-submodules of `V` which are stable under `A` are cofinal, and for these the
  -- submodules defining the topology of `V ⊗[R] W` are stable under `A`.
  refine .mk_of_hasBasis' A (S := Submodule A (V ⊗[R] W))
    (ι := {p : Submodule R V × Submodule R W //
      ∀ a : A, p.1 ≤ p.1.comap (DistribSMul.toLinearMap R V a)})
    (p := fun p ↦ IsOpen (p.val.1 : Set V) ∧ IsOpen (p.val.2 : Set W))
    (s := fun p ↦
      { toAddSubmonoid := (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ)).toAddSubmonoid
        smul_mem' := fun a z hz ↦ ?_ }) ?_ fun N a _ ↦ N.smul_mem a
  · have hU (v : V) (hv : v ∈ p.val.1) : a • v ∈ p.val.1 := by simpa using p.property a hv
    have h : LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ) ≤
        (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ)).comap
          (TensorProduct.map (DistribSMul.toLinearMap R V a) .id) :=
      TensorProduct.ker_map_mkQ_le_iff.2
        ⟨fun v hv w ↦ by simp [(Submodule.Quotient.mk_eq_zero _).2 (hU v hv)],
          fun v w hw ↦ by simp [(Submodule.Quotient.mk_eq_zero _).2 hw]⟩
    exact tensorProductMap_toLinearMap_eq_smul a z ▸ h hz
  · refine (hasBasis_nhds_zero_tensorProduct R V W).to_hasBasis (fun ⟨U, T⟩ ⟨hU, hT⟩ ↦ ?_)
      fun p hp ↦ ⟨p.val, hp, subset_rfl⟩
    obtain ⟨N, hN, hNU⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.1
      (hU.mem_nhds U.zero_mem)
    refine ⟨⟨(Submodule.span R N, T), fun a ↦ Submodule.span_le.2 fun n hn ↦
      Submodule.subset_span (N.smul_mem a hn)⟩, ⟨?_, hT⟩,
      TensorProduct.ker_map_mkQ_mono (Submodule.span_le.2 hNU) le_rfl⟩
    exact AddSubgroup.isOpen_mono (H₁ := N.toAddSubgroup)
      (H₂ := (Submodule.span R (N : Set V)).toAddSubgroup) Submodule.subset_span hN

end LeftScalars

section Uniform

variable {R V W M : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup W] [Module R W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup M] [Module R M] [UniformSpace M] [IsUniformAddGroup M]

variable (R V W) in
/-- The map `(v, w) ↦ v ⊗ w` is uniformly continuous. -/
theorem uniformContinuous_tmul : UniformContinuous fun p : V × W ↦ p.1 ⊗ₜ[R] p.2 := by
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero (V ⊗[R] W), tendsto_comap_iff,
    (hasBasis_nhds_zero_tensorProduct R V W).tendsto_right_iff]
  rintro ⟨U, T⟩ ⟨hU, hT⟩
  have hd : Tendsto (fun q : (V × W) × V × W ↦ q.2 - q.1) (𝓤 (V × W)) (𝓝 0) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact tendsto_comap
  filter_upwards [hd.eventually ((hU.prod hT).mem_nhds ⟨U.zero_mem, T.zero_mem⟩)]
  rintro ⟨⟨v, w⟩, v', w'⟩ ⟨hv, hw⟩
  have hv' : (Submodule.Quotient.mk v' : V ⧸ U) = Submodule.Quotient.mk v :=
    (Submodule.Quotient.eq U).2 hv
  have hw' : (Submodule.Quotient.mk w' : W ⧸ T) = Submodule.Quotient.mk w :=
    (Submodule.Quotient.eq T).2 hw
  simp [hv', hw']

omit [IsUniformAddGroup V] [IsUniformAddGroup W] in
/-- The linear map `V ⊗[R] W → M` defined by a uniformly continuous bilinear map to a linearly
topologized module is continuous. -/
theorem continuous_tensorLift [IsLinearTopology R M] {B : V →ₗ[R] W →ₗ[R] M}
    (hB : UniformContinuous fun p : V × W ↦ B p.1 p.2) : Continuous (TensorProduct.lift B) := by
  refine continuous_tensorProduct_iff.2 fun P hP ↦ ?_
  -- The submodules `{v | B(v, W) ⊆ P}` and `{w | B(V, w) ⊆ P}` are open.
  have hM : ∀ᶠ q : M × M in 𝓤 M, q.2 - q.1 ∈ P := by
    rw [uniformity_eq_comap_nhds_zero M]
    exact preimage_mem_comap (hP.mem_nhds P.zero_mem)
  have hq := hB.eventually hM
  rw [uniformity_prod_eq_prod, eventually_map] at hq
  obtain ⟨D, hD, E, hE, h⟩ := eventually_prod_iff.1 hq
  refine ⟨⨅ w, P.comap (B.flip w), ⨅ v, P.comap (B v), ?_, ?_, fun u hu w ↦ ?_, fun v t ht ↦ ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
    filter_upwards [mem_nhds_left v hD] with v' hv'
    simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Submodule.mem_comap,
      LinearMap.flip_apply] at hv ⊢
    exact fun w ↦ (P.sub_mem_iff_left (hv w)).1 (h hv' (refl_mem_uniformity hE : (w, w) ∈ _))
  · refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
    filter_upwards [mem_nhds_left w hE] with w' hw'
    simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Submodule.mem_comap] at hw ⊢
    exact fun v ↦ (P.sub_mem_iff_left (hw v)).1 (h (refl_mem_uniformity hD : (v, v) ∈ _) hw')
  · simpa using (Submodule.mem_iInf _).1 hu w
  · simpa using (Submodule.mem_iInf _).1 ht v

/-- A bilinear map `V × W → M` to a linearly topologized module is uniformly continuous exactly when
the linear map `V ⊗[R] W → M` it defines is continuous. -/
theorem uniformContinuous_iff_continuous_tensorLift [IsLinearTopology R M] {B : V →ₗ[R] W →ₗ[R] M} :
    UniformContinuous (fun p : V × W ↦ B p.1 p.2) ↔ Continuous (TensorProduct.lift B) :=
  ⟨continuous_tensorLift, fun h ↦ by
    simpa [Function.comp_def] using (uniformContinuous_addMonoidHom_of_continuous
      (f := (TensorProduct.lift B).toAddMonoidHom) h).comp (uniformContinuous_tmul R V W)⟩

/-- A bilinear map `B : V × W → M` to a linearly topologized module is uniformly continuous exactly
when for every open submodule `P` of `M` there are open submodules `U` of `V` and `T` of `W` with
`B(U, W) ⊆ P` and `B(V, T) ⊆ P`. -/
theorem uniformContinuous_bilinear_iff [IsLinearTopology R M] {B : V →ₗ[R] W →ₗ[R] M} :
    UniformContinuous (fun p : V × W ↦ B p.1 p.2) ↔ ∀ P : Submodule R M, IsOpen (P : Set M) →
      ∃ (U : Submodule R V) (T : Submodule R W), IsOpen (U : Set V) ∧ IsOpen (T : Set W) ∧
        (∀ u ∈ U, ∀ w, B u w ∈ P) ∧ ∀ v, ∀ t ∈ T, B v t ∈ P := by
  rw [uniformContinuous_iff_continuous_tensorLift, continuous_tensorProduct_iff]
  simp only [TensorProduct.lift.tmul]

end Uniform

end ShriekTensorCompletion

open scoped ShriekTensorCompletion in
/-- The completed tensor product `V ⊗^! W` of topological modules over a commutative ring: the
completion of `V ⊗[R] W` for the linear topology in which the kernels of the maps to
`(V / U) ⊗ (W / T)`, for `U` and `T` open submodules, form a basis of neighbourhoods of zero. It
depends only on the open submodules of the factors. -/
abbrev ShriekTensorCompletion (R V W : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] [TopologicalSpace V]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] : Type _ :=
  Completion (V ⊗[R] W)

namespace ShriekTensorCompletion

section Instances

/-! The completed tensor product is a complete Hausdorff linearly topologized module. The following
instances make this available without opening the scope in which `V ⊗[R] W` is topologized. The
uniform structure, the topology, completeness and separation need no instance here: Mathlib's
instances for `Completion` are found by unification, also outside the scope. -/

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

noncomputable instance instAddCommGroupShriekTensorCompletion :
    AddCommGroup (ShriekTensorCompletion R V W) :=
  inferInstance

noncomputable instance instModuleShriekTensorCompletion : Module R (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsUniformAddGroupShriekTensorCompletion :
    IsUniformAddGroup (ShriekTensorCompletion R V W) :=
  inferInstance

instance instUniformContinuousConstSMulShriekTensorCompletion :
    UniformContinuousConstSMul R (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsLinearTopologyShriekTensorCompletion :
    IsLinearTopology R (ShriekTensorCompletion R V W) :=
  inferInstance

/-! Scalars acting continuously on the first factor and commuting with `R` act on the completed
tensor product. -/

variable {A : Type*} [Semiring A] [Module A V] [SMulCommClass R A V]

noncomputable instance instModuleLeft [ContinuousConstSMul A V] :
    Module A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instUniformContinuousConstSMulLeftShriekTensorCompletion :
    UniformContinuousConstSMul A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsLinearTopologyLeftShriekTensorCompletion {A : Type*} [Ring A] [Module A V]
    [SMulCommClass R A V] [ContinuousConstSMul A V] [ContinuousAdd V] [IsLinearTopology A V] :
    IsLinearTopology A (ShriekTensorCompletion R V W) :=
  inferInstance

/-- The actions of `R` and of `A` on `V ⊗^! W` commute, so `A` acts on `R`-linear maps into
`V ⊗^! W`. -/
instance instSMulCommClassLeft [ContinuousConstSMul A V] :
    SMulCommClass R A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsScalarTowerLeft [SMul R A] [IsScalarTower R A V] [ContinuousConstSMul A V] :
    IsScalarTower R A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsScalarTowerLeftOfTower {B : Type*} [Semiring B] [Module B V] [SMulCommClass R B V]
    [SMul A B] [IsScalarTower A B V] [ContinuousConstSMul B V] :
    IsScalarTower A B (ShriekTensorCompletion R V W) :=
  have := IsScalarTower.continuousConstSMul A B V
  inferInstance

end Instances

section Functor

variable {R V W V' W' V'' W'' M : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
  [AddCommGroup V''] [Module R V''] [TopologicalSpace V'']
  [AddCommGroup W''] [Module R W''] [TopologicalSpace W'']

/-- A continuous linear map from the completed tensor product to a Hausdorff module is determined by
its values on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext [AddCommMonoid M] [Module R M] [TopologicalSpace M] [T2Space M]
    {f g : ShriekTensorCompletion R V W →L[R] M}
    (h : ∀ v w, f (v ⊗ₜ[R] w : V ⊗[R] W) = g (v ⊗ₜ[R] w : V ⊗[R] W)) : f = g := by
  refine ContinuousLinearMap.ext_completion fun z ↦ ?_
  induction z with
  | tmul v w => exact h v w
  | add a b ha hb => simp only [Completion.coe_add, map_add, ha, hb]

variable (R V W) in
/-- The universal bilinear map `(v, w) ↦ v ⊗ w` into the completed tensor product. -/
noncomputable def mk : V →ₗ[R] W →ₗ[R] ShriekTensorCompletion R V W :=
  (TensorProduct.mk R V W).compr₂ (Completion.toComplL (S := R)).toLinearMap

/-- The value of the universal bilinear map is the image of the pure tensor. -/
@[simp]
theorem mk_apply (v : V) (w : W) : mk R V W v w = (v ⊗ₜ[R] w : V ⊗[R] W) := (rfl)

/-- The continuous linear map `V ⊗^! W → V' ⊗^! W'` induced by continuous linear maps `V → V'` and
`W → W'`. -/
noncomputable def map (f : V →L[R] V') (g : W →L[R] W') :
    ShriekTensorCompletion R V W →L[R] ShriekTensorCompletion R V' W' :=
  ContinuousLinearMap.completion
    ⟨TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W'), continuous_tensorMap f g⟩

/-- On `V ⊗[R] W` the induced map is the tensor product of the two maps. -/
@[simp]
theorem map_coe (f : V →L[R] V') (g : W →L[R] W') (z : V ⊗[R] W) :
    map f g z = TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W') z :=
  ContinuousLinearMap.completion_apply_coe _ z

/-- The identities of the factors induce the identity. -/
@[simp]
theorem map_id : map (.id R V) (.id R W) = .id R (ShriekTensorCompletion R V W) :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- The induced map of a composite is the composite of the induced maps. -/
theorem map_comp (f' : V' →L[R] V'') (g' : W' →L[R] W'') (f : V →L[R] V') (g : W →L[R] W') :
    map (f' ∘L f) (g' ∘L g) = map f' g' ∘L map f g :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- Applying two induced maps in succession is applying the map induced by the composites. -/
@[simp]
theorem map_map (f' : V' →L[R] V'') (g' : W' →L[R] W'') (f : V →L[R] V') (g : W →L[R] W')
    (x : ShriekTensorCompletion R V W) : map f' g' (map f g x) = map (f' ∘L f) (g' ∘L g) x := by
  rw [map_comp, ContinuousLinearMap.comp_apply]

/-- The induced map is additive in the map of the first factor. -/
theorem map_add_left [ContinuousAdd V'] (f₁ f₂ : V →L[R] V') (g : W →L[R] W') :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun v w ↦ by
    simp [add_tmul, Completion.coe_add]

/-- The induced map is additive in the map of the second factor. -/
theorem map_add_right [ContinuousAdd W'] (f : V →L[R] V') (g₁ g₂ : W →L[R] W') :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun v w ↦ by
    simp [tmul_add, Completion.coe_add]

/-- The induced map is homogeneous in the map of the first factor. -/
theorem map_smul_left [ContinuousConstSMul R V'] (r : R) (f : V →L[R] V') (g : W →L[R] W') :
    map (r • f) g = r • map f g :=
  continuousLinearMap_ext fun v w ↦ by simp [← smul_tmul', Completion.coe_smul]

/-- The induced map is homogeneous in the map of the second factor. -/
theorem map_smul_right [ContinuousConstSMul R W'] (r : R) (f : V →L[R] V') (g : W →L[R] W') :
    map f (r • g) = r • map f g :=
  continuousLinearMap_ext fun v w ↦ by simp [Completion.coe_smul]

/-- The zero map of the first factor induces the zero map. -/
@[simp]
theorem map_zero_left (g : W →L[R] W') : map (0 : V →L[R] V') g = 0 :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- The zero map of the second factor induces the zero map. -/
@[simp]
theorem map_zero_right (f : V →L[R] V') : map f (0 : W →L[R] W') = 0 :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- The equivalence of completed tensor products induced by equivalences of the factors. -/
noncomputable def congr (e : V ≃L[R] V') (e' : W ≃L[R] W') :
    ShriekTensorCompletion R V W ≃L[R] ShriekTensorCompletion R V' W' :=
  .ofContinuousLinearMap (map e e') (map e.symm e'.symm)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

/-- The equivalence induced by equivalences of the factors is the induced map. -/
@[simp]
theorem congr_apply (e : V ≃L[R] V') (e' : W ≃L[R] W') (x : ShriekTensorCompletion R V W) :
    congr e e' x = map (e : V →L[R] V') (e' : W →L[R] W') x := (rfl)

/-- The inverse of the equivalence induced by equivalences of the factors is induced by their
inverses. -/
@[simp]
theorem congr_symm (e : V ≃L[R] V') (e' : W ≃L[R] W') :
    (congr e e').symm = congr e.symm e'.symm := (rfl)

/-- The scalar action of `A` on `V ⊗^! W` is through the first factor. -/
@[simp]
theorem smul_coe_tmul {A : Type*} [Semiring A] [Module A V] [SMulCommClass R A V]
    [ContinuousConstSMul A V] (a : A) (v : V) (w : W) :
    a • ((v ⊗ₜ[R] w : V ⊗[R] W) : ShriekTensorCompletion R V W) =
      ((a • v) ⊗ₜ[R] w : V ⊗[R] W) := by
  rw [← smul_tmul', Completion.coe_smul]

/-- An induced map is linear for scalar actions on the first factors with which the map of the first
factors is compatible. -/
theorem map_apply_smul_of_map_smul {A : Type*} [Semiring A] [Module A V] [SMulCommClass R A V]
    [ContinuousConstSMul A V] [Module A V'] [SMulCommClass R A V'] [ContinuousConstSMul A V']
    {f : V →L[R] V'} (a : A) (hf : ∀ v, f (a • v) = a • f v) (g : W →L[R] W')
    (x : ShriekTensorCompletion R V W) :
    map f g (a • x) = a • map f g x :=
  DFunLike.congr_fun (continuousLinearMap_ext (f := map f g ∘L (a • .id R _))
    (g := a • map f g) fun v w ↦ by simp [hf]) x

end Functor

section Lift

variable {R V W M : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup M] [Module R M] [UniformSpace M] [IsUniformAddGroup M] [ContinuousConstSMul R M]
  [CompleteSpace M] [T0Space M]

/-- The continuous linear map from the completed tensor product to a complete Hausdorff module
induced by a bilinear map `B` for which the linear map `V ⊗[R] W → M` is continuous. If `M` is
linearly topologized, `TauCeti.ShriekTensorCompletion.continuous_tensorProduct_iff` states this
condition in terms of open submodules, and for uniform additive groups `V` and `W` it is equivalent
to the uniform continuity of `B`
(`TauCeti.ShriekTensorCompletion.uniformContinuous_iff_continuous_tensorLift`). -/
noncomputable def lift (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B)) :
    ShriekTensorCompletion R V W →L[R] M :=
  have := uniformContinuousConstSMul_of_continuousConstSMul R M
  ContinuousLinearMap.fromCompletion ⟨TensorProduct.lift B, hB⟩

/-- On `V ⊗[R] W` the map induced by a bilinear map is the usual one. -/
@[simp]
theorem lift_coe (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B))
    (z : V ⊗[R] W) : lift B hB z = TensorProduct.lift B z :=
  have := uniformContinuousConstSMul_of_continuousConstSMul R M
  ContinuousLinearMap.fromCompletion_apply_coe _ z

/-- **The universal property of the completed tensor product.** For `M` complete and Hausdorff,
continuous linear maps `V ⊗^! W → M` are the same as bilinear maps `V × W → M` for which the linear
map `V ⊗[R] W → M` is continuous. -/
noncomputable def liftEquiv :
    {B : V →ₗ[R] W →ₗ[R] M // Continuous (TensorProduct.lift B)} ≃
      (ShriekTensorCompletion R V W →L[R] M) where
  toFun B := lift B.val B.property
  invFun f := ⟨(mk R V W).compr₂ f.toLinearMap, by
    simpa [mk, TensorProduct.lift_compr₂, TensorProduct.lift_mk] using
      f.continuous.comp (Completion.continuous_coe (V ⊗[R] W))⟩
  left_inv B := Subtype.ext <| by ext v w; simp
  right_inv f := continuousLinearMap_ext fun v w ↦ by simp

/-- The universal property sends a bilinear map to its extension. -/
@[simp]
theorem liftEquiv_apply (B : {B : V →ₗ[R] W →ₗ[R] M // Continuous (TensorProduct.lift B)}) :
    liftEquiv B = lift B.val B.property := (rfl)

/-- The bilinear map corresponding to `f` is `(v, w) ↦ f (v ⊗ w)`. -/
@[simp]
theorem liftEquiv_symm_apply_apply (f : ShriekTensorCompletion R V W →L[R] M) (v : V) (w : W) :
    (liftEquiv.symm f).val v w = f (v ⊗ₜ[R] w : V ⊗[R] W) := (rfl)

/-- The universal property is natural in the factors: precomposing the extension of `B` with an
induced map gives the extension of the bilinear map `(v, w) ↦ B (f v) (g w)`. -/
theorem lift_comp_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
    (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B))
    (f : V' →L[R] V) (g : W' →L[R] W) :
    lift B hB ∘L map f g = lift (B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W))
      (continuous_tensorLift_compl₁₂ hB f g) :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- Applying an induced map and then the extension of `B` is applying the extension of the bilinear
map `(v, w) ↦ B (f v) (g w)`. -/
theorem lift_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
    (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B))
    (f : V' →L[R] V) (g : W' →L[R] W) (x : ShriekTensorCompletion R V' W') :
    lift B hB (map f g x) = lift (B.compl₁₂ (f : V' →ₗ[R] V) (g : W' →ₗ[R] W))
      (continuous_tensorLift_compl₁₂ hB f g) x := by
  rw [← lift_comp_map, ContinuousLinearMap.comp_apply]

/-- The universal property is natural in the target: composing the extension of `B` with a
continuous linear map `h` gives the extension of the bilinear map `(v, w) ↦ h (B v w)`. -/
theorem comp_lift {M' : Type*} [AddCommGroup M'] [Module R M'] [UniformSpace M']
    [IsUniformAddGroup M'] [ContinuousConstSMul R M'] [CompleteSpace M'] [T0Space M']
    (h : M →L[R] M') (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B)) :
    h ∘L lift B hB = lift (B.compr₂ (h : M →ₗ[R] M'))
      (continuous_tensorLift_compr₂ hB h) :=
  continuousLinearMap_ext fun v w ↦ by simp

/-- Applying the extension of `B` and then a continuous linear map `h` is applying the extension of
the bilinear map `(v, w) ↦ h (B v w)`. -/
theorem apply_lift {M' : Type*} [AddCommGroup M'] [Module R M'] [UniformSpace M']
    [IsUniformAddGroup M'] [ContinuousConstSMul R M'] [CompleteSpace M'] [T0Space M']
    (h : M →L[R] M') (B : V →ₗ[R] W →ₗ[R] M) (hB : Continuous (TensorProduct.lift B))
    (x : ShriekTensorCompletion R V W) :
    h (lift B hB x) = lift (B.compr₂ (h : M →ₗ[R] M'))
      (continuous_tensorLift_compr₂ hB h) x := by
  rw [← comp_lift, ContinuousLinearMap.comp_apply]

end Lift

section UniformLift

variable {R V W M : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup W] [Module R W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup M] [Module R M] [UniformSpace M] [IsUniformAddGroup M] [IsLinearTopology R M]
  [CompleteSpace M] [T0Space M]

variable (R V W) in
/-- The universal bilinear map `(v, w) ↦ v ⊗ w` into the completed tensor product is uniformly
continuous. -/
theorem uniformContinuous_mk : UniformContinuous fun p : V × W ↦ mk R V W p.1 p.2 := by
  simpa [Function.comp_def] using
    (Completion.uniformContinuous_coe _).comp (uniformContinuous_tmul R V W)

/-- **The universal property for uniformly continuous bilinear maps.** For uniform additive groups
`V` and `W`, and `M` linearly topologized, complete and Hausdorff, continuous linear maps
`V ⊗^! W → M` are the same as uniformly continuous bilinear maps `V × W → M`. -/
noncomputable def uniformLiftEquiv :
    {B : V →ₗ[R] W →ₗ[R] M // UniformContinuous fun p : V × W ↦ B p.1 p.2} ≃
      (ShriekTensorCompletion R V W →L[R] M) :=
  have := IsLinearTopology.continuousConstSMul R M
  (Equiv.subtypeEquivRight fun _ ↦ uniformContinuous_iff_continuous_tensorLift).trans liftEquiv

/-- On `V ⊗[R] W` the map corresponding to a uniformly continuous bilinear map is the usual one. -/
@[simp]
theorem uniformLiftEquiv_apply_coe
    (B : {B : V →ₗ[R] W →ₗ[R] M // UniformContinuous fun p : V × W ↦ B p.1 p.2}) (z : V ⊗[R] W) :
    uniformLiftEquiv B z = TensorProduct.lift B.val z := by
  simp [uniformLiftEquiv]

/-- The uniformly continuous bilinear map corresponding to `f` is `(v, w) ↦ f (v ⊗ w)`. -/
@[simp]
theorem uniformLiftEquiv_symm_apply_apply (f : ShriekTensorCompletion R V W →L[R] M) (v : V)
    (w : W) : (uniformLiftEquiv.symm f).val v w = f (v ⊗ₜ[R] w : V ⊗[R] W) := by
  simp [uniformLiftEquiv]

end UniformLift

end ShriekTensorCompletion

end TauCeti
