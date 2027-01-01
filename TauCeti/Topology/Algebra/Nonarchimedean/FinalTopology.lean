/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.Topology.Algebra.Nonarchimedean.Lattice

import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.Topology.Algebra.Monoid

/-!
# Final nonarchimedean group topologies

Given additive maps `φ i : W i →+ V` from a family of topological spaces into a group `V`,
`TauCeti.finalNonarchimedeanTopology φ` is the finest nonarchimedean group topology on `V`
making every `φ i` continuous: the infimum of all nonarchimedean group topologies with this
property, which is again one of them. It differs from Mathlib's finest additive group topology
`AddGroupTopology.coinduced`: for the identity of `ℝ`, the latter is the usual topology, while the
only nonarchimedean group topology on `ℝ` coarser than the usual one is the indiscrete topology,
as `ℝ` is connected. For a countable family of maps out of nonarchimedean groups into a commutative
group the two notions agree: the final nonarchimedean topology is then the finest group topology
making every `φ i` continuous
(`TauCeti.FinalNonarchimedeanTopology.continuous_iff_of_countable`).

An additive map out of `V` into a nonarchimedean topological group is continuous exactly when its
composites with all the `φ i` are continuous
(`TauCeti.FinalNonarchimedeanTopology.continuous_iff`). When `V` is commutative and the sources
have continuous addition, an additive subgroup of `V` is open exactly when its preimage under every
`φ i` is open (`TauCeti.FinalNonarchimedeanTopology.isOpen_addSubgroup_iff`), so these subgroups
form a basis of neighbourhoods of zero (`TauCeti.FinalNonarchimedeanTopology.hasBasis_nhds_zero`).

The topology does not depend on a choice of scalars, but it is compatible with them. Constant
scalar multiplications that the `φ i` intertwine and that are continuous on the sources are
continuous on `V` (`TauCeti.FinalNonarchimedeanTopology.continuousConstSMul`); for linear maps out
of seminormed modules over a normed ring whose images span `V`, scalar multiplication is even
jointly continuous (`TauCeti.FinalNonarchimedeanTopology.continuousSMul`). If the `φ i` are
`R`-linear and the sources have bases of neighbourhoods of zero made of `R`-submodules, then so
does `V` (`TauCeti.FinalNonarchimedeanTopology.isLinearTopology`); the hypothesis
`IsLinearTopology R (E i)` has to be supplied for the sources. Take for `R` the valuation ring of a
nonarchimedean field `K`, for the sources ultrametric normed `K`-vector spaces, whose balls around
zero are `R`-submodules, so that they are linearly topologized over `R`
(`TauCeti.isLinearTopology_of_norm_le_one`), and `K`-linear maps whose images span `V`. Then the
open subgroups of `V` can be shrunk to open lattices and `V` is a topological `K`-vector space, so
the final nonarchimedean topology is the locally convex inductive limit topology of the `φ i`, in
the sense of nonarchimedean functional analysis. This is how the space of locally analytic
functions on `ℤ_p`, the union of its Banach stages of functions analytic on the discs of a fixed
radius, is topologized.

No separation or injectivity assumption is made; in particular the topology need not be
Hausdorff.

The construction as an infimum, and the proof of the universal property through induced
topologies, follow `TauCeti.finalLocallyConvexTopology`, the counterpart for real locally convex
spaces.

## Main definitions

* `TauCeti.finalNonarchimedeanTopology φ`: the finest nonarchimedean group topology on `V` making
  every `φ i` continuous.

## Main results

* `TauCeti.FinalNonarchimedeanTopology.continuous`: every `φ i` is continuous.
* `TauCeti.FinalNonarchimedeanTopology.le_iff`: a nonarchimedean group topology is coarser than the
  final one exactly when it makes every `φ i` continuous.
* `TauCeti.FinalNonarchimedeanTopology.continuous_iff`: the universal property.
* `TauCeti.FinalNonarchimedeanTopology.continuous_iff_of_countable`: the universal property of a
  countable family for maps into arbitrary topological additive monoids.
* `TauCeti.FinalNonarchimedeanTopology.isOpen_addSubgroup_iff`,
  `TauCeti.FinalNonarchimedeanTopology.hasBasis_nhds_zero`: the open subgroups.
* `TauCeti.FinalNonarchimedeanTopology.continuousConstSMul`,
  `TauCeti.FinalNonarchimedeanTopology.continuousSMul`,
  `TauCeti.FinalNonarchimedeanTopology.isLinearTopology`: compatibility with scalars.

## References

* P. Schneider, *Nonarchimedean functional analysis*, Springer Monographs in Mathematics (2002),
  §5.E.
-/

public section

open Filter TopologicalSpace Topology

namespace TauCeti

variable {ι : Type*} {W : ι → Type*} {V : Type*} [∀ i, TopologicalSpace (W i)]

section AddGroup

variable [∀ i, AddZeroClass (W i)] [AddGroup V]

/-- The finest nonarchimedean additive group topology on `V` making all the additive maps `φ i`
continuous. For linear maps out of ultrametric normed spaces over a nonarchimedean field, this is
the locally convex inductive limit topology (see
`TauCeti.FinalNonarchimedeanTopology.isLinearTopology`). -/
@[instance_reducible]
def finalNonarchimedeanTopology (φ : ∀ i, W i →+ V) : TopologicalSpace V :=
  sInf {t | (⨆ i, coinduced (φ i) inferInstance) ≤ t ∧ @NonarchimedeanAddGroup V _ t}

namespace FinalNonarchimedeanTopology

variable (φ : ∀ i, W i →+ V)

instance : @NonarchimedeanAddGroup V _ (finalNonarchimedeanTopology φ) :=
  nonarchimedeanAddGroup_sInf fun _ ⟨_, ht⟩ ↦ ht

/-- Every generating map is continuous for the final nonarchimedean topology. -/
@[fun_prop]
theorem continuous (i : ι) :
    @Continuous (W i) V inferInstance (finalNonarchimedeanTopology φ) (φ i) :=
  continuous_iff_coinduced_le.2 <|
    (le_iSup (fun j ↦ coinduced (φ j) inferInstance) i).trans (le_sInf fun _ ⟨ht, _⟩ ↦ ht)

/-- A nonarchimedean group topology is coarser than the final one exactly when it makes every
generating map continuous. Topologies are ordered in Lean by reverse fineness. -/
theorem le_iff (t : TopologicalSpace V) [@NonarchimedeanAddGroup V _ t] :
    finalNonarchimedeanTopology φ ≤ t ↔ ∀ i, @Continuous (W i) V inferInstance t (φ i) := by
  refine ⟨fun h i ↦ continuous_iff_coinduced_le.2
    ((continuous_iff_coinduced_le.1 (continuous φ i)).trans h), fun h ↦ ?_⟩
  exact sInf_le ⟨iSup_le fun i ↦ continuous_iff_coinduced_le.1 (h i), inferInstance⟩

/-- **The universal property of the final nonarchimedean topology.** An additive map from `V`
into a nonarchimedean topological group is continuous exactly when its composites with all the
generating maps are continuous. -/
theorem continuous_iff {X : Type*} [AddGroup X] [TopologicalSpace X] [NonarchimedeanAddGroup X]
    {F : Type*} [FunLike F V X] [AddMonoidHomClass F V X] (T : F) :
    @Continuous V X (finalNonarchimedeanTopology φ) inferInstance T ↔
      ∀ i, Continuous (T ∘ φ i) := by
  have := nonarchimedeanAddGroup_induced T
  rw [continuous_iff_le_induced, le_iff]
  simp only [continuous_induced_rng]

/-- **Constant scalar multiplication is continuous** for the final nonarchimedean topology,
provided that it is continuous on the sources and that the generating maps intertwine it. -/
theorem continuousConstSMul {M : Type*} [DistribSMul M V] [∀ i, SMul M (W i)]
    [∀ i, ContinuousConstSMul M (W i)] (hφ : ∀ i (c : M) (w : W i), φ i (c • w) = c • φ i w) :
    @ContinuousConstSMul M V (finalNonarchimedeanTopology φ) _ := by
  let := finalNonarchimedeanTopology φ
  refine ⟨fun c ↦ (continuous_iff φ (DistribSMul.toAddMonoidHom V c)).2 fun i ↦ ?_⟩
  convert (continuous φ i).comp (continuous_const_smul c) using 1
  ext w
  simp [hφ]

end FinalNonarchimedeanTopology

end AddGroup

section AddCommGroup

variable [∀ i, AddGroup (W i)] [AddCommGroup V]

namespace FinalNonarchimedeanTopology

variable (φ : ∀ i, W i →+ V)

/-- When the sources have continuous addition, an additive subgroup of `V` is open for the final
nonarchimedean topology exactly when its preimage under every generating map is open. -/
theorem isOpen_addSubgroup_iff [∀ i, ContinuousAdd (W i)] (U : AddSubgroup V) :
    IsOpen[finalNonarchimedeanTopology φ] (U : Set V) ↔ ∀ i, IsOpen (φ i ⁻¹' U) := by
  let := finalNonarchimedeanTopology φ
  refine ⟨fun hU i ↦ hU.preimage (continuous φ i), fun hU ↦ ?_⟩
  -- `U` is the kernel of the quotient map onto the discrete group `V ⧸ U`, which is continuous
  -- by the universal property.
  let _ : TopologicalSpace (V ⧸ U) := ⊥
  have : DiscreteTopology (V ⧸ U) := ⟨rfl⟩
  have : NonarchimedeanAddGroup (V ⧸ U) :=
    ⟨fun N hN ↦ ⟨⟨⊥, isOpen_discrete _⟩,
      fun x hx ↦ (AddSubgroup.mem_bot.mp hx) ▸ mem_of_mem_nhds hN⟩⟩
  have hmk : Continuous (QuotientAddGroup.mk' U) := by
    refine (continuous_iff φ _).2 fun i ↦ continuous_discrete_rng.2 fun b ↦ ?_
    obtain hb | ⟨w₀, hw₀⟩ := ((QuotientAddGroup.mk' U ∘ φ i) ⁻¹' {b}).eq_empty_or_nonempty
    · rw [hb]
      exact isOpen_empty
    · -- the fibre through `w₀` is the translate by `w₀` of the open preimage of `U`
      convert (hU i).preimage ((continuous_const (y := -w₀)).add continuous_id) using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hw₀ ⊢
      rw [← hw₀, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, eq_comm,
        QuotientAddGroup.eq]
      simp
  convert (isOpen_discrete {(0 : V ⧸ U)}).preimage hmk using 1
  ext v
  simp

/-- When the sources have continuous addition, the additive subgroups of `V` whose preimages under
all the generating maps are open form a basis of neighbourhoods of zero for the final
nonarchimedean topology. -/
theorem hasBasis_nhds_zero [∀ i, ContinuousAdd (W i)] :
    (@nhds V (finalNonarchimedeanTopology φ) 0).HasBasis
      (fun U : AddSubgroup V ↦ ∀ i, IsOpen (φ i ⁻¹' U)) (fun U ↦ (U : Set V)) := by
  let := finalNonarchimedeanTopology φ
  refine ⟨fun N ↦ ⟨fun hN ↦ ?_, fun ⟨U, hU, hUN⟩ ↦ ?_⟩⟩
  · obtain ⟨O, hO⟩ := NonarchimedeanAddGroup.is_nonarchimedean N hN
    exact ⟨O.toAddSubgroup, (isOpen_addSubgroup_iff φ _).1 O.isOpen, hO⟩
  · exact Filter.mem_of_superset (((isOpen_addSubgroup_iff φ U).2 hU).mem_nhds U.zero_mem) hUN

/-- **The universal property for countable families.** Let the `φ i` be a countable family of
additive maps out of nonarchimedean groups. An additive map from `V` into any topological additive
monoid is continuous for the final nonarchimedean topology exactly when its composites with all the
generating maps are continuous. In contrast to `continuous_iff`, the target need not be a
nonarchimedean group, so the final nonarchimedean topology is the finest group topology making the
`φ i` continuous. -/
theorem continuous_iff_of_countable [Countable ι] [∀ i, NonarchimedeanAddGroup (W i)] {X : Type*}
    [AddZeroClass X] [TopologicalSpace X] [ContinuousAdd X] {F : Type*} [FunLike F V X]
    [AddMonoidHomClass F V X] (T : F) :
    @Continuous V X (finalNonarchimedeanTopology φ) inferInstance T ↔
      ∀ i, Continuous (T ∘ φ i) := by
  let := finalNonarchimedeanTopology φ
  refine ⟨fun h i ↦ h.comp (continuous φ i), fun h ↦ continuous_of_continuousAt_zero T ?_⟩
  rw [ContinuousAt, map_zero]
  intro N hN
  -- For the topology on `V` induced by `T`, `φ i` maps an open subgroup `G i` to `B i`, and finite
  -- sums of elements of the `B i` lie in `T ⁻¹' N`. So the open subgroup generated by the images of
  -- the `G i` lies in `T ⁻¹' N`.
  have hTN : T ⁻¹' N ∈ @nhds V (.induced T inferInstance) 0 := by
    simpa only [nhds_induced, map_zero] using preimage_mem_comap hN
  obtain ⟨B, hB, hBN⟩ := @exists_mem_nhds_zero_forall_sum_mem ι _ V _ (.induced T inferInstance)
    (continuousAdd_induced T) _ hTN
  have hφB (i : ι) : φ i ⁻¹' B i ∈ 𝓝 0 := by
    obtain ⟨M, hM, hMB⟩ := (mem_nhds_induced T 0 _).1 (hB i)
    exact mem_of_superset ((h i).tendsto' 0 _ (by simp) hM) (Set.preimage_mono hMB)
  choose G hG using fun i ↦ NonarchimedeanAddGroup.is_nonarchimedean _ (hφB i)
  let U : Submodule ℤ V := ⨆ i, ((G i).toAddSubgroup.map (φ i)).toIntSubmodule
  have hU : (U.toAddSubgroup : Set V) ∈ 𝓝 0 := by
    refine (hasBasis_nhds_zero φ).mem_of_mem (i := U.toAddSubgroup) fun i ↦ ?_
    refine AddSubgroup.isOpen_of_mem_nhds (U.toAddSubgroup.comap (φ i)) (g := 0) ?_
    exact Filter.mem_of_superset (G i).mem_nhds_zero fun w hw ↦
      Submodule.mem_iSup_of_mem i (AddSubgroup.mem_map_of_mem _ hw)
  refine Filter.mem_map.2 (Filter.mem_of_superset hU fun v hv ↦ ?_)
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 hv
  refine hBN _ _ fun i _ ↦ ?_
  obtain ⟨g, hg, hgw⟩ := hw i
  exact hgw ▸ hG i hg

section Linear

variable {R : Type*} [Ring R] [Module R V] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, Module R (E i)]

/-- **Final nonarchimedean topologies of linearly topologized modules are linear.** If the `ψ i`
are `R`-linear and every source has a basis of neighbourhoods of zero made of `R`-submodules, so
does `V`. -/
theorem isLinearTopology [∀ i, ContinuousAdd (E i)] [∀ i, IsLinearTopology R (E i)]
    (ψ : ∀ i, E i →ₗ[R] V) :
    @IsLinearTopology R V _ _ _ (finalNonarchimedeanTopology fun i ↦ (ψ i).toAddMonoidHom) := by
  let φ : ∀ i, E i →+ V := fun i ↦ (ψ i).toAddMonoidHom
  let := finalNonarchimedeanTopology φ
  refine (isLinearTopology_iff_hasBasis_open_submodule (R := R)).2 <|
    (hasBasis_nhds_zero φ).to_hasBasis (fun U hU ↦ ?_) fun N hN ↦
      ⟨N.toAddSubgroup, (isOpen_addSubgroup_iff φ N.toAddSubgroup).1 hN, subset_rfl⟩
  -- the submodule generated by the images of open submodules inside the preimages of a given
  -- open subgroup lies in that subgroup and has open preimages
  choose B hB hBU using fun i ↦
    (IsLinearTopology.hasBasis_submodule R).mem_iff.mp ((hU i).mem_nhds (by simp))
  let N : Submodule R V := ⨆ i, (B i).map (ψ i)
  have hNU : (N : Set V) ⊆ U := fun v hv ↦ Submodule.iSup_induction _ (motive := (· ∈ U)) hv
    (fun i _ ⟨w, hw, hwv⟩ ↦ hwv ▸ hBU i hw) U.zero_mem fun _ _ ↦ U.add_mem
  refine ⟨N, (isOpen_addSubgroup_iff φ N.toAddSubgroup).2 fun i ↦ ?_, hNU⟩
  refine AddSubgroup.isOpen_of_mem_nhds ((N.toAddSubgroup).comap (φ i)) (g := 0) ?_
  refine Filter.mem_of_superset (hB i) fun w hw ↦ ?_
  simpa [φ] using Submodule.mem_iSup_of_mem (p := fun i ↦ (B i).map (ψ i)) i
    (Submodule.mem_map_of_mem hw)

/-- **Scalar multiplication is jointly continuous** for the final nonarchimedean topology of
linear maps out of seminormed modules over a normed ring whose images span `V`. Without the
spanning hypothesis the topology may be discrete, as for an empty family. -/
theorem continuousSMul {R : Type*} [NormedRing R] [Module R V] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, IsBoundedSMul R (E i)]
    (ψ : ∀ i, E i →ₗ[R] V) (hψ : ⨆ i, LinearMap.range (ψ i) = ⊤) :
    @ContinuousSMul R V _ _ (finalNonarchimedeanTopology fun i ↦ (ψ i).toAddMonoidHom) := by
  let φ : ∀ i, E i →+ V := fun i ↦ (ψ i).toAddMonoidHom
  let := finalNonarchimedeanTopology φ
  have := continuousConstSMul φ fun i ↦ (ψ i).map_smul
  refine .of_nhds_zero ?_ (fun m ↦ ?_) fun a ↦ (continuous_const_smul a).tendsto' 0 0 (smul_zero a)
  · refine (hasBasis_nhds_zero φ).tendsto_right_iff.2 fun U hU ↦ ?_
    -- Near zero, the scalars of norm at most one send the open subgroup `U'` of the vectors that
    -- they all send into `U` back into `U`; `U'` has open preimages, as they contain small balls.
    let U' : AddSubgroup V :=
      { carrier := {v | ∀ a : R, ‖a‖ ≤ 1 → a • v ∈ U}
        add_mem' := fun hv hv' a ha ↦ by simpa only [smul_add] using U.add_mem (hv a ha) (hv' a ha)
        zero_mem' := fun a _ ↦ by simpa only [smul_zero] using U.zero_mem
        neg_mem' := fun hv a ha ↦ by simpa only [smul_neg] using U.neg_mem (hv a ha) }
    have hU' : (U' : Set V) ∈ 𝓝 0 := by
      refine ((isOpen_addSubgroup_iff φ U').2 fun i ↦ ?_).mem_nhds U'.zero_mem
      refine AddSubgroup.isOpen_of_mem_nhds (U'.comap (φ i)) (g := 0) ?_
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 ((hU i).mem_nhds (x := 0) (by simp))
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun w hw a ha ↦ ?_
      have hw' : a • w ∈ Metric.ball 0 r := by
        rw [mem_ball_zero_iff] at hw ⊢
        exact (norm_smul_le a w).trans_lt (by nlinarith [norm_nonneg a, norm_nonneg w])
      simpa [φ] using hrU hw'
    exact Filter.mem_of_superset (Filter.prod_mem_prod (Metric.closedBall_mem_nhds 0 one_pos) hU')
      fun x hx ↦ hx.2 x.1 (mem_closedBall_zero_iff.1 hx.1)
  · have hm : m ∈ ⨆ i, LinearMap.range (ψ i) := hψ ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun m ↦ Tendsto (· • m) (𝓝 (0 : R)) (𝓝 0)) hm
      (fun i _ ⟨w, hw⟩ ↦ ?_) (by simpa only [smul_zero] using tendsto_const_nhds)
      fun m m' hm hm' ↦ by simpa only [smul_add, add_zero] using hm.add hm'
    subst hw
    have hc : Continuous fun a : R ↦ φ i (a • w) :=
      (continuous φ i).comp (continuous_id.smul continuous_const)
    simpa [φ] using hc.tendsto' 0 0 (by simp)

end Linear

end FinalNonarchimedeanTopology

end AddCommGroup

end TauCeti
