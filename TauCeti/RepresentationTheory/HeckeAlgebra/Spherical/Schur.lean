/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.GroupTheory.Index.IsUnit
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.HeckeOperator.LeftMean
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Central Hecke operators on an irreducible module

Let `K` be a compact open subgroup of a topological group `G`, of invertible pro-order in the
coefficient ring `k` (automatic for a field `k` of characteristic zero), and `π` a representation of
`G` on `V` which is irreducible jointly with a family of operators commuting with `G`: no proper
nonzero subspace is stable under `G` and under the family. If a central element of the Hecke algebra
of `(G, K)` has an eigenvector among the `K`-fixed vectors, then it acts on all of them by the
eigenvalue. So if the Hecke algebra is commutative, and each of its elements has an eigenvector,
then it acts on the `K`-fixed vectors through a character.

For the empty family this is Schur's lemma for the spherical line of an irreducible representation
(`TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic`). The family allows `G` to be one of
several groups or algebras acting on `V`. For example `G` can be the group of points of a reductive
group at one place of a number field, and `V` an irreducible representation of the adelic group.
The restriction of `V` to `G` is then far from irreducible, and its `K`-fixed vectors are usually of
infinite dimension, but the Hecke algebra of `(G, K)` still acts on them through a character.

## Main results

* `Representation.heckeOp_apply_eq_smul_of_mem_center`: a central Hecke operator acts by its
  eigenvalue.
* `Representation.existsUnique_hasSphericalCharacter_iff`: the Hecke algebra acts through a unique
  character exactly when there is a nonzero `K`-fixed vector and every element acts by a scalar.
* `Representation.existsUnique_hasSphericalCharacter_of_forall_exists_eigenvector`: a commutative
  Hecke algebra each of whose elements has an eigenvector acts through a unique character.
-/

public section

open TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace Representation

variable {k G V : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {K : Subgroup G} [CompactSpace K]

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V] {π : Representation k G V}

/-- **Schur's lemma for a central Hecke operator.** Let `K` be a compact open subgroup of
invertible pro-order, and let `V` have no proper nonzero subspace which is stable under `G` and
under all operators `f i`, where the `f i` commute with `G`. If a central element `T` of the Hecke
algebra of `(G, K)` has a nonzero `K`-fixed eigenvector, then `T` acts on all `K`-fixed vectors of
`V` by the eigenvalue. -/
theorem heckeOp_apply_eq_smul_of_mem_center (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder k K)
    {ι : Type*} {f : ι → Module.End k V} (hf : ∀ i g, Commute (f i) (π g))
    (hV : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, π g v ∈ W) → (∀ i, ∀ v ∈ W, f i v ∈ W) →
      W ≠ ⊥ → W = ⊤)
    {T : K.HeckeFunctionAlgebra k} (hT : T ∈ Subalgebra.center k (K.HeckeFunctionAlgebra k)) {c : k}
    {v : V} (hv : v ∈ weightSpace (π.comp K.subtype) 1) (hv0 : v ≠ 0)
    (hTv : π.heckeOp K T v = c • v) {x : V} (hx : x ∈ weightSpace (π.comp K.subtype) 1) :
    π.heckeOp K T x = c • x := by
  have : IsSmooth π := isSmooth_of_mem_smoothVectors_of_commute hf hV
    (invariants_le_toSubmodule_smoothVectors hKo (weightSpace_one (π.comp K.subtype) ▸ hv)) hv0
  have : IsSmooth (π.comp K.subtype) := IsSmooth.comp continuous_subtypeVal
  -- `N` is the space of `K`-fixed eigenvectors. Its translates span `V`, and the averaging
  -- projector `e` sends every translate of `N` into `N`.
  let N : Submodule k V :=
    ((π.heckeAction K T).eigenspace c).map (weightSpace (π.comp K.subtype) 1).subtype
  have mem_N {y : V} : y ∈ N ↔ y ∈ weightSpace (π.comp K.subtype) 1 ∧ π.heckeOp K T y = c • y := by
    simp [N, Subtype.ext_iff, and_comm]
  let e := smoothAverage (π.comp K.subtype) hK
  have : Nontrivial V := ⟨v, 0, hv0⟩
  have := Module.nontrivial k V
  have he (g : G) {y : V} (hy : y ∈ N) : e (π g y) ∈ N := by
    obtain ⟨hyK, hTy⟩ := mem_N.1 hy
    have hu : IsUnit ((ConjAct.toConjAct g • K).relIndex K : k) :=
      hK.isUnit_index (Subgroup.isOpen_conjAct_smul_subgroupOf K hKo g)
    have := Subgroup.isFiniteRelIndex_of_isUnit_relIndex hu
    have hg : π.heckeOp K (indicatorDoubleCoset K k g) y ∈ N := by
      refine mem_N.2 ⟨?_, ?_⟩
      · rw [heckeOp_indicatorDoubleCoset]
        exact π.doubleCosetOperator_apply_mem_weightSpace g hyK
      · rw [heckeOp_comm_of_commute (Subalgebra.mem_center_iff.1 hT _).symm π
          (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hyK), hTy,
          heckeOp_smul_right _ (isHeckeFunction _).finite_support]
    rwa [heckeOp_indicatorDoubleCoset,
      doubleCosetOperator_apply_eq_relIndex_smul_smoothAverage hK g hyK,
      ← Nat.cast_smul_eq_nsmul k, N.smul_mem_iff_of_isUnit hu] at hg
  have hfN (i : ι) {y : V} (hy : y ∈ N) : f i y ∈ N := by
    obtain ⟨hyK, hTy⟩ := mem_N.1 hy
    let F : IntertwiningMap π π := ⟨f i, fun g ↦ (hf i g).eq⟩
    refine mem_N.2 ⟨mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun a ha ↦ ?_, ?_⟩
    · exact (F.isIntertwining π π a y).symm.trans
        (congrArg F (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hyK a ha))
    · exact ((F.apply_heckeOp T y).symm.trans (congrArg F hTy)).trans (map_smul F c y)
  have hW : ⨆ g, N.map (π g) = ⊤ := iSup_map_eq_top_of_commute hf hV (fun i _ hy ↦ hfN i hy)
    ((Submodule.ne_bot_iff _).2 ⟨v, mem_N.2 ⟨hv, hTv⟩, hv0⟩)
  have hle : ⨆ g, N.map (π g) ≤ N.comap e := iSup_le fun g ↦ by
    rintro _ ⟨y, hy, rfl⟩
    exact he g hy
  have hex : e x ∈ N := hle (hW ▸ Submodule.mem_top)
  rw [smoothAverage_apply_of_mem_invariants _ hK (weightSpace_one (π.comp K.subtype) ▸ hx)] at hex
  exact (mem_N.1 hex).2

end CommRing

section Field

variable [Field k] [AddCommGroup V] [Module k V] {π : Representation k G V}

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K] in
/-- The Hecke algebra acts on the `K`-fixed vectors through a unique character exactly when there is
a nonzero `K`-fixed vector and every element of the Hecke algebra acts on them by a scalar. -/
theorem existsUnique_hasSphericalCharacter_iff :
    (∃! χ, π.HasSphericalCharacter K χ) ↔ Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
      ∀ T : K.HeckeFunctionAlgebra k, ∃ c : k, ∀ v ∈ weightSpace (π.comp K.subtype) 1,
        π.heckeOp K T v = c • v := by
  refine ⟨fun ⟨χ, hχ, _⟩ ↦ ⟨hχ.nontrivial, fun T ↦
    ⟨χ T, ((π.hasSphericalCharacter_iff K χ).1 hχ).2 T⟩⟩, fun ⟨_, h⟩ ↦ ?_⟩
  choose c hc using h
  obtain ⟨v, hv⟩ := exists_ne (0 : weightSpace (π.comp K.subtype) 1)
  refine existsUnique_of_exists_of_unique
    ⟨(π.heckeAction K).eigenvalueHomOfJointEigenvector c v hv fun T ↦
      Module.End.mem_eigenspace_iff.2 (Subtype.ext (by simpa using hc T v v.property)), ?_⟩
    fun _ _ h h' ↦ h.unique h'
  exact (π.hasSphericalCharacter_iff K _).2 ⟨‹_›, fun T w hw ↦ by simpa using hc T w hw⟩

/-- **A commutative Hecke algebra acts through a character.** Let `K` be a compact open subgroup of
invertible pro-order whose Hecke algebra is commutative, and let `V` have no proper nonzero
subspace which is stable under `G` and under all operators `f i`, where the `f i` commute with `G`.
If `V` has a nonzero `K`-fixed vector, and every element of the Hecke algebra has an eigenvector
among the `K`-fixed vectors, then the Hecke algebra acts on the `K`-fixed vectors through a unique
character. -/
theorem existsUnique_hasSphericalCharacter_of_forall_exists_eigenvector
    [IsMulCommutative (K.HeckeFunctionAlgebra k)]
    (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder k K)
    {ι : Type*} {f : ι → Module.End k V} (hf : ∀ i g, Commute (f i) (π g))
    (hV : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, π g v ∈ W) → (∀ i, ∀ v ∈ W, f i v ∈ W) →
      W ≠ ⊥ → W = ⊤)
    (h : ∀ T : K.HeckeFunctionAlgebra k, ∃ (c : k) (v : V),
      v ∈ weightSpace (π.comp K.subtype) 1 ∧ v ≠ 0 ∧ π.heckeOp K T v = c • v) :
    ∃! χ, π.HasSphericalCharacter K χ := by
  refine existsUnique_hasSphericalCharacter_iff.2 ⟨?_, fun T ↦ ?_⟩
  · obtain ⟨-, v, hv, hv0, -⟩ := h 1
    exact Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
  · obtain ⟨c, v, hv, hv0, hTv⟩ := h T
    exact ⟨c, fun x hx ↦ heckeOp_apply_eq_smul_of_mem_center hKo hK hf hV
      (Subalgebra.mem_center_iff.2 fun T' ↦ mul_comm' T' T) hv hv0 hTv hx⟩

end Field

end Representation
