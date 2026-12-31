/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Order.Filter.CountablyGenerated
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.CompactOpens
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Continuous automorphisms acting on compact open subgroups

A continuous automorphism `φ` of a topological group `G` carries a compact open subgroup `U` to
the compact open subgroup `φ • U`, its image. This is an action of `ContinuousAut G` on the
refinement index `TauCeti.CompactOpenSubgroup G` by order isomorphisms, and in particular `G`
acts by conjugation, `U ↦ g U g⁻¹`, through `TauCeti.ContinuousAut.conj`. This is a reindexing of
the levels, not an arrow of the index: conjugation by `diag(p, 1)` moves `GL₂(ℤ_p)` to a different
compact open subgroup of `GL₂(ℚ_p)`. Transport by `g` followed by transport by `h` is transport by
`h * g`.

In a first countable nonarchimedean group, such as a `p`-adic Lie group, every compact open `K₀`
contains a descending sequence of compact open subgroups, each normalized by `K₀`, that is a
neighbourhood basis of the identity. Their quotients `K₀ ⧸ U r` are the finite deck groups of a
tower over level `K₀`.

## Main definitions

* The action of `TauCeti.ContinuousAut G` on `TauCeti.CompactOpenSubgroup G` by images, with
  `TauCeti.ContinuousAut.smul_compactOpenSubgroup_toSubgroup` computing the underlying subgroup.
* `TauCeti.CompactOpenSubgroup.rightConjEquivalence`: the automorphism `U ↦ g⁻¹ U g` of the
  refinement index, regarded as a category with an arrow `U ⟶ V` for each inclusion `U ≤ V`.

## Main results

* `TauCeti.ContinuousAut.conj_smul_compactOpenSubgroup_toSubgroup`: conjugating a compact open
  subgroup is Mathlib's pointwise conjugation `ConjAct.toConjAct g • U` of the underlying subgroup.
* `TauCeti.ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer`: conjugation
  by `g` fixes a compact open subgroup exactly when `g` normalizes it.
* `TauCeti.ContinuousAut.compactOpens_map_eq_smul`: the action on compact open sets is by images.
* `TauCeti.CompactOpenSubgroup.infTrace_normalizerConj_smul`: conjugation commutes with taking the
  trace on `H ⊓ N` of a compact open subgroup of `N`.
* `TauCeti.CompactOpenSubgroup.eventually_normalizerConj_smul_eq`: the elements close to `1` in the
  normalizer of `N` normalize a given compact open subgroup of `N`.
* `TauCeti.CompactOpenSubgroup.rightConjEquivalence_functor_one`,
  `TauCeti.CompactOpenSubgroup.rightConjEquivalence_functor_comp`: conjugation by `1` is the
  identity functor, and conjugation by `g` followed by conjugation by `h` is conjugation by `g * h`.
* `TauCeti.ContinuousAut.toCompactOpens_conj_smul_compactOpenSubgroup`: as a compact open set, the
  conjugate `g U g⁻¹` is the translate of `U` by `g` on the left and by `g⁻¹` on the right.
* `TauCeti.CompactOpenSubgroup.conj_smul_mapOpenSubgroup_eq_self`: the image in `G` of an open
  normal subgroup of a compact open `K₀` is normalized by `K₀`.
* `TauCeti.CompactOpenSubgroup.exists_le_conj_smul_eq`: every open subgroup contains a compact
  open subgroup of a given compact open `K₀` which is normalized by `K₀`.
* `TauCeti.CompactOpenSubgroup.exists_hasAntitoneBasis_conj_smul_eq`: in a first countable
  nonarchimedean group, every compact open `K₀` contains a descending sequence of compact open
  subgroups normalized by `K₀` that is a neighbourhood basis of the identity.

## References

* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20, and §2.2, pp. 27–28: the
  tower of levels, computing its colimit along a normal compact basis, and the transport of
  levels by the group action.
-/

public section

open CategoryTheory Filter Topology
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace ContinuousAut

/-- As a compact open set, the image of `K` under a continuous automorphism `φ` is `φ • K`. -/
theorem compactOpens_map_eq_smul (φ : ContinuousAut G) (K : TopologicalSpace.CompactOpens G) :
    K.map φ φ.continuous φ.toHomeomorph.isOpenMap = φ • K :=
  TopologicalSpace.CompactOpens.ext <| by
    rw [TopologicalSpace.CompactOpens.coe_map, TopologicalSpace.CompactOpens.coe_smul,
      ← Set.image_smul]
    simp only [smul_def]

/-- A continuous automorphism acts on compact open subgroups by taking images. -/
instance : MulAction (ContinuousAut G) (CompactOpenSubgroup G) where
  smul φ U := φ.compactOpenSubgroupOrderIso U
  -- Each `•` is the `smul` field just given; `change` restates it as transport. Then `φ.symm`
  -- is restated as `φ⁻¹` so that the group lemmas for `1` and `*` apply.
  one_smul U := CompactOpenSubgroup.ext fun x ↦ by
    change x ∈ (1 : ContinuousAut G).compactOpenSubgroupOrderIso U ↔ _
    rw [ContinuousMulEquiv.mem_compactOpenSubgroupOrderIso, ← inv_apply, inv_one, one_apply]
  mul_smul φ ψ U := CompactOpenSubgroup.ext fun x ↦ by
    change x ∈ (φ * ψ).compactOpenSubgroupOrderIso U ↔
      x ∈ φ.compactOpenSubgroupOrderIso (ψ.compactOpenSubgroupOrderIso U)
    simp only [ContinuousMulEquiv.mem_compactOpenSubgroupOrderIso, ← inv_apply, mul_inv_rev,
      mul_apply]

/-- The action of a continuous automorphism on compact open subgroups is transport along it by
`ContinuousMulEquiv.compactOpenSubgroupOrderIso`, so that order isomorphism API applies to it. -/
theorem smul_compactOpenSubgroup_def (φ : ContinuousAut G) (U : CompactOpenSubgroup G) :
    φ • U = φ.compactOpenSubgroupOrderIso U :=
  (rfl)

/-- The underlying subgroup of `φ • U` is the image of `U` under `φ`. -/
@[simp]
theorem smul_compactOpenSubgroup_toSubgroup (φ : ContinuousAut G) (U : CompactOpenSubgroup G) :
    (φ • U).toSubgroup = U.toSubgroup.map φ.toMulEquiv.toMonoidHom :=
  φ.compactOpenSubgroupOrderIso_apply_toSubgroup U

/-- An element lies in `φ • U` exactly when its preimage under `φ` lies in `U`. -/
@[simp]
theorem mem_smul_compactOpenSubgroup_iff {φ : ContinuousAut G} {U : CompactOpenSubgroup G}
    {x : G} : x ∈ φ • U ↔ φ.symm x ∈ U :=
  φ.mem_compactOpenSubgroupOrderIso U

/-- The underlying set of `φ • U` is the image of `U` under `φ`. -/
@[simp, norm_cast]
theorem coe_smul_compactOpenSubgroup (φ : ContinuousAut G) (U : CompactOpenSubgroup G) :
    ((φ • U : CompactOpenSubgroup G) : Set G) = φ '' U :=
  φ.coe_compactOpenSubgroupOrderIso U

/-- Transport by a continuous automorphism preserves and reflects inclusion. -/
@[simp]
theorem smul_compactOpenSubgroup_le_smul_iff {φ : ContinuousAut G}
    {U V : CompactOpenSubgroup G} : φ • U ≤ φ • V ↔ U ≤ V :=
  φ.compactOpenSubgroupOrderIso.le_iff_le

/-- Transport by a continuous automorphism commutes with common refinements. -/
theorem smul_compactOpenSubgroup_inf [SeparatelyContinuousMul G] (φ : ContinuousAut G)
    (U V : CompactOpenSubgroup G) : φ • (U ⊓ V) = φ • U ⊓ φ • V :=
  φ.compactOpenSubgroupOrderIso.map_inf U V

section Conj

variable [SeparatelyContinuousMul G]

/-- An element lies in the conjugate `g U g⁻¹` exactly when its conjugate `g⁻¹ x g` lies
in `U`. -/
theorem mem_conj_smul_compactOpenSubgroup_iff {g x : G} {U : CompactOpenSubgroup G} :
    x ∈ conj g • U ↔ g⁻¹ * x * g ∈ U := by
  rw [mem_smul_compactOpenSubgroup_iff, conj_symm_apply]

/-- Conjugating a compact open subgroup by `g` is Mathlib's pointwise conjugation of the
underlying subgroup by `ConjAct.toConjAct g`. -/
theorem conj_smul_compactOpenSubgroup_toSubgroup (g : G) (U : CompactOpenSubgroup G) :
    (conj g • U).toSubgroup = ConjAct.toConjAct g • U.toSubgroup := by
  ext x
  rw [CompactOpenSubgroup.mem_toSubgroup, mem_conj_smul_compactOpenSubgroup_iff]
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]

/-- Conjugation by `g` fixes a compact open subgroup exactly when `g` normalizes its underlying
subgroup. -/
theorem conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer {g : G}
    {U : CompactOpenSubgroup G} :
    conj g • U = U ↔ g ∈ Subgroup.normalizer (U.toSubgroup : Set G) := by
  rw [← CompactOpenSubgroup.toSubgroup_injective.eq_iff, conj_smul_compactOpenSubgroup_toSubgroup]
  exact Subgroup.conjAct_pointwise_smul_iff

/-- Conjugating a compact open subgroup by an element of the normalizer of its underlying subgroup
does not move it. -/
theorem conj_smul_compactOpenSubgroup_eq_self_of_mem_normalizer {g : G}
    {U : CompactOpenSubgroup G} (hg : g ∈ Subgroup.normalizer (U.toSubgroup : Set G)) :
    conj g • U = U :=
  conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.2 hg

/-- Conjugating a compact open subgroup by one of its own elements does not move it. -/
theorem conj_smul_compactOpenSubgroup_eq_self_of_mem {g : G} {U : CompactOpenSubgroup G}
    (hg : g ∈ U) : conj g • U = U :=
  conj_smul_compactOpenSubgroup_eq_self_of_mem_normalizer <|
    Subgroup.le_normalizer (U.mem_toSubgroup.2 hg)

/-- As a compact open set, the conjugate `g U g⁻¹` is the translate of `U` by `g` on the left and by
`g⁻¹` on the right. -/
theorem toCompactOpens_conj_smul_compactOpenSubgroup (g : G) (U : CompactOpenSubgroup G) :
    (conj g • U).toOpenSubgroup.toCompactOpens (conj g • U).isCompact =
      MulOpposite.op g⁻¹ • g • U.toOpenSubgroup.toCompactOpens U.isCompact := by
  refine TopologicalSpace.CompactOpens.ext (Set.ext fun x ↦ ?_)
  simp only [SetLike.mem_coe, OpenSubgroup.mem_toCompactOpens,
    CompactOpenSubgroup.mem_toOpenSubgroup, mem_conj_smul_compactOpenSubgroup_iff,
    TopologicalSpace.CompactOpens.mem_smul_iff_inv_smul_mem, ← MulOpposite.op_inv, inv_inv,
    op_smul_eq_mul, smul_eq_mul, mul_assoc]

end Conj

end ContinuousAut

namespace CompactOpenSubgroup

/-- Let `g` normalize `N` and `H ⊓ N`, for `H` closed. The trace on `H ⊓ N` of the conjugate
`g U g⁻¹` of a compact open subgroup `U` of `N` is the conjugate of the trace of `U`. The element
`g` is given as an element `x` of one normalizer and `y` of the other. -/
theorem infTrace_normalizerConj_smul [SeparatelyContinuousMul G] {N H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : Subgroup.normalizer (N : Set G)}
    {y : Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)} (hxy : (x : G) = y)
    (U : CompactOpenSubgroup N) :
    (N.normalizerConj x • U).infTrace hH = (H ⊓ N).normalizerConj y • U.infTrace hH := by
  ext z
  rw [mem_infTrace, ContinuousAut.mem_smul_compactOpenSubgroup_iff,
    ContinuousAut.mem_smul_compactOpenSubgroup_iff, mem_infTrace]
  refine iff_of_eq (congrArg (· ∈ U) (Subtype.ext ?_))
  rw [Subgroup.coe_normalizerConj_symm_apply, Subgroup.coe_inclusion, Subgroup.coe_inclusion,
    Subgroup.coe_normalizerConj_symm_apply, Subgroup.coe_inv, Subgroup.coe_inv, hxy]

/-- The elements close to `1` in the normalizer of `N` normalize a given compact open subgroup
of `N`. -/
theorem eventually_normalizerConj_smul_eq [IsTopologicalGroup G] {N : Subgroup G}
    (U : CompactOpenSubgroup N) :
    ∀ᶠ m in 𝓝 (1 : Subgroup.normalizer (N : Set G)), N.normalizerConj m • U = U := by
  have hcont : Continuous fun p : Subgroup.normalizer (N : Set G) × N ↦
      N.normalizerConj p.1 p.2 := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, Subgroup.coe_normalizerConj_apply]
    fun_prop
  -- By compactness of `U`, the elements close to `1` conjugate `U` into itself.
  have h₁ : ∀ᶠ m in 𝓝 (1 : Subgroup.normalizer (N : Set G)),
      ∀ u ∈ (U : Set N), N.normalizerConj m u ∈ U :=
    U.isCompact.eventually_forall_of_forall_eventually fun u hu ↦
      hcont.continuousAt.eventually_mem (U.isOpen.mem_nhds (by simpa using hu))
  have h₂ := (continuous_inv.tendsto' (1 : Subgroup.normalizer (N : Set G)) 1 inv_one).eventually h₁
  filter_upwards [h₁, h₂] with m hm hm'
  ext x
  rw [ContinuousAut.mem_smul_compactOpenSubgroup_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa only [ContinuousMulEquiv.apply_symm_apply] using hm _ hx
  · convert hm' x hx using 1
    refine Subtype.ext ?_
    simp

/-! ### Conjugation as an automorphism of the index category -/

section ConjEquivalence

variable [SeparatelyContinuousMul G]

/-- **Right conjugation of levels.** The automorphism `U ↦ g⁻¹ U g` of the category of compact open
subgroups of `G`, in which there is an arrow `U ⟶ V` exactly when `U ≤ V`. It is transport along
`ContinuousAut.conj g⁻¹`, so that `g ↦ rightConjEquivalence g` is a right action. -/
def rightConjEquivalence (g : G) : CompactOpenSubgroup G ≌ CompactOpenSubgroup G :=
  (ContinuousAut.conj g⁻¹).compactOpenSubgroupOrderIso.equivalence

/-- Conjugation by `g` sends the level `U` to `g⁻¹ U g`, the image of `U` under the inner
automorphism `x ↦ g⁻¹ x g`. -/
theorem rightConjEquivalence_functor_obj (g : G) (U : CompactOpenSubgroup G) :
    (rightConjEquivalence g).functor.obj U = ContinuousAut.conj g⁻¹ • U :=
  (ContinuousAut.smul_compactOpenSubgroup_def _ U).symm

/-- An element `x` lies in the level `g⁻¹ U g` exactly when `g x g⁻¹` lies in `U`. -/
@[simp]
theorem mem_rightConjEquivalence_functor_obj {g x : G} {U : CompactOpenSubgroup G} :
    x ∈ (rightConjEquivalence g).functor.obj U ↔ g * x * g⁻¹ ∈ U := by
  rw [rightConjEquivalence_functor_obj, ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff,
    inv_inv]

/-- The conjugate `g⁻¹ x g` lies in the level `g⁻¹ U g` exactly when `x` lies in `U`. -/
theorem inv_mul_mul_mem_rightConjEquivalence_functor_obj {g x : G} {U : CompactOpenSubgroup G} :
    g⁻¹ * x * g ∈ (rightConjEquivalence g).functor.obj U ↔ x ∈ U := by
  simp [mul_assoc]

/-- The inverse of conjugation by `g` is conjugation by `g⁻¹`. -/
@[simp]
theorem rightConjEquivalence_inverse (g : G) :
    (rightConjEquivalence g).inverse = (rightConjEquivalence g⁻¹).functor := by
  refine CategoryTheory.Functor.ext (fun U ↦ CompactOpenSubgroup.ext fun x ↦ ?_) fun _ _ _ ↦
    Subsingleton.elim _ _
  rw [mem_rightConjEquivalence_functor_obj, rightConjEquivalence, OrderIso.equivalence_inverse,
    Monotone.functor_obj, ContinuousMulEquiv.mem_compactOpenSubgroupOrderIso_symm,
    ContinuousAut.conj_apply]

/-- Conjugation by `1` is the identity on levels and on inclusions. -/
@[simp]
theorem rightConjEquivalence_functor_one :
    (rightConjEquivalence (1 : G)).functor = 𝟭 (CompactOpenSubgroup G) :=
  CategoryTheory.Functor.ext (fun U ↦ by simp [rightConjEquivalence_functor_obj]) fun _ _ _ ↦
    Subsingleton.elim _ _

/-- Conjugation by `g` followed by conjugation by `h` is conjugation by `g * h`, on levels and on
inclusions. -/
@[simp]
theorem rightConjEquivalence_functor_comp (g h : G) :
    (rightConjEquivalence g).functor ⋙ (rightConjEquivalence h).functor =
      (rightConjEquivalence (g * h)).functor :=
  CategoryTheory.Functor.ext (fun U ↦ by simp [rightConjEquivalence_functor_obj, smul_smul])
    fun _ _ _ ↦ Subsingleton.elim _ _

end ConjEquivalence

/-! ### Normal bases below a level -/

section NormalBasis

/-- **Open normal subgroups of a level are normalized by it.** Conjugation by an element of a
compact open subgroup `K₀` fixes the image in `G` of an open normal subgroup `W` of `K₀`. -/
theorem conj_smul_mapOpenSubgroup_eq_self [SeparatelyContinuousMul G] {K₀ : CompactOpenSubgroup G}
    (W : OpenNormalSubgroup K₀.toSubgroup) {k : G} (hk : k ∈ K₀) :
    ContinuousAut.conj k • K₀.mapOpenSubgroup W.toOpenSubgroup =
      K₀.mapOpenSubgroup W.toOpenSubgroup := by
  -- The image of `W` is normal in `K₀`, so `K₀` normalizes it.
  have hn : ((W.toSubgroup.map K₀.toSubgroup.subtype).subgroupOf K₀.toSubgroup).Normal := by
    rw [Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective K₀.toSubgroup.subtype_injective]
    exact W.isNormal'
  refine ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_of_mem_normalizer ?_
  rw [toSubgroup_mapOpenSubgroup]
  exact Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.map_subtype_le _) hk

/-- **Normal cores below a level.** Every open subgroup `W` contains a compact open subgroup of a
given compact open subgroup `K₀` which is normalized by `K₀`: the normal core in `K₀` of
`W ∩ K₀`. -/
theorem exists_le_conj_smul_eq [SeparatelyContinuousMul G] (K₀ : CompactOpenSubgroup G)
    (W : OpenSubgroup G) :
    ∃ N : CompactOpenSubgroup G, N.toOpenSubgroup ≤ W ∧ N ≤ K₀ ∧
      ∀ k ∈ K₀, ContinuousAut.conj k • N = N := by
  set K := K₀.toSubgroup
  -- An open normal subgroup of `K₀` inside the trace of `W` on `K₀` (its normal core).
  let W' : OpenSubgroup K := W.comap K.subtype continuous_subtypeVal
  obtain ⟨M, hMW, -⟩ := W'.exists_openNormalSubgroup_le
  refine ⟨K₀.mapOpenSubgroup M.toOpenSubgroup, ?_, K₀.mapOpenSubgroup_le _, fun k hk ↦
    conj_smul_mapOpenSubgroup_eq_self M hk⟩
  rw [← OpenSubgroup.toSubgroup_le, toSubgroup_mapOpenSubgroup]
  exact Subgroup.map_le_iff_le_comap.2 <|
    hMW.trans (OpenSubgroup.toSubgroup_comap W _ _).le

/-- **A descending normal basis below a level.** In a first countable nonarchimedean group, every
compact open subgroup `K₀` contains a descending sequence of compact open subgroups, each
normalized by `K₀`, which is a basis of neighbourhoods of the identity. -/
theorem exists_hasAntitoneBasis_conj_smul_eq [NonarchimedeanGroup G] [FirstCountableTopology G]
    (K₀ : CompactOpenSubgroup G) :
    ∃ U : ℕ → CompactOpenSubgroup G, (𝓝 (1 : G)).HasAntitoneBasis (fun r ↦ (U r : Set G)) ∧
      (∀ r, U r ≤ K₀) ∧ ∀ r, ∀ k ∈ K₀, ContinuousAut.conj k • U r = U r := by
  have hB : (𝓝 (1 : G)).HasBasis
      (fun N : CompactOpenSubgroup G ↦ N ≤ K₀ ∧ ∀ k ∈ K₀, ContinuousAut.conj k • N = N) (↑) := by
    refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨N, _, hNs⟩ ↦ mem_of_superset N.mem_nhds_one hNs⟩⟩
    obtain ⟨W, hWs⟩ := NonarchimedeanGroup.is_nonarchimedean s hs
    obtain ⟨N, hNW, hNK, hNc⟩ := K₀.exists_le_conj_smul_eq W
    exact ⟨N, ⟨hNK, hNc⟩, fun x hx ↦ hWs (hNW hx)⟩
  obtain ⟨U, hp, hU⟩ := hB.exists_antitone_subbasis
  exact ⟨U, hU, fun r ↦ (hp r).1, fun r ↦ (hp r).2⟩

end NormalBasis

end CompactOpenSubgroup

end TauCeti

namespace TopologicalSpace.CompactOpens

open TauCeti
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- For a compact open subgroup `K`, the set of the `h ∈ H` with `h⁻¹ g ∈ g K` is the trace of the
conjugate `g K g⁻¹` on `H`. -/
theorem subgroupInvTransporter_smul_toCompactOpens {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (g : G) :
    subgroupInvTransporter hH (g • K.toCompactOpens hK) g =
      ((ContinuousAut.conj g • (⟨K, hK⟩ : CompactOpenSubgroup G)).toOpenSubgroup.comap
        H.subtype continuous_subtypeVal).toCompactOpens
          (OpenSubgroup.isCompact_comap_subtype
          (ContinuousAut.conj g • (⟨K, hK⟩ : CompactOpenSubgroup G)).isCompact hH) :=
  CompactOpens.ext <| Set.ext fun h ↦ by
    simp only [SetLike.mem_coe, mem_subgroupInvTransporter_smul_toCompactOpens,
      OpenSubgroup.mem_toCompactOpens]
    -- `simp` and `rw` do not find the instance of `OpenSubgroup.mem_comap` here
    exact (CompactOpenSubgroup.mem_mk hK).symm.trans <|
      ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.symm.trans <|
        (CompactOpenSubgroup.mem_toOpenSubgroup _).symm.trans
          (OpenSubgroup.mem_comap (f := H.subtype) (hf := continuous_subtypeVal)).symm

end TopologicalSpace.CompactOpens
