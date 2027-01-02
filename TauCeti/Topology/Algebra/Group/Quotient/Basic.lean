/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Discrete
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Algebra.GroupAction.Minimal

/-!
# Quotients of topological groups by subgroups

Generic facts about quotients of groups equipped with a topology. The image of an open subgroup,
its restricted quotient map, and the isomorphisms of `W ⧸ V.subgroupOf W` with the image of `W` in
`G ⧸ V`, for `V` normal and either open or contained in `W`, need only
`[SeparatelyContinuousMul G]`. The open normal subgroup correspondence
holds for an arbitrary topology on `G`.
Multiplication on a normal quotient is jointly, respectively separately, continuous if it is so on
`G`. The third isomorphism theorem
holds for arbitrary quotient topologies, without continuity assumptions on the group operations.
The inverse-translation results additionally require `[DiscreteTopology (G ⧸ U)]`.
The preimage of a discrete subgroup of `G ⧸ N`, for a discrete normal subgroup `N`, is discrete when
`G` is a topological group. Neither compactness nor total disconnectedness is needed.

## Main definitions

* `TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom`: the continuous quotient homomorphism
  `G ⧸ V →ₜ* G ⧸ U` for normal subgroups `V ≤ U`.
* `Subgroup.quotientOpenSubgroup`: the image of an open subgroup of `G` in `G ⧸ N`, as an open
  subgroup.
* `Subgroup.quotientOpenSubgroupMap`: the quotient homomorphism restricted to an open subgroup.
* `Subgroup.quotientSubgroupOfEquivMap`: for an open normal subgroup `V`, the quotient
  `W ⧸ V.subgroupOf W` is isomorphic, as a topological group, to the image of `W` in `G ⧸ V`.
* `Subgroup.quotientSubgroupOfEquivMapOfLe`: the same isomorphism for a normal subgroup `V ≤ W` that
  need not be open.
* `Subgroup.quotientQuotientContinuousMulEquiv`: for normal subgroups `V ≤ W`, the third
  isomorphism theorem `(G ⧸ V) ⧸ W.map (mk' V) ≃ₜ* G ⧸ W`, with its additive version
  `AddSubgroup.quotientQuotientContinuousAddEquiv`.
* `Subgroup.quotientComapMk'ContinuousMulEquiv`: the same theorem for a normal subgroup `D` of
  `G ⧸ V`, `(G ⧸ V) ⧸ D ≃ₜ* G ⧸ D.comap (mk' V)`.
* `Subgroup.quotientContinuousMulEquivOfEq`: quotients by equal normal subgroups are isomorphic
  topological groups.
* `Subgroup.quotientHomeomorphOfEq`: quotients by equal subgroups, normal or not, are
  homeomorphic, with its additive version `AddSubgroup.quotientHomeomorphOfEq`.

## Main results

* `QuotientGroup.instContinuousMul`: jointly continuous multiplication descends to a normal
  quotient without requiring continuous inversion, with an additive counterpart.
* `QuotientGroup.instRegularSpace`: the coset space `G ⧸ K` of a topological group by any
  subgroup, normal or not, is regular, so it is `T3` when `K` is closed.
* `QuotientGroup.instContinuousConstSMulOpNormalizer`: right translation by an element of the
  normalizer of `K` is continuous on `G ⧸ K`.
* `QuotientGroup.continuous_map`, `QuotientAddGroup.continuous_map`: the homomorphism of quotients
  induced by a continuous homomorphism is continuous.
* `QuotientGroup.indiscreteTopology_of_dense`, `QuotientAddGroup.indiscreteTopology_of_dense`: the
  coset space by a dense subgroup is indiscrete.
* `QuotientGroup.instSeparatelyContinuousMul`: separately continuous multiplication descends to a
  normal quotient, with an additive counterpart.
* `Subgroup.continuous_smul_const`: translation of a fixed coset is continuous.
* `Subgroup.continuous_inv_smul_const`: inverse translation of a fixed coset is
  continuous when the quotient is discrete.
* `Subgroup.continuous_inv_smul`: inverse translation is jointly continuous when
  the quotient is discrete.
* `TauCeti.QuotientGroup.instDiscreteTopology`: the quotient of a discrete group by any subgroup is
  discrete.
* `Subgroup.discreteTopology_comap_mk'`, `Subgroup.instDiscreteTopologyComapMk'`: for a discrete
  normal subgroup `N`, the preimage in `G` of a discrete subgroup of `G ⧸ N` is discrete, and so is
  the preimage of a finite subgroup when `G` is Hausdorff.
* `TauCeti.QuotientGroup.continuous_mapOfLE`: the quotient homomorphism `G ⧸ V →* G ⧸ U` for normal
  subgroups `V ≤ U` is continuous.
* `TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom_mk`: the continuous quotient homomorphism
  sends the class of `g` modulo `V` to its class modulo `U`.
* `OpenSubgroup.isClopen_image_mk`: the image of an open subgroup of `G` under the
  quotient map `G → G ⧸ N` is clopen.
* `Subgroup.instFiniteIndexQuotientOpenSubgroup`, `Subgroup.instCompactSpaceQuotientOpenSubgroup`:
  the image in `G ⧸ N` of an open subgroup of finite index, respectively compact, has finite
  index, respectively is compact.
* `Subgroup.continuous_quotientSubgroupOfMulEquivMap`: for any topology on `G`, the algebraic
  isomorphism `W ⧸ V.subgroupOf W ≃* W.map (mk' V)` is continuous.
* `Subgroup.isInducing_quotientSubgroupOfMulEquivMap`: if `V ≤ W`, then this isomorphism is
  inducing.
* `Subgroup.coe_quotientSubgroupOfEquivMapOfLe_mk`,
  `Subgroup.quotientSubgroupOfEquivMapOfLe_symm_subgroupMap`: the values of
  `Subgroup.quotientSubgroupOfEquivMapOfLe` and of its inverse on the classes of `w : W`.
* `QuotientGroup.discreteTopology_ker_lift`: the kernel of the homomorphism `G ⧸ N → H` induced by
  `f : G → H` is discrete if `N` is open in the kernel of `f`.
* `Subgroup.comapMk'OpenNormalOrderIso`: open normal subgroups of `G ⧸ N` correspond
  to the open normal subgroups of `G` containing `N`.
* `Subgroup.compactSpace_quotient_map`: the image of a subgroup with compact coset space under a
  continuous surjective homomorphism has compact coset space.
* `Subgroup.continuous_quotientMapOfLE`: for subgroups `H ≤ K`, normal or not, the projection
  `G ⧸ H → G ⧸ K` is continuous.
* `Subgroup.compactSpace_quotient_of_le`: if `G ⧸ H` is compact and `H ≤ K`, then `G ⧸ K` is
  compact.
* `Subgroup.compactSpace_quotient_pi`: if every `G i ⧸ N i` is compact, then so is the quotient of
  `∀ i, G i` by the product subgroup.
* `Subgroup.compactSpace_quotient_prod`: if `G₁ ⧸ H₁` and `G₂ ⧸ H₂` are compact, then so is
  `(G₁ × G₂) ⧸ (H₁ × H₂)`.
-/

public section

namespace QuotientGroup

/-- The coset space of a connected topological space with a group structure is connected. -/
@[to_additive /-- The coset space of a connected topological space with an additive group
structure is connected. -/]
instance instConnectedSpace {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    (N : Subgroup G) : ConnectedSpace (G ⧸ N) :=
  inferInstanceAs (ConnectedSpace (Quotient _))

/-- A normal quotient inherits jointly continuous multiplication without requiring continuous
inversion. The proof is adapted from the multiplication component of Mathlib's
`QuotientGroup.instIsTopologicalGroup`. -/
@[to_additive /-- An additive quotient inherits jointly continuous addition without requiring
continuous negation. The proof is adapted from the addition component of Mathlib's
`QuotientAddGroup.instIsTopologicalAddGroup`. -/]
instance instContinuousMul {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (N : Subgroup G) [N.Normal] : ContinuousMul (G ⧸ N) where
  continuous_mul := by
    rw [← (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff]
    exact continuous_mk.comp continuous_mul

/-- A normal quotient inherits separately continuous multiplication. The priority is low so that
instance search first derives this from jointly continuous multiplication, when there is some, which
keeps the synthesised instances small for quotients of large products such as adele groups. -/
@[to_additive /-- An additive quotient inherits separately continuous addition. The priority is
low so that instance search first derives this from jointly continuous addition, when there is
some. -/]
instance (priority := low) instSeparatelyContinuousMul {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal] :
    SeparatelyContinuousMul (G ⧸ N) :=
  Topology.IsQuotientMap.separatelyContinuousMul (f := mk' N) (isQuotientMap_mk N)

open Topology in
/-- The coset space `G ⧸ K` of a topological group by any subgroup `K`, normal or not, is regular.
When `K` is closed, `G ⧸ K` is also `T1` (`QuotientGroup.instT1Space`), hence `T3`. -/
@[to_additive /-- The coset space `G ⧸ K` of an additive topological group by any subgroup `K`,
normal or not, is regular. When `K` is closed, `G ⧸ K` is also `T1`
(`QuotientAddGroup.instT1Space`), hence `T3`. -/]
instance instRegularSpace {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) : RegularSpace (G ⧸ K) := by
  -- For `x = [g]` and a neighbourhood `s` of `x`, choose a neighbourhood `V` of `1` with
  -- `[v⁻¹ * w * g] ∈ s` for `v, w ∈ V`. The image of `V * g` is a neighbourhood of `x`, and its
  -- closure lies in `s`: a point `[h]` of the closure has `[v * h] = [w * g]` for some `v, w ∈ V`,
  -- as the open projection maps `V * h` to a neighbourhood of `[h]`, so `[h] = [v⁻¹ * w * g]`.
  refine .of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective x
  have hπ (h : G) : IsOpenMap fun w : G ↦ ((w * h : G) : G ⧸ K) :=
    isOpenQuotientMap_mk.isOpenMap.comp (isOpenMap_mul_right h)
  have hP : (fun w : G ↦ ((w * g : G) : G ⧸ K)) ⁻¹' s ∈ 𝓝 (1 : G) :=
    (continuous_mk.comp (continuous_id.mul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hs)
  have hf : Filter.Tendsto (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 (1, 1)) (𝓝 1) :=
    (continuous_fst.inv.mul continuous_snd).tendsto' _ _ (by simp)
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (hf hP)
  refine ⟨closure ((fun w : G ↦ ((w * g : G) : G ⧸ K)) '' (U ∩ W)),
    Filter.mem_of_superset (by simpa using (hπ g).image_mem_nhds (Filter.inter_mem hU hW))
      subset_closure, isClosed_closure, fun y hy ↦ ?_⟩
  obtain ⟨h, rfl⟩ := mk_surjective y
  obtain ⟨-, ⟨v, hv, rfl⟩, w, hw, he⟩ := mem_closure_iff_nhds.1 hy _
    (by simpa using (hπ h).image_mem_nhds (Filter.inter_mem hU hW))
  have hmem : ((v⁻¹ * w * g : G) : G ⧸ K) ∈ s := hUW (Set.mk_mem_prod hv.1 hw.2)
  convert hmem using 1
  refine QuotientGroup.eq.2 ?_
  convert K.inv_mem (QuotientGroup.eq.1 he) using 1
  simp [mul_assoc]

/-- Right translation `[g] ↦ [g n]` by an element `n` of the normalizer of `K` is continuous on the
coset space `G ⧸ K`. With `Homeomorph.smul` it is a homeomorphism of `G ⧸ K`. -/
@[to_additive /-- Right translation `[g] ↦ [g + n]` by an element `n` of the normalizer of `K` is
continuous on the coset space `G ⧸ K`. With `Homeomorph.vadd` it is a homeomorphism of
`G ⧸ K`. -/]
instance instContinuousConstSMulOpNormalizer {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul Gᵐᵒᵖ G] (K : Subgroup G) :
    ContinuousConstSMul (Subgroup.normalizer (K : Set G)).op (G ⧸ K) where
  continuous_const_smul c :=
    isQuotientMap_mk K |>.continuous_iff.mpr <|
      continuous_mk.comp (continuous_const_smul (c : Gᵐᵒᵖ))

/-- The homomorphism `G ⧸ N →* H ⧸ M` of quotients induced by a continuous homomorphism
`f : G →* H` with `N ≤ M.comap f` is continuous for the quotient topologies. No continuity of the
group operations is needed. -/
@[to_additive /-- The additive homomorphism `G ⧸ N →+ H ⧸ M` of quotients induced by a continuous
additive homomorphism `f : G →+ H` with `N ≤ M.comap f` is continuous for the quotient topologies.
No continuity of the group operations is needed. -/]
theorem continuous_map {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (N : Subgroup G) [N.Normal] (M : Subgroup H) [M.Normal] (f : G →* H)
    (hf : Continuous f) (h : N ≤ M.comap f) : Continuous (map N M f h) :=
  (isQuotientMap_mk N).continuous_iff.2 <| by
    simpa only [Function.comp_def, map_mk] using continuous_mk.comp hf

/-- The coset space of a group with separately continuous multiplication by a dense subgroup,
normal or not, is indiscrete. -/
@[to_additive /-- The coset space of an additive group with separately continuous addition by a
dense subgroup, normal or not, is indiscrete. -/]
theorem indiscreteTopology_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {N : Subgroup G} (hN : Dense (N : Set G)) :
    IndiscreteTopology (G ⧸ N) := by
  have : MulAction.IsMinimal N.op G := by
    refine ⟨fun x ↦ ?_⟩
    have hr : DenseRange (x * ·) := (Equiv.mulLeft x).surjective.denseRange
    refine Dense.mono ?_ (hr.dense_image SeparatelyContinuousMul.continuous_const_mul hN)
    rintro _ ⟨g, hg, he⟩
    exact ⟨⟨MulOpposite.op g, hg⟩, he⟩
  exact TauCeti.indiscreteTopology_orbitRelQuotient_of_isMinimal N.op G

end QuotientGroup

namespace Subgroup

/-- **The image of a cocompact subgroup under a continuous surjective homomorphism is cocompact.**
A continuous surjective homomorphism `f : G →* H` induces a continuous surjection
`G ⧸ Γ → H ⧸ Γ.map f`, `[g] ↦ [f g]`, so if `G ⧸ Γ` is compact, then so is `H ⧸ Γ.map f`. -/
@[to_additive /-- **The image of a cocompact additive subgroup under a continuous surjective
homomorphism is cocompact.** A continuous surjective homomorphism `f : G →+ H` induces a continuous
surjection `G ⧸ Γ → H ⧸ Γ.map f`, so if `G ⧸ Γ` is compact, then so is `H ⧸ Γ.map f`. -/]
theorem compactSpace_quotient_map {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] {f : G →* H} (hf : Continuous f)
    (hs : Function.Surjective f) : CompactSpace (H ⧸ Γ.map f) := by
  have hrel : ∀ x y : G, QuotientGroup.leftRel Γ x y →
      QuotientGroup.leftRel (Γ.map f) (f x) (f y) := fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact ⟨_, h, by simp⟩
  have hsurj : Function.Surjective (Quotient.map' f hrel : G ⧸ Γ → H ⧸ Γ.map f) := by
    rintro ⟨h⟩
    obtain ⟨g, rfl⟩ := hs h
    exact ⟨Quotient.mk'' g, rfl⟩
  exact hsurj.compactSpace (hf.quotient_map' hrel)

/-- For subgroups `H ≤ K`, normal or not, the projection `G ⧸ H → G ⧸ K` is continuous for the
quotient topologies. -/
@[to_additive /-- For additive subgroups `H ≤ K` the projection `G ⧸ H → G ⧸ K` is continuous for
the quotient topologies. -/]
theorem continuous_quotientMapOfLE {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (h : H ≤ K) : Continuous (quotientMapOfLE h) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 QuotientGroup.continuous_mk

/-- Compactness of coset spaces passes to larger subgroups: if `G ⧸ H` is compact and `H ≤ K`,
then `G ⧸ K`, the image of `G ⧸ H` under the projection, is compact. -/
@[to_additive /-- Compactness of coset spaces passes to larger additive subgroups: if `G ⧸ H` is
compact and `H ≤ K`, then `G ⧸ K` is compact. -/]
theorem compactSpace_quotient_of_le {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (h : H ≤ K) [CompactSpace (G ⧸ H)] : CompactSpace (G ⧸ K) :=
  (quotientMapOfLE_surjective h).compactSpace (continuous_quotientMapOfLE h)

/-- **A product of cocompact subgroups is cocompact.** If every coset space `G i ⧸ N i` is
compact, then so is the coset space of `∀ i, G i` by the product subgroup `Subgroup.pi Set.univ N`,
a continuous image of the compact product `∀ i, G i ⧸ N i`. No finiteness of `ι` is needed. -/
@[to_additive /-- **A product of cocompact additive subgroups is cocompact.** If every coset space
`G i ⧸ N i` is compact, then so is the coset space of `∀ i, G i` by
`AddSubgroup.pi Set.univ N`. -/]
theorem compactSpace_quotient_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, SeparatelyContinuousMul (G i)] (N : ∀ i, Subgroup (G i))
    [∀ i, CompactSpace (G i ⧸ N i)] : CompactSpace ((∀ i, G i) ⧸ Subgroup.pi Set.univ N) := by
  -- The projection factors through `∀ i, G i ⧸ N i` by choosing representatives coordinatewise.
  let f : (∀ i, G i ⧸ N i) → (∀ i, G i) ⧸ Subgroup.pi Set.univ N :=
    fun q ↦ QuotientGroup.mk fun i ↦ (q i).out
  have hf : f ∘ Pi.map (fun i ↦ QuotientGroup.mk) = QuotientGroup.mk := by
    funext g
    refine QuotientGroup.eq.mpr fun i _ ↦ ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N i) (g i)
    simp [hh]
  have hp : IsOpenQuotientMap (Pi.map fun i ↦ (QuotientGroup.mk : G i → G i ⧸ N i)) :=
    .piMap fun _ ↦ QuotientGroup.isOpenQuotientMap_mk
  refine Function.Surjective.compactSpace (hp.continuous_comp_iff.mp
    (hf ▸ QuotientGroup.continuous_mk)) fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨_, congrFun hf g⟩

/-- The coset space of a product of two groups by a product of cocompact subgroups is compact, as a
continuous image of the product of the two coset spaces. -/
@[to_additive compactSpace_quotient_prod /-- The coset space of a product of two additive groups by
a product of cocompact additive subgroups is compact. -/]
instance compactSpace_quotient_prod {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [SeparatelyContinuousMul G₁] [Group G₂] [TopologicalSpace G₂] [SeparatelyContinuousMul G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) [CompactSpace (G₁ ⧸ H₁)] [CompactSpace (G₂ ⧸ H₂)] :
    CompactSpace ((G₁ × G₂) ⧸ H₁.prod H₂) := by
  refine (QuotientGroup.prodEquiv H₁ H₂).symm.surjective.compactSpace <|
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk)
      |>.continuous_comp_iff.1 <| QuotientGroup.continuous_mk.congr fun ⟨x, y⟩ ↦ ?_
  rw [Function.comp_apply, Equiv.eq_symm_apply, QuotientGroup.prodEquiv_apply]
  simp

/-- Quotients by equal subgroups, normal or not, are homeomorphic: `Subgroup.quotientEquivOfEq` is
a homeomorphism for the quotient topologies. -/
@[to_additive /-- Quotients by equal additive subgroups are homeomorphic:
`AddSubgroup.quotientEquivOfEq` is a homeomorphism for the quotient topologies. -/]
def quotientHomeomorphOfEq {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (h : H = K) : G ⧸ H ≃ₜ G ⧸ K where
  toEquiv := quotientEquivOfEq h
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 QuotientGroup.continuous_mk
  continuous_invFun :=
    (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 QuotientGroup.continuous_mk

/-- `Subgroup.quotientHomeomorphOfEq` sends the class of `g` to the class of `g`. -/
@[to_additive (attr := simp) /-- `AddSubgroup.quotientHomeomorphOfEq` sends the class of `g` to the
class of `g`. -/]
theorem quotientHomeomorphOfEq_mk {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (h : H = K) (g : G) : quotientHomeomorphOfEq h (g : G ⧸ H) = (g : G ⧸ K) :=
  (rfl)

/-- The inverse of `Subgroup.quotientHomeomorphOfEq` sends the class of `g` to the class of `g`. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.quotientHomeomorphOfEq` sends the
class of `g` to the class of `g`. -/]
theorem quotientHomeomorphOfEq_symm_mk {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (h : H = K) (g : G) :
    (quotientHomeomorphOfEq h).symm (g : G ⧸ K) = (g : G ⧸ H) :=
  (rfl)

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Translation of a fixed left coset is continuous under separate continuity of multiplication. -/
theorem continuous_smul_const (U : Subgroup G) (u : G ⧸ U) :
    Continuous (fun γ : G => γ • u) := by
  convert QuotientGroup.continuous_mk.comp (continuous_mul_const u.out) using 1
  ext γ
  exact (MulAction.Quotient.mk_smul_out U γ u).symm

/-- Inverse translation of a fixed coset is continuous when the coset quotient is discrete. -/
theorem continuous_inv_smul_const (U : Subgroup G) [DiscreteTopology (G ⧸ U)]
    (u : G ⧸ U) : Continuous (fun γ : G => γ⁻¹ • u) := by
  simpa only [MulAction.toPerm_symm_apply] using continuous_equiv_symm_apply
    (f := fun γ : G => (MulAction.toPerm γ : G ⧸ U ≃ G ⧸ U))
    (fun v => continuous_smul_const U v) u

/-- Inverse translation on a discrete coset quotient is jointly continuous. -/
theorem continuous_inv_smul (U : Subgroup G) [DiscreteTopology (G ⧸ U)] :
    Continuous (fun p : G × (G ⧸ U) => p.1⁻¹ • p.2) :=
  continuous_prod_of_discrete_right.mpr fun u => by
    simpa using continuous_inv_smul_const U u

end Subgroup

namespace TauCeti

namespace QuotientGroup

section Discrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The quotient of a discrete group by any subgroup is discrete. This is Mathlib's
`QuotientGroup.discreteTopology` read as an instance: in a discrete group every subgroup is open. -/
@[to_additive TauCeti.QuotientAddGroup.instDiscreteTopology /-- The quotient of a discrete
additive group by any additive subgroup is discrete. This is Mathlib's
`QuotientAddGroup.discreteTopology` read as an instance: in a discrete additive group every
additive subgroup is open. -/]
instance instDiscreteTopology (H : Subgroup G) : DiscreteTopology (G ⧸ H) :=
  haveI : ContinuousMul G := ⟨continuous_of_discreteTopology⟩
  QuotientGroup.discreteTopology (isOpen_discrete _)

end Discrete

section MapOfLE

variable {G : Type*} [Group G] [TopologicalSpace G] {U V : Subgroup G} [U.Normal] [V.Normal]

/-- The quotient homomorphism `G ⧸ V →* G ⧸ U` for normal subgroups `V ≤ U` is continuous for
the quotient topologies. No continuity of the group operations is needed. -/
theorem continuous_mapOfLE (hVU : V ≤ U) : Continuous (mapOfLE hVU) := by
  rw [mapOfLE_eq_map]
  exact _root_.QuotientGroup.continuous_map V U (.id G) continuous_id _

/-- The continuous quotient homomorphism `G ⧸ V →ₜ* G ⧸ U` for normal subgroups `V ≤ U`,
bundling `mapOfLE` with `continuous_mapOfLE`. No continuity of the group operations is needed. -/
def mapOfLEContinuousMonoidHom (hVU : V ≤ U) : G ⧸ V →ₜ* G ⧸ U :=
  { mapOfLE hVU with continuous_toFun := continuous_mapOfLE hVU }

/-- The continuous quotient homomorphism sends the class of `g` modulo `V` to its class
modulo `U`. -/
@[simp]
theorem mapOfLEContinuousMonoidHom_mk (hVU : V ≤ U) (g : G) :
    mapOfLEContinuousMonoidHom hVU (g : G ⧸ V) = (g : G ⧸ U) :=
  mapOfLE_mk hVU g

end MapOfLE

end QuotientGroup

end TauCeti

namespace OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {N : Subgroup G}

/-- The image of an open subgroup of `G` in the quotient by a subgroup `N` is
clopen under separate continuity of multiplication. -/
theorem isClopen_image_mk (U : OpenSubgroup G) :
    IsClopen ((QuotientGroup.mk : G → G ⧸ N) '' (U : Set G)) := by
  have h : (QuotientGroup.mk : G → G ⧸ N) '' (U : Set G) =
      (fun x : G ↦ ((x⁻¹ : G) : G ⧸ N)) '' ((1 * ·) '' (U : Set G)) := by
    rw [Set.image_image]
    ext q
    constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u⁻¹, inv_mem hu, by simp⟩
  rw [h]
  exact QuotientGroup.isClopen_image_mk_inv_mul_openSubgroup 1 U

end OpenSubgroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
  [N.Normal]

/-- The correspondence theorem for open normal subgroups: the open normal subgroups of
`G ⧸ N` correspond to the open normal subgroups of `G` containing `N`, for any topology on `G`. -/
def comapMk'OpenNormalOrderIso (N : Subgroup G) [N.Normal] :
    OpenNormalSubgroup (G ⧸ N) ≃o
      { U : OpenNormalSubgroup G // (N : Subgroup G) ≤ U.toSubgroup } :=
  -- `QuotientGroup.continuous_mk` is stated for `QuotientGroup.mk`, and binding it at the
  -- coerced type `⇑(QuotientGroup.mk' N)` keeps the `comap` terms below reducibly
  -- type-correct, so that `OpenNormalSubgroup.toSubgroup_comap` rewrites in them.
  have hmk : Continuous ⇑(QuotientGroup.mk' N) := QuotientGroup.continuous_mk
  { toFun U := ⟨OpenNormalSubgroup.comap U (QuotientGroup.mk' N) hmk,
      le_of_le_of_eq (QuotientGroup.le_comap_mk' N U.toSubgroup)
        (OpenNormalSubgroup.toSubgroup_comap U _ _).symm⟩
    invFun U :=
      { toOpenSubgroup :=
          ⟨Subgroup.map (QuotientGroup.mk' N) U.val.toSubgroup,
            (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.mp <| by
              have hopen : IsOpen ((U.val.toSubgroup.map (QuotientGroup.mk' N)).comap
                  (QuotientGroup.mk' N) : Set G) := by
                rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr U.property]
                exact U.val.toOpenSubgroup.isOpen'
              simpa only [Subgroup.coe_comap, QuotientGroup.coe_mk', Set.preimage,
                Subgroup.mem_carrier, SetLike.mem_coe] using hopen⟩
        isNormal' :=
          Subgroup.Normal.map inferInstance (QuotientGroup.mk' N)
            (QuotientGroup.mk'_surjective N) }
    left_inv U := OpenNormalSubgroup.toSubgroup_injective <|
      (congrArg (Subgroup.map (QuotientGroup.mk' N))
          (OpenNormalSubgroup.toSubgroup_comap U _ _)).trans
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) _)
    right_inv U := Subtype.ext <| OpenNormalSubgroup.toSubgroup_injective <|
      (OpenNormalSubgroup.toSubgroup_comap _ _ _).trans <|
        (QuotientGroup.comap_map_mk' N U.val.toSubgroup).trans (sup_eq_right.mpr U.property)
    map_rel_iff' {U V} := by
      simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, IsMemLE.le_iff_mem_imp_mem,
        OpenNormalSubgroup.mem_comap]
      refine ⟨fun h x hx => ?_, fun h _ hg => h hg⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact h hx }

end Subgroup

namespace OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
  [N.Normal]

/-- The open normal subgroup correspondence takes the preimage under the quotient map. -/
@[simp]
theorem comapMk'OpenNormalOrderIso_apply_toSubgroup (U : OpenNormalSubgroup (G ⧸ N)) :
    (Subgroup.comapMk'OpenNormalOrderIso N U : OpenNormalSubgroup G).toSubgroup =
      Subgroup.comap (QuotientGroup.mk' N) U.toSubgroup :=
  OpenNormalSubgroup.toSubgroup_comap U _ _

/-- The inverse open normal subgroup correspondence takes the image under the quotient map. -/
@[simp]
theorem comapMk'OpenNormalOrderIso_symm_apply_toSubgroup
    (U : { V : OpenNormalSubgroup G // (N : Subgroup G) ≤ V.toSubgroup }) :
    ((Subgroup.comapMk'OpenNormalOrderIso N).symm U : OpenNormalSubgroup (G ⧸ N)).toSubgroup =
      Subgroup.map (QuotientGroup.mk' N) U.val.toSubgroup :=
  (rfl)

end OpenNormalSubgroup

namespace Subgroup

section OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] (N : Subgroup G)
  [N.Normal]

/-- The image of an open subgroup `U` in `G / N`, as an open subgroup. -/
def quotientOpenSubgroup (U : OpenSubgroup G) : OpenSubgroup (G ⧸ N) where
  toSubgroup := U.toSubgroup.map (QuotientGroup.mk' N)
  isOpen' := QuotientGroup.isOpenMap_coe _ U.isOpen'

/-- The subgroup underlying `quotientOpenSubgroup` is the image subgroup. -/
@[simp]
theorem toSubgroup_quotientOpenSubgroup (U : OpenSubgroup G) :
    (quotientOpenSubgroup N U).toSubgroup = U.toSubgroup.map (QuotientGroup.mk' N) :=
  (rfl)

/-- Membership in `U / N` pulls back to membership in `U` when `N ≤ U`. -/
@[simp]
theorem mem_quotientOpenSubgroup_mk_iff (U : OpenSubgroup G) (hNU : N ≤ U) (g : G) :
    (g : G ⧸ N) ∈ quotientOpenSubgroup N U ↔ g ∈ U := by
  -- `QuotientGroup.mk'_apply` rewrites the coercion `(g : G ⧸ N)` as an application of the
  -- homomorphism `QuotientGroup.mk' N`, which is the shape `Subgroup.mem_comap` matches.
  rw [← OpenSubgroup.mem_toSubgroup, toSubgroup_quotientOpenSubgroup, ← QuotientGroup.mk'_apply,
    ← Subgroup.mem_comap, QuotientGroup.comap_map_mk', sup_eq_right.mpr hNU,
    OpenSubgroup.mem_toSubgroup]

/-- The quotient homomorphism restricted from `U` to its image in `G / N`. -/
def quotientOpenSubgroupMap (U : OpenSubgroup G) :
    U.toSubgroup →* (quotientOpenSubgroup N U).toSubgroup :=
  (QuotientGroup.mk' N).subgroupMap U.toSubgroup

/-- The restricted quotient homomorphism has the expected value in `G / N`. -/
@[simp]
theorem coe_quotientOpenSubgroupMap (U : OpenSubgroup G) (u : U.toSubgroup) :
    ((quotientOpenSubgroupMap N U u : (quotientOpenSubgroup N U).toSubgroup) : G ⧸ N) =
      (u : G) :=
  (rfl)

/-- The restricted quotient homomorphism is continuous. -/
theorem continuous_quotientOpenSubgroupMap (U : OpenSubgroup G) :
    Continuous (quotientOpenSubgroupMap N U) :=
  continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp continuous_subtypeVal)

/-- The image in `G / N` of an open subgroup of finite index has finite index. -/
instance instFiniteIndexQuotientOpenSubgroup (U : OpenSubgroup G) [U.toSubgroup.FiniteIndex] :
    (quotientOpenSubgroup N U).toSubgroup.FiniteIndex :=
  FiniteIndex.map_of_surjective U.toSubgroup (QuotientGroup.mk'_surjective N)

/-- The image in `G / N` of a compact open subgroup is compact. -/
instance instCompactSpaceQuotientOpenSubgroup (U : OpenSubgroup G) [CompactSpace U.toSubgroup] :
    CompactSpace (quotientOpenSubgroup N U).toSubgroup :=
  ((QuotientGroup.mk' N).subgroupMap_surjective U.toSubgroup).compactSpace
    (continuous_quotientOpenSubgroupMap N U)

end OpenSubgroup

section SubgroupOf

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The isomorphism `W ⧸ V.subgroupOf W ≃* W.map (mk' V)` is continuous for the quotient topology
on the source and the subspace topology on the target. -/
theorem continuous_quotientSubgroupOfMulEquivMap (V W : Subgroup G) [V.Normal] :
    Continuous (quotientSubgroupOfMulEquivMap V W) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| continuous_induced_rng.2 <|
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).congr fun w ↦
      (coe_quotientSubgroupOfMulEquivMap_mk V W w).symm

variable [SeparatelyContinuousMul G]

/-- For an open normal subgroup `V` and any subgroup `W` of `G`, the quotient `W ⧸ V.subgroupOf W`
is isomorphic, as a topological group, to the image `W.map (mk' V)` of `W` in `G ⧸ V`. This is
Noether's first isomorphism theorem for the composite `W → G → G ⧸ V`, whose kernel is
`V.subgroupOf W`; both groups are discrete because `V` is open. -/
noncomputable def quotientSubgroupOfEquivMap (V W : Subgroup G) [V.Normal]
    (hV : IsOpen (V : Set G)) : W ⧸ V.subgroupOf W ≃ₜ* W.map (QuotientGroup.mk' V) :=
  haveI : SeparatelyContinuousMul W := separatelyContinuousMul_induced W.subtype
  haveI : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hV
  haveI : DiscreteTopology (W ⧸ V.subgroupOf W) :=
    QuotientGroup.discreteTopology (W.subgroupOf_isOpen V hV)
  { quotientSubgroupOfMulEquivMap V W with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- `quotientSubgroupOfEquivMap` sends the class of `w : W` to the class of `w` in `G ⧸ V`. -/
@[simp]
theorem coe_quotientSubgroupOfEquivMap_mk (V W : Subgroup G) [V.Normal]
    (hV : IsOpen (V : Set G)) (w : W) :
    ((quotientSubgroupOfEquivMap V W hV (w : W ⧸ V.subgroupOf W) : W.map (QuotientGroup.mk' V)) :
      G ⧸ V) = ((w : G) : G ⧸ V) :=
  coe_quotientSubgroupOfMulEquivMap_mk V W w

/-- For a normal subgroup `V ≤ W`, the isomorphism `W ⧸ V.subgroupOf W ≃* W.map (mk' V)` is
inducing: the quotient topology on `W ⧸ V.subgroupOf W` is the subspace topology from `G ⧸ V`. This
holds because `W` is saturated for the open quotient map `G → G ⧸ V`. -/
theorem isInducing_quotientSubgroupOfMulEquivMap {V W : Subgroup G} [V.Normal] (hVW : V ≤ W) :
    Topology.IsInducing (quotientSubgroupOfMulEquivMap V W) := by
  refine Topology.IsInducing.subtypeVal.of_comp_iff.1
    (isEmbedding_of_isOpenQuotientMap_of_isInducing (Subtype.val : W → G)
      (Subtype.val ∘ quotientSubgroupOfMulEquivMap V W) QuotientGroup.mk QuotientGroup.mk
      (funext (coe_quotientSubgroupOfMulEquivMap_mk V W)) Topology.IsInducing.subtypeVal
      (QuotientGroup.isQuotientMap_mk _) QuotientGroup.isOpenQuotientMap_mk
      (Subtype.val_injective.comp (quotientSubgroupOfMulEquivMap V W).injective) ?_).isInducing
  rintro g ⟨_, ⟨w, rfl⟩, h⟩
  exact ⟨⟨g, (W.mul_mem_cancel_left (W.inv_mem w.property)).1 (hVW (QuotientGroup.eq.1 h))⟩, rfl⟩

/-- For a normal subgroup `V` of `G` and a subgroup `W` that contains `V`, the quotient
`W ⧸ V.subgroupOf W` is isomorphic, as a topological group, to the image `W.map (mk' V)` of `W` in
`G ⧸ V`. Neither `V` nor `W` needs to be open, closed or compact. The underlying isomorphism is
`Subgroup.quotientSubgroupOfMulEquivMap`. -/
noncomputable def quotientSubgroupOfEquivMapOfLe {V W : Subgroup G} [V.Normal] (hVW : V ≤ W) :
    W ⧸ V.subgroupOf W ≃ₜ* W.map (QuotientGroup.mk' V) :=
  { quotientSubgroupOfMulEquivMap V W with
    continuous_toFun := continuous_quotientSubgroupOfMulEquivMap V W
    continuous_invFun := ((quotientSubgroupOfMulEquivMap V W).toEquiv.toHomeomorphOfIsInducing
      (isInducing_quotientSubgroupOfMulEquivMap hVW)).symm.continuous }

/-- `quotientSubgroupOfEquivMapOfLe` sends the class of `w : W` to the class of `w` in `G ⧸ V`. -/
@[simp]
theorem coe_quotientSubgroupOfEquivMapOfLe_mk {V W : Subgroup G} [V.Normal] (hVW : V ≤ W) (w : W) :
    (quotientSubgroupOfEquivMapOfLe hVW (w : W ⧸ V.subgroupOf W) : G ⧸ V) = ((w : G) : G ⧸ V) :=
  coe_quotientSubgroupOfMulEquivMap_mk V W w

/-- The inverse of `quotientSubgroupOfEquivMapOfLe` sends the class of `w : W` in the image of `W`
in `G ⧸ V` to the class of `w` in `W ⧸ V.subgroupOf W`. -/
@[simp]
theorem quotientSubgroupOfEquivMapOfLe_symm_subgroupMap {V W : Subgroup G} [V.Normal] (hVW : V ≤ W)
    (w : W) :
    (quotientSubgroupOfEquivMapOfLe hVW).symm ((QuotientGroup.mk' V).subgroupMap W w) =
      (w : W ⧸ V.subgroupOf W) :=
  (quotientSubgroupOfEquivMapOfLe hVW).symm_apply_eq.2 <| Subtype.ext <| by
    rw [MonoidHom.subgroupMap_apply_coe, coe_quotientSubgroupOfEquivMapOfLe_mk,
      QuotientGroup.mk'_apply]

/-- If the normal subgroup `N` is open in the kernel of `f : G → H`, then the kernel of the induced
homomorphism `G ⧸ N → H` is discrete. -/
theorem _root_.QuotientGroup.discreteTopology_ker_lift {H : Type*} [Group H] {f : G →* H}
    {N : Subgroup G} [N.Normal] (hN : N ≤ f.ker) (h : IsOpen (N.subgroupOf f.ker : Set f.ker)) :
    DiscreteTopology (QuotientGroup.lift N f hN).ker := by
  have : SeparatelyContinuousMul f.ker := separatelyContinuousMul_induced f.ker.subtype
  have := QuotientGroup.discreteTopology h
  rw [QuotientGroup.ker_lift]
  exact (quotientSubgroupOfEquivMapOfLe hN).toHomeomorph.discreteTopology

end SubgroupOf

section ThirdIso

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Noether's third isomorphism theorem is a topological isomorphism for the quotient topologies.
No openness of the normal subgroups or continuity of the group operations is required. -/
@[to_additive /-- Noether's third isomorphism theorem is a topological isomorphism for the quotient
topologies. No openness of the subgroups or continuity of the group operations is required. -/]
noncomputable def quotientQuotientContinuousMulEquiv (V W : Subgroup G) [V.Normal] [W.Normal]
    (hVW : V ≤ W) :
    (G ⧸ V) ⧸ W.map (QuotientGroup.mk' V) ≃ₜ* G ⧸ W :=
  { QuotientGroup.quotientQuotientEquivQuotient V W hVW with
    continuous_toFun :=
      ((QuotientGroup.isQuotientMap_mk (W.map (QuotientGroup.mk' V))).comp
        (QuotientGroup.isQuotientMap_mk V)).continuous_iff.mpr <| by
          exact QuotientGroup.continuous_mk.congr fun g ↦
            (QuotientGroup.quotientQuotientEquivQuotient_apply_mk V W hVW g).symm
    continuous_invFun := (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr <| by
      exact (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk).congr fun g ↦
        (QuotientGroup.quotientQuotientEquivQuotient_symm_mk V W hVW g).symm }

/-- `quotientQuotientContinuousMulEquiv` sends the class of the class of `g` to the class of
`g`. -/
@[to_additive (attr := simp) /-- `quotientQuotientContinuousAddEquiv` sends the class of the class
of `g` to the class of `g`. -/]
theorem quotientQuotientContinuousMulEquiv_mk (V W : Subgroup G) [V.Normal] [W.Normal]
    (hVW : V ≤ W) (g : G) :
    quotientQuotientContinuousMulEquiv V W hVW
        ((g : G ⧸ V) : (G ⧸ V) ⧸ W.map (QuotientGroup.mk' V)) = (g : G ⧸ W) :=
  QuotientGroup.quotientQuotientEquivQuotient_apply_mk V W hVW g

/-- Quotients by equal normal subgroups are isomorphic as topological groups:
`QuotientGroup.quotientMulEquivOfEq` is a homeomorphism. -/
@[to_additive /-- Quotients by equal subgroups are isomorphic as topological additive groups:
`QuotientAddGroup.quotientAddEquivOfEq` is a homeomorphism. -/]
def quotientContinuousMulEquivOfEq {V W : Subgroup G} [V.Normal] [W.Normal] (h : V = W) :
    G ⧸ V ≃ₜ* G ⧸ W :=
  { QuotientGroup.quotientMulEquivOfEq h with
    continuous_toFun := (QuotientGroup.isQuotientMap_mk V).continuous_iff.mpr <|
      QuotientGroup.continuous_mk.congr fun g ↦ (QuotientGroup.quotientMulEquivOfEq_mk h g).symm
    continuous_invFun := (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr <|
      QuotientGroup.continuous_mk.congr fun g ↦
        (QuotientGroup.quotientMulEquivOfEq_mk h.symm g).symm }

/-- `quotientContinuousMulEquivOfEq` sends the class of `g` to the class of `g`. -/
@[to_additive (attr := simp) /-- `quotientContinuousAddEquivOfEq` sends the class of `g` to the
class of `g`. -/]
theorem quotientContinuousMulEquivOfEq_mk {V W : Subgroup G} [V.Normal] [W.Normal] (h : V = W)
    (g : G) : quotientContinuousMulEquivOfEq h (g : G ⧸ V) = (g : G ⧸ W) :=
  (rfl)

/-- The third isomorphism theorem for a subgroup `D` of `G ⧸ V`: the quotient `(G ⧸ V) ⧸ D` is
isomorphic, as a topological group, to the quotient of `G` by the preimage of `D`. -/
@[to_additive /-- The third isomorphism theorem for a subgroup `D` of `G ⧸ V`: the quotient
`(G ⧸ V) ⧸ D` is isomorphic, as a topological additive group, to the quotient of `G` by the
preimage of `D`. -/]
noncomputable def quotientComapMk'ContinuousMulEquiv (V : Subgroup G) [V.Normal]
    (D : Subgroup (G ⧸ V)) [D.Normal] : (G ⧸ V) ⧸ D ≃ₜ* G ⧸ D.comap (QuotientGroup.mk' V) :=
  (quotientContinuousMulEquivOfEq
      (D.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective V)).symm).trans
    (quotientQuotientContinuousMulEquiv V _ (QuotientGroup.le_comap_mk' V D))

/-- `quotientComapMk'ContinuousMulEquiv` sends the class of the class of `g` to the class of
`g`. -/
@[to_additive (attr := simp) /-- `quotientComapMk'ContinuousAddEquiv` sends the class of the class
of `g` to the class of `g`. -/]
theorem quotientComapMk'ContinuousMulEquiv_mk (V : Subgroup G) [V.Normal]
    (D : Subgroup (G ⧸ V)) [D.Normal] (g : G) :
    quotientComapMk'ContinuousMulEquiv V D ((g : G ⧸ V) : (G ⧸ V) ⧸ D) =
      (g : G ⧸ D.comap (QuotientGroup.mk' V)) := by
  simp [quotientComapMk'ContinuousMulEquiv]

/-- The inverse of `quotientComapMk'ContinuousMulEquiv` sends the class of `g` to the class of the
class of `g`. -/
@[to_additive (attr := simp) /-- The inverse of `quotientComapMk'ContinuousAddEquiv` sends the
class of `g` to the class of the class of `g`. -/]
theorem quotientComapMk'ContinuousMulEquiv_symm_mk (V : Subgroup G) [V.Normal]
    (D : Subgroup (G ⧸ V)) [D.Normal] (g : G) :
    (quotientComapMk'ContinuousMulEquiv V D).symm (g : G ⧸ D.comap (QuotientGroup.mk' V)) =
      ((g : G ⧸ V) : (G ⧸ V) ⧸ D) :=
  (quotientComapMk'ContinuousMulEquiv V D).symm_apply_eq.mpr
    (quotientComapMk'ContinuousMulEquiv_mk V D g).symm

end ThirdIso

section DiscreteComap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `N` be a discrete normal subgroup of a topological group `G`. The preimage in `G` of a
discrete subgroup `D` of `G ⧸ N` is discrete. -/
@[to_additive /-- Let `N` be a discrete subgroup of a topological additive group `G`. The preimage
in `G` of a discrete subgroup `D` of `G ⧸ N` is discrete. -/]
theorem discreteTopology_comap_mk' (N : Subgroup G) [N.Normal] [DiscreteTopology N]
    (D : Subgroup (G ⧸ N)) [DiscreteTopology D] :
    DiscreteTopology (D.comap (QuotientGroup.mk' N)) := by
  -- A neighbourhood `U` of `1` meeting `N` only in `1`, intersected with the preimage of a
  -- neighbourhood `W` of `1` meeting `D` only in `1`, meets the preimage of `D` only in `1`.
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.1
    (discreteTopology_iff_isOpen_singleton_one.1 ‹DiscreteTopology N›)
  obtain ⟨W, hW, hWD⟩ := isOpen_induced_iff.1
    (discreteTopology_iff_isOpen_singleton_one.1 ‹DiscreteTopology D›)
  have hU1 : (1 : G) ∈ U := Set.ext_iff.1 hUN (1 : N) |>.2 rfl
  have hW1 : (1 : G ⧸ N) ∈ W := Set.ext_iff.1 hWD (1 : D) |>.2 rfl
  refine discreteTopology_of_isOpen_singleton_one <| isOpen_induced_iff.2
    ⟨U ∩ QuotientGroup.mk ⁻¹' W, hU.inter (hW.preimage QuotientGroup.continuous_mk), ?_⟩
  ext ⟨g, hg⟩
  refine ⟨fun ⟨hgU, hgW⟩ ↦ ?_, fun h ↦ ?_⟩
  · -- The class of `g` is a point of `D` in `W`, hence `1`; so `g` is a point of `N` in `U`.
    have hgN : g ∈ N := (QuotientGroup.eq_one_iff g).1 <|
      congrArg Subtype.val (Set.ext_iff.1 hWD ⟨(g : G ⧸ N), hg⟩ |>.1 hgW)
    have h1 : (⟨g, hgN⟩ : N) = 1 := Set.ext_iff.1 hUN ⟨g, hgN⟩ |>.1 hgU
    have h2 : g = 1 := congrArg Subtype.val h1
    exact Set.mem_singleton_iff.2 (Subtype.ext h2)
  · obtain rfl : g = 1 := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
    exact ⟨hU1, by simpa using hW1⟩

/-- Let `N` be a discrete normal subgroup of a Hausdorff topological group `G`. The preimage in `G`
of a finite subgroup of `G ⧸ N` is discrete. -/
@[to_additive /-- Let `N` be a discrete subgroup of a Hausdorff topological additive group `G`. The
preimage in `G` of a finite subgroup of `G ⧸ N` is discrete. -/]
instance instDiscreteTopologyComapMk' [T2Space G] (N : Subgroup G) [N.Normal] [DiscreteTopology N]
    (D : Subgroup (G ⧸ N)) [Finite D] : DiscreteTopology (D.comap (QuotientGroup.mk' N)) :=
  discreteTopology_comap_mk' N D

end DiscreteComap

end Subgroup
