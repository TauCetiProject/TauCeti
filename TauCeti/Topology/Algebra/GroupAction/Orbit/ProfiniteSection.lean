/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Order.Disjointed
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Group.Action.Pointwise.Set
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Continuous sections for free actions of profinite groups

Let a profinite group `G` act continuously and freely on a profinite space `S`. This module shows
that the orbit map `S → S / G` has a continuous section. By `ContinuousMap.smulSectionHomeomorph`,
`S` is then equivariantly homeomorphic to `G × (S / G)`. This is used to evaluate sheaves on
profinite `G`-sets on free ones.

## Main results

* `OpenSubgroup.exists_continuous_mulActionHom`: if an open subgroup `N` of a compact group
  contains all stabilizers of an action on a profinite space `S`, then there is a continuous
  equivariant map `S → G ⧸ N`.
* `TauCeti.MulAction.exists_isClosed_forall_existsUnique_smul_mem`: a free action of a profinite
  group on a profinite space has a closed set that meets every orbit in exactly one point.
* `TauCeti.MulAction.exists_continuous_section_orbitRel_quotient`: the continuous section of the
  orbit map of a free action of a profinite group on a profinite space.
* `MulActionHom.exists_continuous_comp_eq`: let a compact group act continuously and freely on a
  profinite space `S` and continuously on a space `A`. If an equivariant map from `S` has a
  continuous lift along an equivariant map from `A`, then it has a continuous equivariant lift.
* `MulActionHom.exists_continuous_comp_eq_id`: under the same hypotheses, an equivariant map
  `A → S` with a continuous section has a continuous equivariant section.

## Implementation notes

Zorn's lemma gives a minimal pair of a closed subgroup and a closed set that meets every orbit of
`G` in one orbit of the subgroup. An open normal subgroup shows that the subgroup of a minimal pair
is trivial: an equivariant map to a finite coset space cuts the closed set down along a clopen
condition. The resulting closed fundamental domain is homeomorphic to the quotient.

For a closed subgroup of a profinite group that acts on the group by translation, this is the closed
transversal `Subgroup.exists_isClosed_isComplement_left`, which is deduced from the general case in
`TauCeti.Topology.Algebra.Group.Profinite.Section`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Lemma 5.6.5.
-/

public section

open MulAction Set Topology
open scoped Pointwise

variable {G S : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace S] [MulAction G S]

namespace OpenSubgroup

variable [CompactSpace G] [ContinuousSMul G S] [CompactSpace S] [T2Space S]
  [TotallyDisconnectedSpace S]

/-- Let a compact group `G` act continuously on a profinite space `S`, and let `N` be an open
subgroup of `G` that contains the stabilizer of every point. Then there is a continuous
`G`-equivariant map from `S` to the finite coset space `G ⧸ N`. -/
theorem exists_continuous_mulActionHom (N : OpenSubgroup G) (hN : ∀ x : S, stabilizer G x ≤ N) :
    ∃ f : S →[G] G ⧸ (N : Subgroup G), Continuous f := by
  have : ProperSMul G S := TauCeti.properSMul_of_compactSpace G S
  choose U hU hxU hUN using fun x =>
    ProperSMul.exists_isClopen_subset_of_mem_nhdsSet_stabilizer (N.isOpen.mem_nhdsSet.mpr (hN x))
  have hsat : ∀ x, IsClopen ((univ : Set G) • U x) := fun x =>
    ⟨(isCompact_univ.smul_set (hU x).isClosed.isCompact).isClosed, (hU x).isOpen.smul_left⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (univ : Set G) • U x)
    (fun x => (hsat x).isOpen)
    fun x _ => mem_iUnion.mpr ⟨x, 1, mem_univ _, x, hxU x, one_smul G x⟩
  -- make the finitely many saturated clopen sets disjoint
  let V : Fin t.card → Set S := fun i => (univ : Set G) • U (t.equivFin.symm i)
  let W := disjointed V
  have hWclopen : ∀ i, IsClopen (W i) := fun i => by
    simp only [W, disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hsat _).diff (isClopen_biUnion_finset fun j _ => hsat _)
  have hWinv : ∀ i (a : G) (y : S), a • y ∈ W i ↔ y ∈ W i := fun i a y => by
    simp only [W, V, disjointed_apply, Finset.sup_set_eq_biUnion, mem_sdiff, mem_iUnion₂,
      smul_mem_univ_smul_iff]
  have hWcover : ∀ y, ∃ i, y ∈ W i := fun y => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    rw [← mem_iUnion, iUnion_disjointed]
    exact mem_iUnion.mpr ⟨t.equivFin ⟨x, hx⟩, by simpa only [V, Equiv.symm_apply_apply] using hxy⟩
  choose i hi using hWcover
  have hg : ∀ y, ∃ g : G, y ∈ g • U (t.equivFin.symm (i y)) := fun y => by
    obtain ⟨g, -, u, hu, hgu⟩ := disjointed_subset V _ (hi y)
    exact ⟨g, u, hu, hgu⟩
  choose g hg using hg
  -- the coset of `g y` can be read off from any translate that contains `y`
  have key : ∀ y j (a : G), y ∈ W j → y ∈ a • U (t.equivFin.symm j) →
      (g y : G ⧸ (N : Subgroup G)) = a := by
    intro y j a hyj hya
    obtain rfl : i y = j := by
      by_contra hne
      exact disjoint_left.mp (disjoint_disjointed V hne) (hi y) hyj
    refine QuotientGroup.eq.mpr (hUN _ ⟨(g y)⁻¹ • y, ?_, mem_smul_set_iff_inv_smul_mem.mp (hg y)⟩)
    rw [mul_smul]
    exact smul_mem_smul_set hya
  refine ⟨⟨fun y => g y, fun a y => ?_⟩, IsLocallyConstant.continuous ?_⟩
  · exact key (a • y) (i y) (a * g y) ((hWinv _ a y).mpr (hi y))
      (by rw [mul_smul]; exact smul_mem_smul_set (hg y))
  · exact (IsLocallyConstant.iff_exists_open _).mpr fun y =>
      ⟨W (i y) ∩ g y • U (t.equivFin.symm (i y)), (hWclopen _).isOpen.inter ((hU _).isOpen.smul _),
        ⟨hi y, hg y⟩, fun z hz => key z _ _ hz.1 hz.2⟩

end OpenSubgroup

namespace TauCeti.MulAction

/-- A closed subgroup `K` and a closed `K`-invariant set `C` that meets every `G`-orbit in exactly
one `K`-orbit. -/
private structure IsOrbitSelection (K : Subgroup G) (C : Set S) : Prop where
  isClosed_subgroup : IsClosed (K : Set G)
  isClosed : IsClosed C
  smul_mem : ∀ k ∈ K, ∀ x ∈ C, k • x ∈ C
  exists_smul_mem : ∀ x : S, ∃ g : G, g • x ∈ C
  mem_of_smul_mem : ∀ x ∈ C, ∀ g : G, g • x ∈ C → g ∈ K

/-- The componentwise intersection of a chain of orbit selections is an orbit selection. -/
private theorem isOrbitSelection_sInf [CompactSpace G] [ContinuousSMul G S]
    {c : Set (Subgroup G × Set S)} (hc : ∀ p ∈ c, IsOrbitSelection p.1 p.2)
    (hchain : IsChain (· ≤ ·) c) :
    IsOrbitSelection (sInf (Prod.fst '' c)) (⋂ p ∈ c, p.2) where
  isClosed_subgroup := by
    rw [Subgroup.coe_sInf, biInter_image]
    exact isClosed_biInter fun p hp => (hc p hp).isClosed_subgroup
  isClosed := isClosed_biInter fun p hp => (hc p hp).isClosed
  smul_mem k hk x hx := mem_iInter₂.mpr fun p hp =>
    (hc p hp).smul_mem k (Subgroup.mem_sInf.mp hk _ (mem_image_of_mem _ hp)) x
      (mem_iInter₂.mp hx p hp)
  exists_smul_mem x := by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, by simp⟩
    have : Nonempty c := hne.to_subtype
    have hcl : ∀ p : c, IsClosed {g : G | g • x ∈ p.val.2} := fun p =>
      (hc p p.property).isClosed.preimage (continuous_id.smul continuous_const)
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun p : c => {g : G | g • x ∈ p.val.2})
      (fun p q => (hchain.total p.property q.property).elim
        (fun h => ⟨p, subset_rfl, fun _ hg => h.2 hg⟩)
        fun h => ⟨q, fun _ hg => h.2 hg, subset_rfl⟩)
      (fun p => (hc p p.property).exists_smul_mem x) (fun p => (hcl p).isCompact) hcl
    exact ⟨g, mem_iInter₂.mpr fun p hp => mem_iInter.mp hg ⟨p, hp⟩⟩
  mem_of_smul_mem x hx g hgx := by
    refine Subgroup.mem_sInf.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hc p hp).mem_of_smul_mem x (mem_iInter₂.mp hx p hp) g (mem_iInter₂.mp hgx p hp)

variable (G S) in
/-- By Zorn's lemma, there is a minimal orbit selection. -/
private theorem exists_minimal_isOrbitSelection [CompactSpace G] [ContinuousSMul G S] :
    ∃ p : Subgroup G × Set S, Minimal (fun p => IsOrbitSelection p.1 p.2) p :=
  zorn_le₀ (α := (Subgroup G × Set S)ᵒᵈ) {p | IsOrbitSelection p.1 p.2} fun c hcs hc =>
    ⟨(sInf (Prod.fst '' c), ⋂ p ∈ c, p.2), isOrbitSelection_sInf (fun _ hp => hcs hp) hc.symm,
      fun _ hp => ⟨sInf_le (mem_image_of_mem _ hp), biInter_subset_of_mem hp⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [ContinuousSMul G S]
  [IsCancelSMul G S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]

/-- An orbit selection for a free action can be shrunk so that its subgroup avoids a given element
`h ≠ 1`. -/
private theorem IsOrbitSelection.exists_le_notMem {K : Subgroup G} {C : Set S}
    (hKC : IsOrbitSelection K C) {h : G} (hh : h ≠ 1) :
    ∃ p : Subgroup G × Set S, IsOrbitSelection p.1 p.2 ∧ p ≤ (K, C) ∧ h ∉ p.1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := h)) hh.symm
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKC.isClosed_subgroup.isCompact
  let Y : SubMulAction K S := ⟨C, fun k x hx => hKC.smul_mem k k.property x hx⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hKC.isClosed.isCompact
  let M : OpenSubgroup K := N.toOpenSubgroup.comap K.subtype continuous_subtypeVal
  obtain ⟨f, hf⟩ := M.exists_continuous_mulActionHom (S := Y) fun y => by
    rw [SubMulAction.stabilizer_of_subMul, IsCancelSMul.stabilizer_eq_bot]
    exact bot_le
  have : DiscreteTopology (K ⧸ (M : Subgroup K)) := QuotientGroup.discreteTopology M.isOpen
  have hfix : ∀ (k : K) (y : Y), f y = ((1 : K) : K ⧸ (M : Subgroup K)) →
      (f (k • y) = ((1 : K) : K ⧸ (M : Subgroup K)) ↔ k ∈ (M : Subgroup K)) := fun k y hy => by
    rw [map_smul, hy, ← mem_stabilizer_iff, stabilizer_quotient]
  refine ⟨(K ⊓ N.toSubgroup, Subtype.val '' (f ⁻¹' {((1 : K) : K ⧸ (M : Subgroup K))})),
    ⟨hKC.isClosed_subgroup.inter N.toOpenSubgroup.isClosed, ?_, ?_, ?_, ?_⟩,
    ⟨inf_le_left, by rintro _ ⟨y, -, rfl⟩; exact y.property⟩, fun hhN => hN hhN.2 rfl⟩
  · exact hKC.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_discrete _).preimage hf)
  · rintro k hk _ ⟨y, hy, rfl⟩
    exact ⟨(⟨k, hk.1⟩ : K) • y, (hfix _ y hy).mpr hk.2, rfl⟩
  · intro x
    obtain ⟨g, hgx⟩ := hKC.exists_smul_mem x
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (f (⟨g • x, hgx⟩ : Y))
    refine ⟨(k : G)⁻¹ * g, k⁻¹ • (⟨g • x, hgx⟩ : Y), ?_, (mul_smul _ _ _).symm⟩
    simp [← hk]
  · rintro _ ⟨y, hy, rfl⟩ g ⟨z, hz, hzy⟩
    have hgK : g ∈ K := hKC.mem_of_smul_mem _ y.property g (hzy ▸ z.property)
    have hz' : (⟨g, hgK⟩ : K) • y = z := Subtype.ext hzy.symm
    exact ⟨hgK, (hfix ⟨g, hgK⟩ y hy).mp (hz' ▸ hz)⟩

variable (G S) in
/-- **Closed fundamental domains of free profinite actions.** If a profinite group `G` acts
continuously and freely on a profinite space `S`, then there is a closed set `C` such that every
point of `S` is moved into `C` by exactly one element of `G`. So `C` meets every orbit in exactly
one point. -/
theorem exists_isClosed_forall_existsUnique_smul_mem :
    ∃ C : Set S, IsClosed C ∧ ∀ x : S, ∃! g : G, g • x ∈ C := by
  obtain ⟨⟨K, C⟩, hKC, hmin⟩ := exists_minimal_isOrbitSelection G S
  refine ⟨C, hKC.isClosed, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hKC.exists_smul_mem x
  refine ⟨g, hg, fun a ha => mul_inv_eq_one.mp (by_contra fun hne => ?_)⟩
  obtain ⟨p, hp, hle, hap⟩ := hKC.exists_le_notMem hne
  exact hap ((hmin hp hle).1 (hKC.mem_of_smul_mem _ hg _ (by rwa [mul_smul, inv_smul_smul])))

variable (G S) in
/-- **Sections of free profinite actions.** If a profinite group `G` acts continuously and freely
on a profinite space `S`, then the orbit map `S → S / G` has a continuous section. -/
theorem exists_continuous_section_orbitRel_quotient :
    ∃ σ : C(orbitRel.Quotient G S, S), ∀ q, Quotient.mk (orbitRel G S) (σ q) = q := by
  obtain ⟨C, hC, hCS⟩ := exists_isClosed_forall_existsUnique_smul_mem G S
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have : ProperSMul G S := properSMul_of_compactSpace G S
  let t := transversalEquivOrbitRelQuotient (fun x => (hCS x).exists) fun x hx g hg => by
    rw [(hCS x).unique hg ((one_smul G x).symm ▸ hx), one_smul]
  have ht (x : C) : t x = Quotient.mk (orbitRel G S) x := transversalEquivOrbitRelQuotient_apply ..
  let e : C ≃ₜ orbitRel.Quotient G S := Continuous.homeoOfEquivCompactToT2 (f := t)
    ((continuous_quot_mk.comp continuous_subtypeVal).congr fun x => (ht x).symm)
  exact ⟨⟨fun q => (e.symm q).val, continuous_subtypeVal.comp e.symm.continuous⟩,
    fun q => (ht _).symm.trans (e.apply_symm_apply q)⟩

end TauCeti.MulAction

/-- Let a compact group `G` act continuously and freely on a nonempty profinite space `S`. Then the
translates of a closed set `C` identify `S` with `G × C`. -/
private theorem exists_homeomorph_prod [CompactSpace G] [ContinuousSMul G S] [CompactSpace S]
    [T2Space S] [TotallyDisconnectedSpace S] [IsCancelSMul G S] [Nonempty S] :
    ∃ (C : Set S) (e : G × C ≃ₜ S), ∀ q, e q = q.1 • (q.2 : S) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have : ProperSMul G S := TauCeti.properSMul_of_compactSpace G S
  have : IsTopologicalGroup G := ProperSMul.isTopologicalGroup x₀
  -- the orbit map of `x₀` embeds `G` into `S`
  have hx₀ := ProperSMul.isClosedEmbedding_smul_const (G := G) (x := x₀)
    (IsCancelSMul.stabilizer_eq_bot x₀)
  have : T2Space G := hx₀.isEmbedding.t2Space
  have : TotallyDisconnectedSpace G := hx₀.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨C, hC, hCS⟩ := TauCeti.MulAction.exists_isClosed_forall_existsUnique_smul_mem G S
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hf : Function.Bijective fun q : G × C => q.1 • (q.2 : S) := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · have h : a.1 = b.1 := inv_injective ((hCS (a.1 • (a.2 : S))).unique
        (by simp) (by simp only [hab, inv_smul_smul, Subtype.coe_prop]))
      refine Prod.ext h (Subtype.ext (smul_left_cancel a.1 ?_))
      simpa [h] using hab
    · obtain ⟨g, hg, -⟩ := hCS x
      exact ⟨(g⁻¹, ⟨g • x, hg⟩), inv_smul_smul g x⟩
  exact ⟨C, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hf)
    (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)), fun _ => rfl⟩

namespace MulActionHom

variable [CompactSpace G] [ContinuousSMul G S] [CompactSpace S] [T2Space S]
  [TotallyDisconnectedSpace S] [IsCancelSMul G S] {A : Type*} [TopologicalSpace A] [MulAction G A]
  [ContinuousSMul G A]

/-- **Equivariant lifts from free profinite actions.** Let a compact group `G` act continuously and
freely on a profinite space `S`, and continuously on a space `A`. Let `p : A → B` and `h : S → B` be
equivariant maps. If `h` is `p ∘ k` for a continuous map `k : S → A`, then `h` is `p ∘ l` for a
continuous equivariant map `l : S → A`. -/
theorem exists_continuous_comp_eq {B : Type*} [MulAction G B] (p : A →[G] B) (h : S →[G] B)
    (k : C(S, A)) (hk : ∀ x, p (k x) = h x) : ∃ l : S →[G] A, Continuous l ∧ p.comp l = h := by
  cases isEmpty_or_nonempty S
  · exact ⟨⟨isEmptyElim, fun _ x => isEmptyElim x⟩, continuous_of_discreteTopology,
      MulActionHom.ext isEmptyElim⟩
  obtain ⟨C, e, he⟩ := exists_homeomorph_prod (G := G) (S := S)
  have he_symm (x : S) : (e.symm x).1 • ((e.symm x).2 : S) = x := by
    rw [← he, e.apply_symm_apply]
  have he_smul (g : G) (x : S) : e.symm (g • x) = (g * (e.symm x).1, (e.symm x).2) := by
    rw [e.symm_apply_eq, he, mul_smul, he_symm]
  let l : S →[G] A :=
    { toFun x := (e.symm x).1 • k (e.symm x).2
      map_smul' g x := by simp only [he_smul, mul_smul, id_eq] }
  -- the definition of `l`; Mathlib has no lemma for the value of a `MulActionHom.mk`
  have hl (x : S) : l x = (e.symm x).1 • k (e.symm x).2 := rfl
  refine ⟨l, ?_, MulActionHom.ext fun x => ?_⟩
  · simp only [funext hl]
    exact (continuous_fst.comp e.symm.continuous).smul
      (k.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp e.symm.continuous)))
  · simp only [comp_apply, hl, map_smul, hk]
    rw [← map_smul, he_symm]

/-- **Equivariant sections over free profinite actions.** Let a compact group `G` act continuously
and freely on a profinite space `S`, and continuously on a space `A`. If an equivariant map
`p : A → S` has a continuous section, then it has a continuous equivariant section. -/
theorem exists_continuous_comp_eq_id (p : A →[G] S) (k : C(S, A)) (hk : ∀ x, p (k x) = x) :
    ∃ l : S →[G] A, Continuous l ∧ p.comp l = MulActionHom.id G :=
  exists_continuous_comp_eq p (MulActionHom.id G) k hk

end MulActionHom
