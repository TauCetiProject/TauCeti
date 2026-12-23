/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Order.Disjointed
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

/-!
# Continuous sections for free actions of profinite groups

Let a profinite group `G` act continuously and freely on a profinite space `S`. This module shows
that the orbit map `S → S / G` has a continuous section, so that `S` is equivariantly
homeomorphic to `G × (S / G)`. This is used to evaluate sheaves on profinite `G`-sets on free
ones.

## Main results

* `OpenSubgroup.exists_continuous_mulActionHom`: if an open subgroup `N` of a compact group
  contains all stabilizers of an action on a profinite space `S`, then there is a continuous
  equivariant map `S → G ⧸ N`.
* `MulAction.exists_continuous_section_orbitRel_quotient`: the continuous section of the orbit map
  of a free action of a profinite group on a profinite space.
* `MulAction.smulSectionHomeomorph`: a continuous section `σ` of the orbit map of a free action of
  a compact group on a compact Hausdorff space gives the homeomorphism `(g, q) ↦ g • σ q` from
  `G × (S / G)` to `S`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Lemma 5.6.5.
-/

public section

open MulAction Set Topology
open scoped Pointwise

variable {G S : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace S] [MulAction G S]

/-- Let a compact group `G` act continuously on a profinite space `S`, and let `N` be an open
subgroup of `G` that contains the stabilizer of every point. Then there is a continuous
`G`-equivariant map from `S` to the finite coset space `G ⧸ N`. -/
theorem OpenSubgroup.exists_continuous_mulActionHom [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    (N : OpenSubgroup G) (hN : ∀ x : S, stabilizer G x ≤ N) :
    ∃ f : S →[G] G ⧸ (N : Subgroup G), Continuous f := by
  -- every point has a clopen neighbourhood that only elements of `N` move into itself
  have hloc : ∀ x : S, ∃ U : Set S, IsClopen U ∧ x ∈ U ∧ ∀ g : G, ∀ y ∈ U, g • y ∈ U → g ∈ N := by
    intro x
    have hW : IsOpen {p : (S × S) × G | p.2 • p.1.1 ≠ p.1.2} :=
      isOpen_ne_fun (continuous_snd.smul (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst)
    obtain ⟨u, v, hu, -, hxu, hNv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (x, x))) (N.isOpen.isClosed_compl.isCompact) hW (by
        rintro ⟨p, g⟩ ⟨rfl, hg⟩
        exact fun h => hg (hN x h))
    obtain ⟨u₁, u₂, hu₁, hu₂, hx₁, hx₂, h₁₂⟩ := isOpen_prod_iff.mp hu x x (hxu rfl)
    obtain ⟨U, hU, hxU, hUu⟩ := exists_isClopen_mem_of_isOpen (hu₁.inter hu₂) ⟨hx₁, hx₂⟩
    refine ⟨U, hU, hxU, fun g y hy hgy => by_contra fun hg => ?_⟩
    have hmem : (y, g • y) ∈ u := h₁₂ (mk_mem_prod (hUu hy).1 (hUu hgy).2)
    exact huv (mk_mem_prod hmem (hNv hg)) rfl
  choose U hU hxU hUN using hloc
  have hVclopen : ∀ x, IsClopen (⋃ g : G, g • U x) := fun x => by
    refine ⟨?_, isOpen_iUnion fun g => (hU x).isOpen.smul g⟩
    have h : ⋃ g : G, g • U x = (univ : Set G) • U x := by
      rw [← iUnion_smul_set, biUnion_univ]
    rw [h, ← image2_smul, ← image_prod]
    exact ((isCompact_univ.prod (hU x).isClosed.isCompact).image continuous_smul).isClosed
  have hVinv : ∀ x (a : G) (y : S), y ∈ ⋃ g : G, g • U x → a • y ∈ ⋃ g : G, g • U x := by
    intro x a y hy
    obtain ⟨g, hg⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨a * g, by rw [mul_smul]; exact smul_mem_smul_set hg⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ⋃ g : G, g • U x)
    (fun x => (hVclopen x).isOpen)
    fun x _ => mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨1, by rw [one_smul]; exact hxU x⟩⟩
  -- make the finitely many saturated clopen sets disjoint
  let V : Fin t.card → Set S := fun i => ⋃ g : G, g • U (t.equivFin.symm i)
  let W := disjointed V
  have hWclopen : ∀ i, IsClopen (W i) := fun i => by
    simp only [W, disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hVclopen _).diff (isClopen_biUnion_finset fun j _ => hVclopen _)
  have hWinv : ∀ i (a : G) (y : S), y ∈ W i → a • y ∈ W i := by
    intro i a y hy
    simp only [W, disjointed_apply, Finset.sup_set_eq_biUnion, mem_sdiff, mem_iUnion₂,
      not_exists] at hy ⊢
    refine ⟨hVinv _ a y hy.1, fun j hj h => hy.2 j hj ?_⟩
    have hback := hVinv _ a⁻¹ _ h
    rwa [inv_smul_smul] at hback
  have hWcover : ∀ y, ∃ i, y ∈ W i := fun y => by
    have hy : y ∈ ⋃ i, V i := by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
      exact mem_iUnion.mpr ⟨t.equivFin ⟨x, hx⟩, by simpa [V] using hxy⟩
    rw [← iUnion_disjointed] at hy
    exact mem_iUnion.mp hy
  choose i hi using hWcover
  have hg : ∀ y, ∃ g : G, y ∈ g • U (t.equivFin.symm (i y)) := fun y =>
    mem_iUnion.mp (disjointed_subset V _ (hi y))
  choose g hg using hg
  have key : ∀ y j (a : G), y ∈ W j → y ∈ a • U (t.equivFin.symm j) →
      (g y : G ⧸ (N : Subgroup G)) = a := by
    intro y j a hyj hya
    obtain rfl : i y = j := by
      by_contra hne
      exact disjoint_left.mp (disjoint_disjointed V hne) (hi y) hyj
    refine QuotientGroup.eq.mpr (hUN _ _ _ (mem_smul_set_iff_inv_smul_mem.mp hya) ?_)
    rw [mul_smul, smul_inv_smul]
    exact mem_smul_set_iff_inv_smul_mem.mp (hg y)
  refine ⟨⟨fun y => g y, fun a y => ?_⟩, ?_⟩
  · exact key (a • y) (i y) (a * g y) (hWinv _ a y (hi y))
      (by rw [mul_smul]; exact smul_mem_smul_set (hg y))
  · have : DiscreteTopology (G ⧸ (N : Subgroup G)) := QuotientGroup.discreteTopology N.isOpen
    refine continuous_discrete_rng.mpr fun q => ?_
    have hq : (fun y => (g y : G ⧸ (N : Subgroup G))) ⁻¹' {q} =
        ⋃ j, W j ∩ ⋃ a ∈ {a : G | (a : G ⧸ (N : Subgroup G)) = q},
          a • U (t.equivFin.symm j) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        exists_prop]
      constructor
      · exact fun h => ⟨i y, hi y, g y, h, hg y⟩
      · rintro ⟨j, hyj, a, rfl, hya⟩
        exact key y j a hyj hya
    change IsOpen ((fun y => (g y : G ⧸ (N : Subgroup G))) ⁻¹' {q})
    rw [hq]
    exact isOpen_iUnion fun j => (hWclopen j).isOpen.inter
      (isOpen_biUnion fun a _ => (hU _).isOpen.smul a)

namespace MulAction

/-- A free continuous action of a profinite group `G` on a profinite space `S` has a closed
fundamental domain that meets every orbit exactly once. -/
private theorem exists_isClosed_forall_existsUnique_smul_mem [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [ContinuousSMul G S] [IsCancelSMul G S]
    [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] :
    ∃ C : Set S, IsClosed C ∧ (∀ x : S, ∃ g : G, g • x ∈ C) ∧
      ∀ x ∈ C, ∀ g : G, g • x ∈ C → g = 1 := by
  -- pairs of a closed subgroup `K` and a closed set meeting every `G`-orbit in one `K`-orbit
  let P : Set (Subgroup G × Set S) := {p | IsClosed (p.1 : Set G) ∧ IsClosed p.2 ∧
    (∀ k ∈ p.1, ∀ x ∈ p.2, k • x ∈ p.2) ∧ (∀ x : S, ∃ g : G, g • x ∈ p.2) ∧
    ∀ x ∈ p.2, ∀ g : G, g • x ∈ p.2 → g ∈ p.1}
  obtain ⟨m, hm⟩ := zorn_le₀ (α := (Subgroup G × Set S)ᵒᵈ) P fun c hcP hc => by
    let c' : Set (Subgroup G × Set S) := c
    refine ⟨(sInf (Prod.fst '' c'), ⋂ p ∈ c', p.2), ⟨?_, ?_, ?_, ?_, ?_⟩, fun p hp =>
      ⟨sInf_le (mem_image_of_mem _ hp), biInter_subset_of_mem hp⟩⟩
    · rw [Subgroup.coe_sInf, biInter_image]
      exact isClosed_biInter fun p hp => (hcP hp).1
    · exact isClosed_biInter fun p hp => (hcP hp).2.1
    · intro k hk x hx
      exact mem_iInter₂.mpr fun p hp => (hcP hp).2.2.1 k
        (Subgroup.mem_sInf.mp hk _ (mem_image_of_mem _ hp)) x (mem_iInter₂.mp hx p hp)
    · intro x
      rcases c'.eq_empty_or_nonempty with h | h
      · exact ⟨1, by simp [h]⟩
      have : Nonempty c' := h.to_subtype
      have hcl : ∀ p : c', IsClosed {g : G | g • x ∈ p.val.2} := fun p =>
        (hcP p.property).2.1.preimage (continuous_id.smul continuous_const)
      obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun p : c' => {g : G | g • x ∈ p.val.2})
        (fun p q => by
          rcases hc.total p.property q.property with hpq | hqp
          · exact ⟨q, fun g hg => hpq.2 hg, subset_rfl⟩
          · exact ⟨p, subset_rfl, fun g hg => hqp.2 hg⟩)
        (fun p => (hcP p.property).2.2.2.1 x) (fun p => (hcl p).isCompact) hcl
      exact ⟨g, mem_iInter₂.mpr fun p hp => mem_iInter.mp hg ⟨p, hp⟩⟩
    · intro x hx g hgx
      refine Subgroup.mem_sInf.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hcP hp).2.2.2.2 x (mem_iInter₂.mp hx p hp) g (mem_iInter₂.mp hgx p hp)
  obtain ⟨⟨hK, hC, hstab, hmeet, horb⟩, hmin⟩ := hm
  let K : Subgroup G := (OrderDual.ofDual m).1
  let C : Set S := (OrderDual.ofDual m).2
  suffices hbot : ∀ h ∈ K, h = 1 from ⟨C, hC, hmeet, fun x hx g hgx => hbot g (horb x hx g hgx)⟩
  intro h hhK
  by_contra hh
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := h)) (Ne.symm hh)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let Y : SubMulAction K S := ⟨C, fun k x hx => hstab k k.property x hx⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hC.isCompact
  have : TotallyDisconnectedSpace Y := inferInstanceAs (TotallyDisconnectedSpace C)
  let M : OpenSubgroup K := N.toOpenSubgroup.comap K.subtype continuous_subtypeVal
  obtain ⟨f, hf⟩ := M.exists_continuous_mulActionHom (S := Y) fun y k hk => by
    have h1 : (k : G) • (y : S) = (1 : G) • (y : S) := by
      rw [one_smul]
      exact congrArg Subtype.val hk
    obtain rfl : k = 1 := Subtype.ext (IsCancelSMul.right_cancel _ _ _ h1)
    exact one_mem _
  have : DiscreteTopology (K ⧸ (M : Subgroup K)) := QuotientGroup.discreteTopology M.isOpen
  let D : Set S := Subtype.val '' (f ⁻¹' {((1 : K) : K ⧸ (M : Subgroup K))})
  have hfix : ∀ (k : K) (y : Y), f y = ((1 : K) : K ⧸ (M : Subgroup K)) →
      (f (k • y) = ((1 : K) : K ⧸ (M : Subgroup K)) ↔ k ∈ M) := by
    intro k y hy
    rw [map_smul, hy, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm,
      QuotientGroup.eq, inv_one, one_mul]
    rfl
  have hD : (OrderDual.toDual (K ⊓ N.toSubgroup, D) : (Subgroup G × Set S)ᵒᵈ) ∈ P := by
    refine ⟨hK.inter N.toOpenSubgroup.isClosed, ?_, ?_, ?_, ?_⟩
    · exact hC.isClosedEmbedding_subtypeVal.isClosedMap _ ((isClosed_discrete _).preimage hf)
    · rintro k hk _ ⟨y, hy, rfl⟩
      exact ⟨(⟨k, hk.1⟩ : K) • y, (hfix _ y hy).mpr hk.2, rfl⟩
    · intro x
      obtain ⟨g, hgx⟩ := hmeet x
      obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (f (⟨g • x, hgx⟩ : Y))
      refine ⟨(k : G)⁻¹ * g, k⁻¹ • (⟨g • x, hgx⟩ : Y), ?_, (mul_smul _ _ _).symm⟩
      rw [mem_preimage, mem_singleton_iff, map_smul, ← hk, MulAction.Quotient.smul_coe,
        smul_eq_mul, inv_mul_cancel]
    · rintro _ ⟨y, hy, rfl⟩ g ⟨z, hz, hzy⟩
      have hgK : g ∈ K := horb _ y.property g (hzy ▸ z.property)
      have hz' : (⟨g, hgK⟩ : K) • y = z := Subtype.ext hzy.symm
      exact ⟨hgK, (hfix ⟨g, hgK⟩ y hy).mp (hz' ▸ hz)⟩
  have hle : (K ⊓ N.toSubgroup, D) ≤ (K, C) :=
    ⟨inf_le_left, by rintro _ ⟨y, -, rfl⟩; exact y.property⟩
  exact hN ((hmin hD hle).1 hhK).2 rfl

/-- **Sections of free profinite actions.** If a profinite group `G` acts continuously and freely
on a profinite space `S`, then the orbit map `S → S / G` has a continuous section. -/
theorem exists_continuous_section_orbitRel_quotient [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [ContinuousSMul G S] [IsCancelSMul G S] [CompactSpace S]
    [T2Space S] [TotallyDisconnectedSpace S] :
    ∃ σ : C(orbitRel.Quotient G S, S), ∀ q, (Quotient.mk'' (σ q) : orbitRel.Quotient G S) = q := by
  obtain ⟨C, hC, hmeet, huniq⟩ := exists_isClosed_forall_existsUnique_smul_mem (G := G) (S := S)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let π : C → orbitRel.Quotient G S := fun x => Quotient.mk'' x.val
  have hπ : Function.Bijective π := by
    constructor
    · intro x y hxy
      obtain ⟨g, hg⟩ := Quotient.eq''.mp hxy
      have hg' : g • (y : S) = x := hg
      obtain rfl := huniq y.val y.property g (hg' ▸ x.property)
      exact Subtype.ext (hg'.symm.trans (one_smul _ _))
    · intro q
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨g, hg⟩ := hmeet x
      exact ⟨⟨g • x, hg⟩, Quotient.sound' ⟨g, rfl⟩⟩
  have hsmul : Continuous fun p : G × S => (p.1 • p.2, p.2) :=
    continuous_smul.prodMk continuous_snd
  have : ProperSMul G S := ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hsmul, hsmul.isClosedMap, fun y => (isClosed_singleton.preimage hsmul).isCompact⟩⟩
  let e : C ≃ₜ orbitRel.Quotient G S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective π hπ) (continuous_quotient_mk'.comp continuous_subtypeVal)
  exact ⟨⟨fun q => (e.symm q).val, continuous_subtypeVal.comp e.symm.continuous⟩,
    fun q => e.apply_symm_apply q⟩

section Trivialization

variable [ContinuousSMul G S] [IsCancelSMul G S] [CompactSpace G] [CompactSpace S] [T2Space S]
  (σ : C(orbitRel.Quotient G S, S))
  (hσ : ∀ q, (Quotient.mk'' (σ q) : orbitRel.Quotient G S) = q)

/-- A continuous section `σ` of the orbit map of a free continuous action of a compact group `G`
on a compact Hausdorff space `S` trivializes the action: `(g, q) ↦ g • σ q` is a homeomorphism
from `G × (S / G)` to `S`. -/
noncomputable def smulSectionHomeomorph : G × orbitRel.Quotient G S ≃ₜ S :=
  haveI : CompactSpace (orbitRel.Quotient G S) := Quotient.compactSpace
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p : G × orbitRel.Quotient G S => p.1 • σ p.2) <| by
      have hmk (g : G) (q : orbitRel.Quotient G S) :
          (Quotient.mk'' (g • σ q) : orbitRel.Quotient G S) = q :=
        (Quotient.sound' (s₁ := orbitRel G S) ⟨g, rfl⟩).trans (hσ q)
      constructor
      · rintro ⟨g, q⟩ ⟨g', q'⟩ h
        have h : g • σ q = g' • σ q' := h
        obtain rfl : q = q' := by rw [← hmk g q, h, hmk]
        exact Prod.ext (IsCancelSMul.right_cancel _ _ _ h) rfl
      · intro x
        obtain ⟨g, hg⟩ := Quotient.eq''.mp (hσ (Quotient.mk'' x)).symm
        exact ⟨(g, Quotient.mk'' x), hg⟩)
    (continuous_fst.smul (σ.continuous.comp continuous_snd))

@[simp]
theorem smulSectionHomeomorph_apply (p : G × orbitRel.Quotient G S) :
    smulSectionHomeomorph σ hσ p = p.1 • σ p.2 :=
  (rfl)

/-- The first coordinate of the inverse moves the chosen point of the orbit of `x` to `x`. -/
theorem smulSectionHomeomorph_symm_fst_smul (x : S) :
    ((smulSectionHomeomorph σ hσ).symm x).1 • σ ((smulSectionHomeomorph σ hσ).symm x).2 = x := by
  rw [← smulSectionHomeomorph_apply σ hσ, Homeomorph.apply_symm_apply]

/-- The second coordinate of the inverse is the orbit. -/
@[simp]
theorem smulSectionHomeomorph_symm_snd (x : S) :
    ((smulSectionHomeomorph σ hσ).symm x).2 = Quotient.mk'' x := by
  conv_rhs => rw [← smulSectionHomeomorph_symm_fst_smul σ hσ x]
  exact ((Quotient.sound' (s₁ := orbitRel G S) ⟨_, rfl⟩).trans (hσ _)).symm

/-- The inverse of the trivialization is equivariant for left multiplication on the first factor. -/
@[simp]
theorem smulSectionHomeomorph_symm_smul (g : G) (x : S) :
    (smulSectionHomeomorph σ hσ).symm (g • x) =
      (g * ((smulSectionHomeomorph σ hσ).symm x).1, ((smulSectionHomeomorph σ hσ).symm x).2) := by
  rw [Homeomorph.symm_apply_eq, smulSectionHomeomorph_apply, mul_smul,
    smulSectionHomeomorph_symm_fst_smul]

end Trivialization

end MulAction
