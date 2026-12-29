/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Separation.Connected

/-!
# Profinite groups: quotients by normal subgroups, and open subgroups

The foundational layer for profinite groups in the unbundled classes: `G` is a group with a
topology making it a topological group, compact and totally disconnected. The separation chain
itself needs no new work — Mathlib derives `T1Space`, `T2Space` and `T3Space` on such a `G` from
`TotallyDisconnectedSpace.t1Space` and `IsTopologicalGroup.regularSpace` — so no statement of
the profinite and pro-`p` development has to carry a `[T2Space G]` hypothesis.

What is genuinely missing is total disconnectedness of a quotient by a *closed* normal
subgroup. We prove it through the clopen-image argument: the quotient map sends the open
normal subgroups of `G` to clopen neighbourhoods of the identity in `G ⧸ N`, their
intersection is the image of `N`, and in a compact Hausdorff group the connected component of
the identity is the intersection of its clopen neighbourhoods. With the compactness,
topological-group and separation instances, `G ⧸ N` is then a profinite group again.

Closedness of `N` is needed only for the total-disconnectedness results: a quotient by a
non-closed subgroup is not even `T1` (take `ℤ̂ ⧸ ℤ` with `ℤ` dense), so
`QuotientGroup.connectedComponent_one` and `QuotientGroup.instTotallyDisconnectedSpace`
carry the hypothesis, while the clopen-image statement is valid for an arbitrary normal subgroup.

## Main results

* `Subgroup.eq_iInf_sup_openNormalSubgroup`: a closed subgroup is the infimum of the
  subgroups `N ⊔ U` with `U` open normal, and
  `Subgroup.topologicalClosure_eq_iInf_sup_openNormalSubgroup`: the closure of any subgroup `H`
  is the infimum of the `H ⊔ U`.
* `Subgroup.exists_le_of_iInf_le_of_directed`: in a compact group, a directed family of closed
  subgroups whose infimum lies in an open subgroup has a member lying in it.
* `Subgroup.exists_openSubgroup_le_subset_of_isClosed`: an open set containing a closed subgroup
  contains an open subgroup containing it.
* `Subgroup.exists_openNormalSubgroup_comap_le`: open subgroups of a subgroup are refined by
  pullbacks of ambient open normal subgroups.
* `Subgroup.exists_openNormalSubgroup_surjective_map_mk'`: a quotient of a subgroup `H` by an open
  normal subgroup is a quotient of the image of `H` in `G ⧸ N`, for some open normal subgroup `N`
  of `G`.
* `Subgroup.exists_pow_eq_pow_mul_of_inv_mul_mem`: elements agreeing modulo a subgroup `K` have
  equal nonzero powers modulo any open subgroup of `K`, for `K` normal.
* `QuotientGroup.connectedComponent_one`, `QuotientGroup.instTotallyDisconnectedSpace`:
  the quotient of a profinite group by a closed normal subgroup is totally disconnected.
* `exists_openNormalSubgroup_lt_card_quotient`: an infinite profinite group has finite
  quotients of arbitrarily large order.
* `TauCeti.residuallyFinite_of_profinite`: profinite groups are residually finite.
* `Subgroup.iInf_openNormalSubgroup_eq_bot`: the infimum of the open normal subgroups of a
  profinite group is trivial.
* `Subgroup.exists_openNormalSubgroup_inf_eq_bot`: a finite subgroup of a profinite group meets
  some open normal subgroup trivially.
* `Subgroup.isOpen_of_index_sup_openNormalSubgroup_le`: a closed subgroup whose joins with
  the open normal subgroups have uniformly bounded index is open.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Proposition 1.1.4 and Theorem 1.1.6.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Taking the topological closure of a subgroup does not change its image in the quotient by
an open normal subgroup: that quotient is discrete, so the image is already closed. -/
@[simp]
theorem _root_.Subgroup.map_topologicalClosure_quotient_eq (H : Subgroup G)
    (N : OpenNormalSubgroup G) :
    H.topologicalClosure.map (QuotientGroup.mk' N.toSubgroup) =
      H.map (QuotientGroup.mk' N.toSubgroup) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply H.topologicalClosure_minimal
      (Subgroup.le_comap_map (QuotientGroup.mk' N.toSubgroup) H)
    exact (isClosed_discrete
      (H.map (QuotientGroup.mk' N.toSubgroup) : Set (G ⧸ N.toSubgroup))).preimage
        (QuotientGroup.continuous_mk (N := N.toSubgroup))
  · exact Subgroup.map_mono H.le_topologicalClosure

/-- A closed subgroup of a profinite group is the infimum of the subgroups `N ⊔ U`, over the
open normal subgroups `U` of `G`: the open normal subgroups are cofinal among the open
subgroups containing `N`. This is the saturation statement behind the clopen-image argument
for quotients, and the form of `ProfiniteGrp.closedSubgroup_eq_sInf_open` that the pro-`p`
development uses. -/
theorem _root_.Subgroup.eq_iInf_sup_openNormalSubgroup (N : Subgroup G)
    (hN : IsClosed (N : Set G)) :
    N = ⨅ U : OpenNormalSubgroup G, N ⊔ U.toSubgroup := by
  refine le_antisymm (le_iInf fun U => le_sup_left) fun x hx => ?_
  by_contra hxN
  obtain ⟨K, hKopen, hKN, hxK⟩ :
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ N ≤ K ∧ x ∉ K := by
    by_contra! hall
    refine hxN ?_
    -- `closedSubgroup_eq_sInf_open` is stated for a bundled `ClosedSubgroup`; its coercion
    -- to `Subgroup G` is definitionally `N`, but `rw` matches only syntactic patterns, so
    -- record the coercion-free equation first.
    have hNsInf : (N : Subgroup G) = sInf {K : Subgroup G | IsOpen (K : Set G) ∧ N ≤ K} :=
      ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, hN⟩
    rw [hNsInf]
    exact Subgroup.mem_sInf.mpr fun K hK => hall K hK.1 hK.2
  obtain ⟨U₀, hU₀⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hKopen (Subgroup.one_mem K)
  exact hxK ((sup_le hKN fun y hy => hU₀ hy) (Subgroup.mem_iInf.mp hx U₀))

/-- The closure of an arbitrary subgroup `H` of a profinite group is the infimum of the subgroups
`H ⊔ U`, over the open normal subgroups `U` of `G`. -/
theorem _root_.Subgroup.topologicalClosure_eq_iInf_sup_openNormalSubgroup (H : Subgroup G) :
    H.topologicalClosure = ⨅ U : OpenNormalSubgroup G, H ⊔ U.toSubgroup := by
  rw [Subgroup.eq_iInf_sup_openNormalSubgroup _ H.isClosed_topologicalClosure]
  -- each `H ⊔ U` is open, hence closed, so it already contains the closure of `H`
  refine iInf_congr fun U => le_antisymm (sup_le (H.topologicalClosure_minimal le_sup_left
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right
      U.toOpenSubgroup.isOpen))) le_sup_right) (sup_le_sup_right H.le_topologicalClosure _)

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
/-- **Compactness for directed families of closed subgroups.** In a compact group, if the
infimum of a downward directed family of closed subgroups lies in an open subgroup `M`, then
already one member of the family does. -/
theorem _root_.Subgroup.exists_le_of_iInf_le_of_directed {ι : Type*} [Nonempty ι]
    {U : ι → Subgroup G} (hU : ∀ i, IsClosed (U i : Set G)) (hdir : Directed (· ≥ ·) U)
    {M : Subgroup G} (hM : IsOpen (M : Set G)) (h : ⨅ i, U i ≤ M) : ∃ i, U i ≤ M := by
  have hc : IsCompact ((M : Set G)ᶜ) := hM.isClosed_compl.isCompact
  obtain ⟨i, hi⟩ := hc.elim_directed_family_closed (fun i ↦ (U i : Set G)) hU
    (Set.disjoint_compl_left_iff_subset.mpr fun x hx ↦
      h (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hx)))
    (fun i j ↦ (hdir i j).imp fun k hk ↦
      ⟨SetLike.coe_subset_coe.mpr hk.1, SetLike.coe_subset_coe.mpr hk.2⟩)
  exact ⟨i, fun x hx ↦ by_contra fun hxM ↦ hi.notMem_of_mem_left hxM hx⟩

/-- **An open neighbourhood of a closed subgroup contains an open subgroup containing it.** In a
profinite group, every open set containing a closed subgroup `H` contains an open subgroup
`V ≥ H`. -/
theorem _root_.Subgroup.exists_openSubgroup_le_subset_of_isClosed (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {W : Set G} (hW : IsOpen W) (hHW : (H : Set G) ⊆ W) :
    ∃ V : OpenSubgroup G, H ≤ V ∧ (V : Set G) ⊆ W := by
  -- `H` is the intersection of the open subgroups `H ⊔ U`, `U` open normal, so by compactness of
  -- `Wᶜ` one of them is already contained in `W`.
  have hopen (U : OpenNormalSubgroup G) : IsOpen ((H ⊔ U.toSubgroup : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen
  -- the intersection of the `H ⊔ U` is `H`, which misses the compact set `Wᶜ`
  have hinf : Disjoint Wᶜ
      (⋂ U : OpenNormalSubgroup G, ((H ⊔ U.toSubgroup : Subgroup G) : Set G)) := by
    rw [← Subgroup.coe_iInf, ← Subgroup.eq_iInf_sup_openNormalSubgroup H hH]
    exact Set.disjoint_compl_left_iff_subset.mpr hHW
  obtain ⟨U, hU⟩ := hW.isClosed_compl.isCompact.elim_directed_family_closed
    (fun U : OpenNormalSubgroup G ↦ ((H ⊔ U.toSubgroup : Subgroup G) : Set G))
    (fun U ↦ Subgroup.isClosed_of_isOpen _ (hopen U)) hinf
    (fun U V ↦ ⟨U ⊓ V, SetLike.coe_subset_coe.mpr (sup_le_sup_left inf_le_left _),
      SetLike.coe_subset_coe.mpr (sup_le_sup_left inf_le_right _)⟩)
  exact ⟨⟨H ⊔ U.toSubgroup, hopen U⟩, le_sup_left, Set.disjoint_compl_left_iff_subset.mp hU⟩

/-- Every open subgroup of a subgroup of a profinite group contains the pullback of an ambient
open normal subgroup. -/
theorem _root_.Subgroup.exists_openNormalSubgroup_comap_le (H : Subgroup G)
    (V : OpenSubgroup H) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup.comap H.subtype ≤ V.toSubgroup := by
  obtain ⟨s, hs, hpre⟩ := isOpen_induced_iff.mp V.isOpen
  have h_one : (1 : G) ∈ s := by simpa using (Set.ext_iff.1 hpre 1).2 V.one_mem
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h_one
  refine ⟨N, fun x hx ↦ ?_⟩
  rw [OpenSubgroup.mem_toSubgroup, ← SetLike.mem_coe, ← hpre, Set.mem_preimage]
  exact hN (Subgroup.mem_comap.1 hx)

/-- The quotient of a subgroup `H` of a profinite group by an open normal subgroup of `H` is a
quotient of the image of `H` in the quotient of the ambient group by some open normal subgroup. -/
theorem _root_.Subgroup.exists_openNormalSubgroup_surjective_map_mk' (H : Subgroup G)
    (V : OpenNormalSubgroup H) :
    ∃ (N : OpenNormalSubgroup G)
      (φ : H.map (QuotientGroup.mk' N.toSubgroup) →* H ⧸ V.toSubgroup),
      Function.Surjective φ := by
  obtain ⟨N, hN⟩ := H.exists_openNormalSubgroup_comap_le V.toOpenSubgroup
  let f := (QuotientGroup.mk' N.toSubgroup).subgroupMap H
  have hf : f.ker ≤ V.toSubgroup := fun x hx ↦
    hN (Subgroup.mem_comap.mpr ((QuotientGroup.eq_one_iff (x : G)).mp (congrArg Subtype.val hx)))
  let e := QuotientGroup.quotientKerEquivOfSurjective f
    ((QuotientGroup.mk' N.toSubgroup).subgroupMap_surjective H)
  exact ⟨N, (QuotientGroup.mapOfLE hf).comp e.symm.toMonoidHom,
    (QuotientGroup.mapOfLE_surjective hf).comp e.symm.surjective⟩

/-- If `x` and `y` agree modulo a normal subgroup `K` of a profinite group, then for every open
subgroup `U` of `K` some nonzero power of `y` is the same power of `x` times an element of `U`. -/
theorem _root_.Subgroup.exists_pow_eq_pow_mul_of_inv_mul_mem {K : Subgroup G} [K.Normal]
    (U : Subgroup K) (hU : IsOpen (U : Set K)) {x y : G} (hxy : x⁻¹ * y ∈ K) :
    ∃ m ≠ 0, ∃ σ ∈ U, y ^ m = x ^ m * σ := by
  -- An open normal subgroup `W` of `G` meets `K` inside `U`, and contains the `m`-th power of
  -- every element for `m` its index.
  obtain ⟨W, hW⟩ := K.exists_openNormalSubgroup_comap_le ⟨U, hU⟩
  have : Finite (G ⧸ W.toSubgroup) :=
    W.toSubgroup.quotient_finite_of_isOpen W.toOpenSubgroup.isOpen
  refine ⟨W.toSubgroup.index, Subgroup.index_ne_zero_of_finite, ⟨(x ^ _)⁻¹ * y ^ _, ?_⟩,
    hW (Subgroup.mem_comap.2 ?_), (mul_inv_cancel_left _ _).symm⟩
  · rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 hxy]
  · exact mul_mem (inv_mem (W.toSubgroup.pow_index_mem x)) (W.toSubgroup.pow_index_mem y)

/-- In a profinite group, an element that lies in every open normal subgroup is `1`. -/
theorem _root_.Subgroup.eq_one_of_mem_iInf_openNormalSubgroup {x : G}
    (hx : ∀ U : OpenNormalSubgroup G, x ∈ U.toSubgroup) : x = 1 := by
  by_contra hxone
  have hopen : IsOpen ({x}ᶜ : Set G) := isClosed_singleton.isOpen_compl
  have hone : (1 : G) ∈ ({x}ᶜ : Set G) := by simp [Ne.symm hxone]
  obtain ⟨U₀, hU₀⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  exact (Set.mem_compl_singleton_iff.mp (hU₀ (hx U₀))) rfl

/-- Profinite groups are residually finite since open normal subgroups have finite index
and separate points. -/
instance (priority := low) residuallyFinite_of_profinite (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Group.ResiduallyFinite G :=
  Group.residuallyFinite_iff_forall_finiteIndex.mpr fun _ hx ↦
    Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦
      @hx U.toSubgroup Subgroup.finiteIndex_of_finite_quotient

/-- In a profinite group, the infimum of the open normal subgroups is trivial. -/
@[simp]
theorem _root_.Subgroup.iInf_openNormalSubgroup_eq_bot :
    (⨅ U : OpenNormalSubgroup G, U.toSubgroup) = ⊥ := by
  simpa using (Subgroup.eq_iInf_sup_openNormalSubgroup (⊥ : Subgroup G)
    isClosed_singleton).symm

/-- **A finite subgroup of a profinite group meets some open normal subgroup trivially**: the
finite set of its nontrivial elements is closed and misses `1`, so its complement contains an open
normal subgroup. -/
theorem _root_.Subgroup.exists_openNormalSubgroup_inf_eq_bot {N : Subgroup G}
    (hN : (N : Set G).Finite) : ∃ W : OpenNormalSubgroup G, W.toSubgroup ⊓ N = ⊥ := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hN.sdiff (t := {1})).isClosed.isOpen_compl (fun h ↦ h.2 rfl)
  refine ⟨W, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  by_contra hx1
  exact hW hx.1 ⟨hx.2, hx1⟩

/-- **An infinite profinite group has arbitrarily large finite quotients.** For every `n` there
is an open normal subgroup `U` with `n < |G ⧸ U|`. -/
theorem exists_openNormalSubgroup_lt_card_quotient [Infinite G] (n : ℕ) :
    ∃ U : OpenNormalSubgroup G, n < Nat.card (G ⧸ U.toSubgroup) := by
  classical
  -- Any `n + 1` distinct elements are separated by an open normal subgroup avoiding the finitely
  -- many quotients `x⁻¹ * y` of distinct ones among them, which do not include `1`.
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G (n + 1)
  set t : Finset G := ((s ×ˢ s).filter fun q ↦ q.1 ≠ q.2).image fun q ↦ q.1⁻¹ * q.2
  have hopen : IsOpen ((t : Set G)ᶜ) := t.finite_toSet.isClosed.isOpen_compl
  have hone : (1 : G) ∈ (t : Set G)ᶜ := by
    simp only [t, Finset.coe_image, Finset.coe_filter, Set.mem_compl_iff, Set.mem_image,
      Set.mem_ofPred_eq, not_exists, not_and]
    rintro ⟨x, y⟩ ⟨-, hxy⟩ h
    exact hxy (inv_mul_eq_one.mp h)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  refine ⟨U, ?_⟩
  -- Distinct elements of `s` have distinct classes modulo `U`.
  have hinj : Set.InjOn (QuotientGroup.mk (s := U.toSubgroup)) (s : Set G) := by
    intro x hx y hy hxy
    by_contra hne
    refine hU (QuotientGroup.eq.mp hxy)
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  calc n < s.card := by omega
    _ = (s.image (QuotientGroup.mk (s := U.toSubgroup))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Nat.card (G ⧸ U.toSubgroup) := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _

/-- A closed subgroup `H` of a profinite group whose joins `H ⊔ N` with the open normal
subgroups `N` have uniformly bounded index is open.

This is the criterion that turns a bound on the indices of the open subgroups above `H` into
openness of `H` itself, as in the characterization of the open subgroups as the closed
subgroups of natural index. -/
theorem _root_.Subgroup.isOpen_of_index_sup_openNormalSubgroup_le {H : Subgroup G} {m : ℕ}
    (hH : IsClosed (H : Set G))
    (hbound : ∀ N : OpenNormalSubgroup G, (H ⊔ N.toSubgroup).index ≤ m) :
    IsOpen (H : Set G) := by
  -- The bounded range has a largest attained index; fix a subgroup `N₀` attaining it.
  let f : OpenNormalSubgroup G → ℕ := fun N ↦ (H ⊔ N.toSubgroup).index
  have hfinite : (f '' (Set.univ : Set (OpenNormalSubgroup G))).Finite := by
    refine (Set.finite_Iic m).subset ?_
    rintro k ⟨N, -, rfl⟩
    exact hbound N
  obtain ⟨N₀, -, hmax⟩ :=
    Set.Finite.exists_maximalFor' f Set.univ hfinite Set.univ_nonempty
  have hmax_le (N : OpenNormalSubgroup G) : f N ≤ f N₀ := by
    rcases le_total (f N) (f N₀) with hle | hle
    · exact hle
    · exact hmax (Set.mem_univ N) hle
  -- Intersecting `N₀` with any `N` cannot strictly increase its maximal index, so the
  -- corresponding join is unchanged and `H ⊔ N₀` lies in every join of the family.
  have hsup_le (N : OpenNormalSubgroup G) : H ⊔ N₀.toSubgroup ≤ H ⊔ N.toSubgroup := by
    let M : OpenNormalSubgroup G := N₀ ⊓ N
    have hMsub : H ⊔ M.toSubgroup ≤ H ⊔ N₀.toSubgroup := sup_le_sup_left inf_le_left H
    have hMeq : H ⊔ M.toSubgroup = H ⊔ N₀.toSubgroup := by
      apply le_antisymm hMsub
      by_contra hnot
      have hlt : H ⊔ M.toSubgroup < H ⊔ N₀.toSubgroup :=
        lt_of_le_of_ne hMsub fun heq ↦ hnot heq.ge
      have hMopen : IsOpen ((H ⊔ M.toSubgroup : Subgroup G) : Set G) :=
        Subgroup.isOpen_mono le_sup_right M.toOpenSubgroup.isOpen
      have : Finite (G ⧸ (H ⊔ M.toSubgroup)) :=
        Subgroup.quotient_finite_of_isOpen _ hMopen
      let _ : (H ⊔ M.toSubgroup).FiniteIndex :=
        Subgroup.finiteIndex_of_finite_quotient
      exact absurd (Subgroup.index_strictAnti hlt) (not_lt_of_ge (hmax_le M))
    rw [← hMeq]
    exact sup_le_sup_left inf_le_right H
  -- Closedness identifies the infimum of those joins with `H`; hence `H` is the open join
  -- with `N₀`.
  have hHeq : H = H ⊔ N₀.toSubgroup :=
    (Subgroup.eq_iInf_sup_openNormalSubgroup H hH).trans
      (le_antisymm (iInf_le _ N₀) (le_iInf hsup_le))
  rw [hHeq]
  exact Subgroup.isOpen_mono le_sup_right N₀.toOpenSubgroup.isOpen

namespace QuotientGroup

variable {N : Subgroup G} [N.Normal]

/-- In the quotient of a profinite group by a closed normal subgroup, the connected
component of the identity is trivial: it is contained in every clopen image `mk '' U`, and
the intersection of those images is the image of `N`, a single point. -/
theorem connectedComponent_one (hN : IsClosed (N : Set G)) :
    connectedComponent (1 : G ⧸ N) = {1} := by
  have key : ⋂ U : OpenNormalSubgroup G, (QuotientGroup.mk : G → G ⧸ N) '' (U : Set G) =
      (QuotientGroup.mk : G → G ⧸ N) '' (N : Set G) := by
    ext z
    simp only [Set.mem_iInter, Set.mem_image]
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
      refine ⟨g, ?_, rfl⟩
      have hN' : g ∈ ⨅ U : OpenNormalSubgroup G, N ⊔ U.toSubgroup := by
        refine Subgroup.mem_iInf.mpr fun U => ?_
        rw [sup_comm]
        have hgU : g ∈ (QuotientGroup.mk : G → G ⧸ N) ⁻¹'
            ((QuotientGroup.mk : G → G ⧸ N) '' (U : Set G)) := by simpa using h U
        rw [QuotientGroup.preimage_image_mk_eq_mul] at hgU
        -- `Subgroup.mul_normal` is stated for the `Set G` coercion of a `Subgroup`, but `U`
        -- coerces through the `OpenNormalSubgroup` `SetLike` instance; the two coercions are
        -- definitionally equal and Mathlib provides no lemma bridging them, so normalize by
        -- `rfl` before the rewrite.
        rw [show ((U : Set G) : Set G) = ((↑U : Subgroup G) : Set G) from rfl] at hgU
        rwa [← Subgroup.mul_normal] at hgU
      rwa [← Subgroup.eq_iInf_sup_openNormalSubgroup N hN] at hN'
    · rintro ⟨g, hg, rfl⟩ U
      exact ⟨1, U.one_mem', QuotientGroup.eq.mpr (by simpa using hg)⟩
  have himg : (QuotientGroup.mk : G → G ⧸ N) '' (N : Set G) = {1} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (QuotientGroup.eq_one_iff g).mpr hg
    · rintro rfl
      exact ⟨1, Subgroup.one_mem N, QuotientGroup.mk_one N⟩
  have hsub : connectedComponent (1 : G ⧸ N) ⊆ {1} := by
    intro y hy
    have hy' : y ∈ ⋂ U : OpenNormalSubgroup G,
        (QuotientGroup.mk : G → G ⧸ N) '' (U : Set G) :=
      Set.mem_iInter.mpr fun U =>
        IsClopen.connectedComponent_subset (OpenSubgroup.isClopen_image_mk U.toOpenSubgroup)
        ⟨1, U.one_mem', QuotientGroup.mk_one N⟩ hy
    rw [key, himg] at hy'
    exact hy'
  exact le_antisymm hsub (Set.singleton_subset_iff.mpr mem_connectedComponent)

/-- The quotient of a profinite group by a closed normal subgroup is totally disconnected.
Together with the compactness, topological-group and separation instances, this says that
`G ⧸ N` is a profinite group again. -/
instance instTotallyDisconnectedSpace [hN : IsClosed (N : Set G)] :
    TotallyDisconnectedSpace (G ⧸ N) :=
  totallyDisconnectedSpace_iff_connectedComponent_one.mpr (connectedComponent_one hN)

end QuotientGroup

end TauCeti
