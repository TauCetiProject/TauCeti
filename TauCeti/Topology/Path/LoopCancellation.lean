/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import TauCeti.Topology.Order.LoopCancellation
import Mathlib.Topology.Subpath
import TauCeti.Topology.Order.Interval.Gap
import TauCeti.Topology.UnitInterval.Collapse

/-!
# A path contains an arc

A path between two points may cross itself, retrace its steps or fill a square. If its ends are
distinct and the space is Hausdorff, there is nevertheless an *arc* between them inside the path,
that is, an injective path with the same ends. This file proves the statement, and extends it to
spaces, not necessarily Hausdorff, in which the range of every path is closed.

The self-intersections are cut out as follows. By `TauCeti.exists_isClosed_forall_eq_iff` there is
a closed set `A` of parameters, containing `0` and `1`, such that the path takes equal values at
two distinct points of `A` exactly when no point of `A` lies strictly between them. A monotone map
`q` of the unit interval onto itself that collapses the intervals between consecutive points of `A`
(`TauCeti.exists_collapsing`) then identifies two points of `A` exactly when the path does. So the
path, restricted to `A`, descends along `q` to an injective path.

## Main declarations

* `Path.exists_injective_path_range_subset`: in a Hausdorff space, a path between distinct points
  contains an arc between them.
* `Path.exists_injective_path_range_subset_of_isClosed_range`: the same in a space in which the
  range of every path is closed.
* `Path.exists_injective_path_range_subset_of_loopDeletion`: the general form, for a path that
  permits loop deletion.
* `Path.isClosedEmbedding_of_isClosed_range`: in a space in which the range of every path is closed,
  an injective path is a closed embedding.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, Theorem 1,
  Lemma 5, Lemma 6 and Theorem 7.
* S. Willard, *General Topology*, Addison-Wesley, 1970, Corollary 31.6.
-/

public section

open Filter Function Set Topology unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- If the range of every path in `X` is closed, a continuous map from the unit interval to `X`
carries closed intervals to closed sets. -/
theorem Continuous.isClosed_image_Icc_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {f : I → X} (hf : Continuous f)
    (s t : I) : IsClosed (f '' Icc s t) := by
  rcases le_or_gt s t with hst | hst
  · let γ : Path (f 0) (f 1) := ⟨⟨f, hf⟩, rfl, rfl⟩
    exact γ.range_subpath_of_le s t hst ▸ hX _ _ (γ.subpath s t)
  · simp [Icc_eq_empty_of_lt hst]

/-- If the range of every path in `X` is closed, every continuous map from the unit interval to `X`
permits loop deletion: if it takes equal values at points arbitrarily close to `s` from the right
and to `t` from the left, it takes equal values at `s` and `t`. -/
theorem Continuous.eq_of_frequently_nhdsGE_prod_nhdsLE_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {f : I → X} (hf : Continuous f) {s t : I}
    (h : ∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) : f s = f t := by
  by_contra hne
  -- `f` avoids `f t` on some interval `[s, u]`, so near `t` it avoids the closed set `f '' [s, u]`.
  have hct : IsClosed {f t} := by simpa using hf.isClosed_image_Icc_of_isClosed_range hX t t
  obtain ⟨u, -, hu, hsub⟩ := exists_Icc_mem_subset_of_mem_nhdsGE
    (mem_nhdsWithin_of_mem_nhds ((hct.isOpen_compl.preimage hf).mem_nhds hne))
  have ht : ∀ᶠ r in 𝓝[≤] t, f r ∉ f '' Icc s u :=
    mem_nhdsWithin_of_mem_nhds
      (((hf.isClosed_image_Icc_of_isClosed_range hX s u).isOpen_compl.preimage hf).mem_nhds
        fun ⟨r, hr, hrt⟩ ↦ hsub hr hrt)
  exact h (((eventually_mem_set.2 hu).prod_mk ht).mono fun p hp hfp ↦
    hp.2 ⟨p.1, hp.1, hfp⟩)

namespace Path

/-- If the range of every path in `X` is closed, an injective path in `X` is a closed embedding of
the unit interval. In a Hausdorff space this is `Continuous.isClosedEmbedding`. -/
theorem isClosedEmbedding_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {γ : Path x y} (hγ : Injective γ) :
    IsClosedEmbedding γ := by
  refine ⟨⟨⟨le_antisymm γ.continuous.le_induced ?_⟩, hγ⟩, hX _ _ γ⟩
  rw [OrderTopology.topology_eq_generate_intervals (X := I)]
  refine le_generateFrom ?_
  -- An open ray is the preimage of the complement of the image of the complementary closed ray.
  have key (s t : I) : IsOpen[.induced γ ‹_›] (Icc s t)ᶜ :=
    ⟨_, (γ.continuous.isClosed_image_Icc_of_isClosed_range hX s t).isOpen_compl, by
      rw [preimage_compl, hγ.preimage_image]⟩
  rintro _ ⟨a, rfl | rfl⟩
  · simpa [Icc_bot] using key ⊥ a
  · simpa [Icc_top] using key a ⊤

/-- The gaps of a closed set `A` of parameters containing `0` and `1` can be collapsed if their
closures are pairwise disjoint and `A` has a third point: a continuous self-map of the unit interval
fixing the ends maps `A` onto the whole interval and identifies two points of `A` exactly when no
point of `A` lies strictly between them. -/
private theorem exists_collapsing_gaps {A : Set I} (hA : IsClosed A) (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hd : {p : I × I | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ Ioo p.1 p.2 ∩ A = ∅}.PairwiseDisjoint
      fun p ↦ Icc p.1 p.2) (hne : (Ioo 0 1 ∩ A).Nonempty) :
    ∃ q : I → I, Continuous q ∧ q 0 = 0 ∧ q 1 = 1 ∧ SurjOn q A univ ∧
      ∀ s ∈ A, ∀ t ∈ A, s < t → (q s = q t ↔ Ioo s t ∩ A = ∅) := by
  obtain ⟨q, hq, -, hq0, hq1, hqi⟩ := TauCeti.exists_collapsing
    ((pairwise_subtype_iff_pairwise_set _ _).2 hd)
    fun ⟨⟨s, t⟩, hs, ht, hst, hgap⟩ ⟨hs0, ht1⟩ ↦ hne.ne_empty (by
      simpa [show s = 0 from hs0, show t = 1 from ht1] using hgap)
  refine ⟨q, hq.continuous, hq0, hq1, fun z _ ↦ ?_, fun s hs t ht hst ↦
    (hqi s t hst).trans ⟨?_, fun h ↦ ⟨⟨(s, t), hs, ht, hst, h⟩, le_rfl, le_rfl⟩⟩⟩
  · -- A point outside `A` has the same image as the left end of the gap containing it.
    obtain ⟨w, rfl⟩ := hq.surjective z
    by_cases hwA : w ∈ A
    · exact ⟨w, hwA, rfl⟩
    obtain ⟨s, hs, t, ht, -, -, hw, hst⟩ := hA.exists_gap_of_mem_Icc h0 h1 w.property
    have hsw : s < w := hw.1.lt_of_ne fun h ↦ hwA (h ▸ hs)
    refine ⟨s, hs, (hqi s w hsw).2 ⟨⟨(s, t), hs, ht, hsw.trans_le hw.2, ?_⟩, le_rfl, hw.2⟩⟩
    exact eq_empty_iff_forall_notMem.2 fun z hz ↦ (hst z hz.2).elim hz.1.1.not_ge hz.1.2.not_ge
  · rintro ⟨⟨⟨u, v⟩, hu, hv, huv, h⟩, hus, htv⟩
    exact subset_empty_iff.1 <| (inter_subset_inter_left _ (Ioo_subset_Ioo hus htv)).trans h.subset

/-- **A path contains an arc**, general form. Suppose that a path between distinct points permits
loop deletion: if `s < t` and the path takes equal values at points arbitrarily close to `s` from
the right and to `t` from the left, then it takes equal values at `s` and `t`. Then there is an
injective path between the same points inside the range of the given one. -/
theorem exists_injective_path_range_subset_of_loopDeletion (γ : Path x y)
    (hγ : ∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, γ p.1 = γ p.2) → γ s = γ t) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ := by
  obtain ⟨A, hA, h0, h1, hloop⟩ := TauCeti.exists_isClosed_forall_eq_iff hγ
  obtain ⟨q, hq, hq0, hq1, hsurj, hqA⟩ := exists_collapsing_gaps hA h0 h1
    (TauCeti.pairwiseDisjoint_Icc_of_forall_eq_iff hloop)
    (ne_empty_iff_nonempty.1 fun h ↦ hxy <| by simpa using (hloop 0 h0 1 h1 zero_lt_one).2 h)
  -- On `A` the collapsing map identifies the same points as the path.
  have hiff (s t : A) : q s = q t ↔ γ s = γ t := by
    rcases lt_trichotomy (s : I) t with h | h | h
    · rw [hqA s s.property t t.property h, hloop s s.property t t.property h]
    · simp [h]
    · rw [eq_comm, hqA t t.property s s.property h, @eq_comm _ (γ s),
        hloop t t.property s s.property h]
  -- Since `A` is compact, the path restricted to `A` descends along the collapsing map.
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let p : C(A, I) := ⟨fun s ↦ q s, hq.comp continuous_subtypeVal⟩
  have hp : Surjective p := fun z ↦ (hsurj (mem_univ z)).elim fun s hs ↦ ⟨⟨s, hs.1⟩, hs.2⟩
  let γA : C(A, X) := ⟨fun s ↦ γ s, by fun_prop⟩
  have hpγ : FactorsThrough γA p := fun s t h ↦ (hiff s t).1 h
  have hpq : IsQuotientMap p := .of_surjective_continuous hp p.continuous
  let g : C(I, X) := hpq.lift γA hpγ
  have hg (s : A) : g (q s) = γ s := DFunLike.congr_fun (hpq.lift_comp γA hpγ) s
  refine ⟨⟨g, ?_, ?_⟩, fun a b hab ↦ ?_, ?_⟩
  · simpa [hq0] using hg ⟨0, h0⟩
  · simpa [hq1] using hg ⟨1, h1⟩
  · obtain ⟨s, rfl⟩ := hp a
    obtain ⟨t, rfl⟩ := hp b
    exact (hiff s t).2 (((hg s).symm.trans hab).trans (hg t))
  · rintro _ ⟨a, rfl⟩
    obtain ⟨s, rfl⟩ := hp a
    exact ⟨s, (hg s).symm⟩

/-- **A path contains an arc.** In a Hausdorff space, every path between distinct points contains
the range of an injective path between them. -/
theorem exists_injective_path_range_subset [T2Space X] (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE) hxy

/-- **A path contains an arc**, for spaces that need not be Hausdorff. If the range of every path in
`X` is closed, every path between distinct points contains the range of an injective path between
them. -/
theorem exists_injective_path_range_subset_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE_of_isClosed_range hX) hxy

end Path
