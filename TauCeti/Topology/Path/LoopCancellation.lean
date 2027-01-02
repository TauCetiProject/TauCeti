/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import TauCeti.Topology.Order.LoopCancellation
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.UnitInterval.Collapse

/-!
# A path contains an arc

A path between two points may cross itself, retrace its steps or fill a square. If its ends are
distinct and the space is Hausdorff, there is nevertheless an *arc* between them inside the path,
that is, an injective path with the same ends. This file proves the statement, and extends it to
spaces, not necessarily Hausdorff, in which the range of every path is closed. The one-point
compactification of an infinite-dimensional real normed space is an example that is path-connected
and not Hausdorff; see `TauCeti/Examples/Topology/Path/ClosedRange.lean`.

The self-intersections are cut out as follows. By `TauCeti.exists_isClosed_forall_eq_iff` there is
a closed set `A` of parameters, containing `0` and `1`, such that the path takes equal values at
two distinct points of `A` exactly when no point of `A` lies strictly between them. A monotone map
`q` of the unit interval onto itself that collapses the intervals between consecutive points of `A`
(`IsClosed.exists_collapsing_gaps`) then identifies two points of `A` exactly when the path does. So
the path, restricted to `A`, descends along `q` to an injective path.

## Main declarations

* `Path.exists_injective_path_range_eq_image`: for a path between distinct points and a
  prescribed maximal loop cancellation on a closed set `A`, recover an arc with range exactly
  the image of `A`, together with the monotone change of parameter on the retained points.
* `Path.exists_injective_path_range_subset`: in a Hausdorff space, a path between distinct points
  contains an arc between them.
* `Path.exists_injective_path_range_subset_of_isClosed_range`: the same in a space in which the
  range of every path is closed.
* `Path.exists_injective_path_range_subset_of_loopDeletion`: the general form, for a path that
  permits loop deletion.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, Theorem 1,
  Lemma 5, Lemma 6 and Theorem 7.
* S. Willard, *General Topology*, Addison-Wesley, 1970, Corollary 31.6.
-/

public section

open Filter Function Set Topology unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X}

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

/-- For a path `γ` between distinct points, a prescribed maximal loop cancellation determines
the range of an arc. Suppose `A` is a
closed set of parameters containing both ends, and two distinct points of `A` have equal values
exactly when they bound a gap of `A`. Then the path on `A` factors through a monotone quotient
map `q` onto the unit interval followed by an injective path. Every parameter of the new path
comes from `A`, so its range is exactly `γ '' A`. No separation assumption on `X` is needed. -/
theorem exists_injective_path_range_eq_image (γ : Path x y) {A : Set I} (hA : IsClosed A)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t → (γ s = γ t ↔ Ioo s t ∩ A = ∅)) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' = γ '' A ∧
      ∃ q : I → I, IsQuotientMap q ∧ Monotone q ∧ SurjOn q A univ ∧ EqOn (γ' ∘ q) γ A := by
  obtain ⟨q, hq, hqm, hq0, hq1, hsurj, hqA⟩ := hA.exists_collapsing_gaps h0 h1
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
  let p : C(A, I) := ⟨fun s ↦ q s, hq.continuous.comp continuous_subtypeVal⟩
  have hp : Surjective p := fun z ↦ (hsurj (mem_univ z)).elim fun s hs ↦ ⟨⟨s, hs.1⟩, hs.2⟩
  let γA : C(A, X) := ⟨fun s ↦ γ s, by fun_prop⟩
  have hpγ : FactorsThrough γA p := fun s t h ↦ (hiff s t).1 h
  have hpq : IsQuotientMap p := .of_surjective_continuous hp p.continuous
  let g : C(I, X) := hpq.lift γA hpγ
  have hg (s : A) : g (q s) = γ s := DFunLike.congr_fun (hpq.lift_comp γA hpγ) s
  have heq : EqOn (g ∘ q) γ A := fun s hs ↦ hg ⟨s, hs⟩
  have hg0 : g 0 = x := by simpa [hq0] using hg ⟨0, h0⟩
  have hg1 : g 1 = y := by simpa [hq1] using hg ⟨1, h1⟩
  refine ⟨⟨g, hg0, hg1⟩, ?_⟩
  rw [coe_mk']
  refine ⟨fun a b hab ↦ ?_, ?_, q, hq, hqm, hsurj, heq⟩
  · obtain ⟨s, rfl⟩ := hp a
    obtain ⟨t, rfl⟩ := hp b
    exact (hiff s t).2 (((hg s).symm.trans hab).trans (hg t))
  · rw [← heq.image_eq, image_comp, eq_univ_of_univ_subset hsurj, image_univ]

/-- **A path contains an arc**, general form. Suppose that a path between distinct points permits
loop deletion: if `s < t` and the path takes equal values at points arbitrarily close to `s` from
the right and to `t` from the left, then it takes equal values at `s` and `t`. Then there is an
injective path between the same points inside the range of the given one. -/
theorem exists_injective_path_range_subset_of_loopDeletion (γ : Path x y)
    (hγ : ∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, γ p.1 = γ p.2) → γ s = γ t) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ := by
  obtain ⟨A, hA, h0, h1, hloop⟩ := TauCeti.exists_isClosed_forall_eq_iff hγ
  obtain ⟨γ', hinj, hr, -⟩ := γ.exists_injective_path_range_eq_image hA h0 h1 hloop hxy
  exact ⟨γ', hinj, hr.subset.trans (image_subset_range _ _)⟩

/-- **A path contains an arc.** In a Hausdorff space, the range of every path between distinct
points contains the range of an injective path between them. -/
theorem exists_injective_path_range_subset [T2Space X] (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE) hxy

/-- **A path contains an arc**, for spaces that need not be Hausdorff. If the range of every path in
`X` is closed, the range of every path between distinct points contains the range of an injective
path between them. -/
theorem exists_injective_path_range_subset_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE_of_isClosed_range hX) hxy

end Path
