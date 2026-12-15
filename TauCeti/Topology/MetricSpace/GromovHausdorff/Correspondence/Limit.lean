/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.MetricSpace.Isometry.CompactLimit

/-!
# Compact limits of correspondences

Correspondences whose distortion tends to zero along a nontrivial filter between compact metric
spaces have selections converging uniformly, along an ultrafilter finer than the given filter, to
an isometry of one whole carrier onto the other. Any functions whose graphs lie in the
correspondences can be used as the selections. The marked uniqueness theorem
`TauCeti.exists_isometryEquiv_of_forall_marked_distortion_lt` is derived from this result without
repeating the compact-limit argument.

## Main results

* `TauCeti.exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion` gives an ultrafilter
  finer than the given filter, an isometry of one compact carrier onto the other, and uniform
  convergence of the selections to it along that ultrafilter.

## References

* The proof combines the compact-limit lemmas of
  `TauCeti.Topology.MetricSpace.Isometry.CompactLimit`.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* B. Kleiner and J. Lott, *Notes on Perelman's papers*, corrected 2013 version, Theorem 41.2,
  Case 2, cited for the compact-limit lemmas.
* Public formalizations [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
  and [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter Metric
open scoped ENNReal Topology

universe u v w

namespace TauCeti

/-- Selections of correspondences whose distortion tends to zero between compact metric spaces
converge uniformly, along an ultrafilter finer than the given nontrivial filter, to an isometry
of one whole carrier onto the other. The selections are arbitrary functions whose graphs lie in the
correspondences. -/
theorem exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion
    {X : Type u} {Y : Type v} {ι : Type w} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {l : Filter ι} [l.NeBot]
    {C : ι → Set (X × Y)} {g : ι → X → Y}
    (hC : ∀ i, IsCorrespondence (C i)) (hg : ∀ i x, (x, g i x) ∈ C i)
    (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0)) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧
      ∃ e : X ≃ᵢ Y, TendstoUniformly g e (U : Filter ι) := by
  have hdist : TendstoUniformly (fun i ↦ fun p : X × X ↦ dist (g i p.1) (g i p.2))
      (fun p ↦ dist p.1 p.2) l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hD.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with i hi p
    rw [Real.dist_eq]
    exact abs_dist_sub_dist_lt_of_distortion_lt (hg i p.1) (hg i p.2) hi
  obtain ⟨U, hU, e, he, hpoint⟩ := exists_isometric_ultrafilter_limit g
    (fun x y ↦ hdist.tendsto_at (x, y))
  have hdistU : TendstoUniformly (fun i ↦ fun p : X × X ↦ dist (g i p.1) (g i p.2))
      (fun p ↦ dist p.1 p.2) (U : Filter ι) :=
    tendstoUniformly_iff_tendstoUniformlyOnFilter.mpr
      ((tendstoUniformly_iff_tendstoUniformlyOnFilter.mp hdist).mono_left hU)
  have hunif : TendstoUniformly g e (U : Filter ι) :=
    he.tendstoUniformly_of_distortion_and_pointwise hpoint hdistU
  have hsurj : Function.Surjective e := fun y ↦
    he.continuous.mem_range_of_uniform_limit_and_approximation hunif fun ε hε ↦ by
      apply Eventually.frequently
      filter_upwards [hU (hD.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))] with i hi
      obtain ⟨x, hx⟩ := (isCorrespondence_iff.mp (hC i)).2 y
      exact ⟨x, by simpa [dist_comm] using
        abs_dist_sub_dist_lt_of_distortion_lt hx (hg i x) hi⟩
  exact ⟨U, hU, ⟨⟨Equiv.ofBijective e ⟨he.injective, hsurj⟩, he⟩, hunif⟩⟩

end TauCeti
