/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.StoppingWords

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap

/-!
# The open set condition

An iterated function system `F : TauCeti.IFS ι X` satisfies the *open set condition*
(`TauCeti.IFS.OpenSetCondition`) if there is a nonempty open set `U` that each map sends into
itself and whose images `F i '' U` are pairwise disjoint. This is the separation hypothesis under
which the attractor of a similarity system has positive Hausdorff measure in its similarity
dimension (the theorem of Moran and Hutchinson).

This file proves the facts about the condition that hold in every metric space.

* A nonempty set `U` that each map sends into itself has an attractor in its closure
  (`TauCeti.IFS.IsAttractor.subset_closure_of_mapsTo`): along every sequence of indices, the images
  of a point of `U` stay in `U` and converge to the point of the attractor that the sequence codes.
* If the open set condition holds and the system has an attractor, it holds with a bounded open
  set (`TauCeti.IFS.IsAttractor.exists_isBounded_of_openSetCondition`), namely the part of `U`
  within distance `1` of the attractor.
* If the maps are injective on `U`, the images of `U` under two words neither of which is a
  prefix of the other are disjoint (`TauCeti.IFS.disjoint_wordMap_image`). In particular the images
  of `U` under the stopping words of a scale are pairwise disjoint
  (`TauCeti.IFS.pairwiseDisjoint_stoppingWords_wordMap_image`): this is the family of images of
  comparable size on which the volume argument of the theorem of Moran and Hutchinson runs.
* If the images `F i '' K` of an attractor are pairwise disjoint (the strong separation condition),
  the open set condition holds (`TauCeti.IFS.IsAttractor.openSetCondition_of_pairwise_disjoint`):
  a small open neighbourhood of `K` serves as `U`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.2(1) and 5.2(2)(a).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Definition 2.2.1.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K U : Set X}

variable (F) in
/-- An iterated function system satisfies the *open set condition* if some nonempty open set `U`
is sent into itself by every map, with pairwise disjoint images `F i '' U` (Hutchinson 1981,
5.2(1); Bishop and Peres, Definition 2.2.1, where `U` is also bounded). -/
def OpenSetCondition : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (∀ i, MapsTo (F i) U U) ∧
    Pairwise (Disjoint on fun i ↦ F i '' U)

theorem openSetCondition_iff :
    F.OpenSetCondition ↔ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (∀ i, MapsTo (F i) U U) ∧
      Pairwise (Disjoint on fun i ↦ F i '' U) :=
  Iff.rfl

/-- If every map is injective on `U` and sends it into itself, with pairwise disjoint images
`F i '' U`, then the images of `U` under two words neither of which is a prefix of the other are
disjoint. -/
theorem disjoint_wordMap_image (hinj : ∀ i, InjOn (F i) U) (hU : ∀ i, MapsTo (F i) U U)
    (hdisj : Pairwise (Disjoint on fun i ↦ F i '' U)) {v w : List ι} (hvw : ¬v <+: w)
    (hwv : ¬w <+: v) : Disjoint (F.wordMap v '' U) (F.wordMap w '' U) := by
  induction v generalizing w with
  | nil => exact absurd (List.nil_prefix (l := w)) hvw
  | cons i v ih =>
    cases w with
    | nil => exact absurd (List.nil_prefix (l := i :: v)) hwv
    | cons j w =>
      rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
      by_cases hij : i = j
      · subst hij
        simp only [List.cons_prefix_cons, true_and] at hvw hwv
        rw [disjoint_iff_inter_eq_empty, ← (hinj i).image_inter
          (mapsTo_wordMap hU v).image_subset (mapsTo_wordMap hU w).image_subset,
          (ih hvw hwv).inter_eq, image_empty]
      · exact (hdisj hij).mono (image_mono (mapsTo_wordMap hU v).image_subset)
          (image_mono (mapsTo_wordMap hU w).image_subset)

/-- If every map is injective on `U` and sends it into itself, with pairwise disjoint images
`F i '' U`, then at every scale the images of `U` under the stopping words are pairwise disjoint. -/
theorem pairwiseDisjoint_stoppingWords_wordMap_image (hinj : ∀ i, InjOn (F i) U)
    (hU : ∀ i, MapsTo (F i) U U) (hdisj : Pairwise (Disjoint on fun i ↦ F i '' U)) (ρ : ℝ≥0) :
    (F.stoppingWords ρ).PairwiseDisjoint fun w ↦ F.wordMap w '' U := fun _ hv _ hw hvw ↦
  disjoint_wordMap_image hinj hU hdisj (fun h ↦ hvw (eq_of_prefix_of_mem_stoppingWords hv hw h))
    (fun h ↦ hvw (eq_of_prefix_of_mem_stoppingWords hw hv h).symm)

namespace IsAttractor

/-- **An attractor lies in the closure of every nonempty invariant set.** If every map of a system
with finitely many maps sends a nonempty set `U` into itself, then every attractor lies in the
closure of `U`. -/
theorem subset_closure_of_mapsTo [Finite ι] (hK : F.IsAttractor K) (hU₀ : U.Nonempty)
    (hU : ∀ i, MapsTo (F i) U U) : K ⊆ closure U := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := hK.exists_isCodingMap
  obtain ⟨u, hu⟩ := hU₀
  -- The point coded by `ω` is the limit of the images of `u` under the words `ω|n`, all in `U`.
  rw [← hπ.range_eq hK]
  rintro _ ⟨ω, rfl⟩
  exact mem_closure_of_tendsto (hπ.tendsto_wordMap ω u)
    (Eventually.of_forall fun n ↦ mapsTo_wordMap hU _ hu)

/-- **The open set condition with a bounded set.** If a system with finitely many maps and an
attractor `K` satisfies the open set condition, it does so with a bounded open set whose closure
contains `K`. -/
theorem exists_isBounded_of_openSetCondition [Finite ι] (hK : F.IsAttractor K)
    (h : F.OpenSetCondition) :
    ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ K ⊆ closure U ∧ (∀ i, MapsTo (F i) U U) ∧
      Pairwise (Disjoint on fun i ↦ F i '' U) := by
  obtain ⟨U, hUo, hU₀, hU, hdisj⟩ := h
  -- The neighbourhood `thickening 1 K` of the attractor is sent into itself by every map.
  have hT (i : ι) : MapsTo (F i) (thickening 1 K) (thickening 1 K) := fun x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
    refine mem_thickening_iff.2 ⟨F i k, hK.mapsTo i hk, ?_⟩
    calc dist (F i x) (F i k) ≤ F.ratio i * dist x k := (F.lipschitz i).dist_le_mul x k
      _ ≤ 1 * dist x k := by gcongr; exact_mod_cast F.ratio_le_one i
      _ < 1 := by rwa [one_mul]
  have hV (i : ι) : MapsTo (F i) (U ∩ thickening 1 K) (U ∩ thickening 1 K) :=
    (hU i).inter_inter (hT i)
  -- `U` meets the neighbourhood, since `K` is nonempty and lies in the closure of `U`.
  have hV₀ : (U ∩ thickening 1 K).Nonempty := by
    obtain ⟨k, hk⟩ := hK.nonempty
    obtain ⟨u, hu, hku⟩ := Metric.mem_closure_iff.1 (hK.subset_closure_of_mapsTo hU₀ hU hk) 1
      one_pos
    exact ⟨u, hu, mem_thickening_iff.2 ⟨k, hk, by rwa [dist_comm]⟩⟩
  exact ⟨U ∩ thickening 1 K, hUo.inter isOpen_thickening,
    hK.isCompact.isBounded.thickening.subset inter_subset_right,
    hK.subset_closure_of_mapsTo hV₀ hV, hV,
    fun i j hij ↦ (hdisj hij).mono (image_mono inter_subset_left)
      (image_mono inter_subset_left)⟩

/-- **The strong separation condition implies the open set condition.** If the images `F i '' K`
of an attractor under a system with finitely many maps are pairwise disjoint, the open set
condition holds, with a small open neighbourhood of `K` as the open set (Hutchinson 1981,
5.2(2)(a)). -/
theorem openSetCondition_of_pairwise_disjoint [Finite ι] (hK : F.IsAttractor K)
    (hdisj : Pairwise (Disjoint on fun i ↦ F i '' K)) : F.OpenSetCondition := by
  -- Small enough thickenings of distinct images are disjoint, for all pairs at once.
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening δ (F i '' K)) (thickening δ (F j '' K)) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    obtain ⟨δ, hδ, h⟩ := (hdisj hij).exists_thickenings (hK.isCompact.image (F.continuous i))
      (hK.isCompact.image (F.continuous j)).isClosed
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε _
    exact h.mono (thickening_mono hε.2 _) (thickening_mono hε.2 _)
  obtain ⟨δ, hδ, hδ₀⟩ := (hev.and self_mem_nhdsWithin).exists
  -- The map `F i` sends the `δ`-thickening of `K` into the `δ`-thickening of `F i '' K`.
  have himage (i : ι) : F i '' thickening δ K ⊆ thickening δ (F i '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
    refine mem_thickening_iff.2 ⟨F i k, mem_image_of_mem _ hk, ?_⟩
    calc dist (F i x) (F i k) ≤ F.ratio i * dist x k := (F.lipschitz i).dist_le_mul x k
      _ ≤ 1 * dist x k := by gcongr; exact_mod_cast F.ratio_le_one i
      _ < δ := by rwa [one_mul]
  obtain ⟨k, hk⟩ := hK.nonempty
  exact ⟨thickening δ K, isOpen_thickening, ⟨k, self_subset_thickening hδ₀ K hk⟩,
    fun i ↦ mapsTo_iff_image_subset.2 <|
      (himage i).trans (thickening_subset_of_subset δ (hK.image_subset i)),
    fun i j hij ↦ (hδ i j hij).mono (himage i) (himage j)⟩

end IsAttractor

end TauCeti.IFS
