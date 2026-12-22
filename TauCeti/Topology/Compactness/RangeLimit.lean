/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The image of a limit of maps from a compact space

Let `X` be a compact space, `Y` a Hausdorff space and `f j : X → Y` a family of continuous maps,
indexed by a nonempty directed preorder, whose images decrease. If the `f j` converge continuously
to `g`, then the image of `g` is the intersection of the images of the `f j`. This identifies the
intersection of a decreasing sequence of images, such as a sequence of compact lattices, with the
image of a limit map.

## Main results

* `TauCeti.range_eq_iInter_range_of_tendsto_prod_nhds`: the statement for continuous convergence.
* `TauCeti.range_eq_iInter_range_of_tendsto`: the statement for convergence in a type of maps with
  jointly continuous evaluation, such as `C(X, Y)` for a locally compact pair `X`, `Y`.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {ι X Y : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Let `f j` be continuous maps from a compact space to a Hausdorff space, indexed by a nonempty
directed preorder, with decreasing images. If `f j x'` tends to `g x` as `j` grows and `x'` tends
to `x`, for every `x`, then the image of `g` is the intersection of the images of the `f j`. -/
theorem range_eq_iInter_range_of_tendsto_prod_nhds {f : ι → X → Y} {g : X → Y}
    (hf : ∀ j, Continuous (f j)) (hanti : Antitone fun j ↦ range (f j))
    (hfg : ∀ x, Tendsto (fun p : ι × X ↦ f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    range g = ⋂ j, range (f j) := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine mem_iInter.2 fun i ↦ (isCompact_range (hf i)).isClosed.mem_of_tendsto
      ((hfg x).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_
    filter_upwards [eventually_ge_atTop i] with j hij
    exact hanti hij (mem_range_self x)
  · intro y hy
    choose x hx using mem_iInter.1 hy
    let U : Ultrafilter ι := Ultrafilter.of atTop
    obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
    have hlim : Tendsto (fun j ↦ f j (x j)) U (𝓝 (g a)) :=
      (hfg a).comp ((tendsto_id'.2 (Ultrafilter.of_le _)).prodMk ha)
    simp only [hx] at hlim
    exact ⟨a, tendsto_nhds_unique hlim tendsto_const_nhds⟩

/-- Let `f j` be maps from a compact space to a Hausdorff space, indexed by a nonempty directed
preorder, with decreasing images. If `f` tends to `g` in a type of maps whose evaluation is jointly
continuous, then the image of `g` is the intersection of the images of the `f j`. -/
theorem range_eq_iInter_range_of_tendsto {F : Type*} [FunLike F X Y] [TopologicalSpace F]
    [ContinuousEval F X Y] {f : ι → F} {g : F} (hanti : Antitone fun j ↦ range (f j))
    (hfg : Tendsto f atTop (𝓝 g)) :
    range g = ⋂ j, range (f j) := by
  refine range_eq_iInter_range_of_tendsto_prod_nhds (fun j ↦ map_continuous (f j)) hanti fun x ↦ ?_
  exact (continuous_eval.tendsto (g, x)).comp
    (nhds_prod_eq (x := g) (y := x) ▸ hfg.prodMap tendsto_id)

end TauCeti
