/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.VectorBundle.Thom.Space

/-!
# The collapse onto a Thom space

Let `E → B` be a bundle with normed fibres and let `j : D(E) → X` be a map from its unit disc bundle
to a space `X`, for instance the closed disc bundle of a tubular neighbourhood of a submanifold.
Suppose that `j` is injective. Collapsing everything outside the open disc bundle gives the **Thom
collapse** `X → Th(E)` (`TauCeti.thomSpaceCollapse`): it sends `j v` to the class of `v` in
`Th(E) = D(E)/S(E)`, and every point outside `j(D(E))` to the basepoint.

It is continuous when `j` is a closed embedding and the image of the open disc bundle is open in `X`
(`Topology.IsClosedEmbedding.continuous_thomSpaceCollapse`). If the disc bundle `D(E)` is compact
and the fibre norm is continuous on the total space, these conditions hold for the restriction to
`D(E)` of an open embedding of the whole total space into a Hausdorff space
(`Continuous.isClosedEmbedding_comp_val_discBundle`, `IsOpenMap.isOpen_image_norm_lt_one`). For
instance, `D(E)` is compact for a finite-rank vector bundle with a continuous inner product over a
compact base (`TauCeti.compactSpace_discBundle`). Applied to the inclusion of `X` into its one-point
compactification, this gives the collapse `OnePoint X → Th(E)`, which is continuous at infinity as
well (`Topology.IsOpenEmbedding.continuous_thomSpaceCollapse_onePoint`); for `X = ℝᴺ` it is a map
from the `N`-sphere.

No linear structure is used on the fibres. For a trivial bundle, the collapse onto the one-point
compactification of the total space is `TauCeti.thomCollapse`. The extension by the basepoint and
its evaluation lemmas are modelled on `TauCeti.onePointCollapse`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18 (the Thom space and the collapse of the complement of a
  tubular neighbourhood).
-/

public section

noncomputable section

open Bundle Function Set Topology
open scoped OnePoint

universe u v

namespace TauCeti

variable {B : Type u} {F : Type*} {E : B → Type u} [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type v}

/-- The **Thom collapse** along a map `j : D(E) → X`: every point outside the image of `j` goes to
the basepoint of the Thom space `D(E)/S(E)` and, if `j` is injective, the point `j v` goes to the
class of `v`. It is continuous when `j` is a closed embedding which maps the open disc bundle onto
an open set (`Topology.IsClosedEmbedding.continuous_thomSpaceCollapse`). -/
def thomSpaceCollapse (j : discBundle F E → X) : X → thomSpace F E :=
  extend j (thomSpaceπ F E) fun _ ↦ thomSpaceBasepoint F E

variable {j : discBundle F E → X}

@[simp]
theorem _root_.Function.Injective.thomSpaceCollapse_apply (hj : Injective j) (v : discBundle F E) :
    thomSpaceCollapse j (j v) = thomSpaceπ F E v :=
  hj.extend_apply _ _ v

@[simp]
theorem thomSpaceCollapse_of_notMem_range {x : X} (hx : x ∉ range j) :
    thomSpaceCollapse j x = thomSpaceBasepoint F E :=
  extend_apply' _ _ x hx

/-- The Thom collapse sends exactly the points outside the open disc bundle to the basepoint. -/
theorem _root_.Function.Injective.thomSpaceCollapse_eq_basepoint_iff (hj : Injective j) {x : X} :
    thomSpaceCollapse j x = thomSpaceBasepoint F E ↔
      x ∉ j '' {v | ‖(v : TotalSpace F E).snd‖ < 1} := by
  by_cases hx : x ∈ range j
  · obtain ⟨v, rfl⟩ := hx
    rw [hj.thomSpaceCollapse_apply, thomSpaceπ_eq_basepoint_iff, hj.mem_set_image]
    exact ⟨fun h ↦ (mem_sphereBundle.1 h).ge.not_gt, fun h ↦
      mem_sphereBundle.2 ((mem_discBundle.1 v.property).antisymm (not_lt.1 h))⟩
  · simp only [thomSpaceCollapse_of_notMem_range hx, true_iff]
    exact fun h ↦ hx (image_subset_range _ _ h)

/-- The Thom collapse is injective on the open disc bundle: it sends `x` to the class of a vector
`v` of norm less than one exactly when `x = j v`. -/
theorem _root_.Function.Injective.thomSpaceCollapse_eq_thomSpaceπ_iff (hj : Injective j) {x : X}
    {v : discBundle F E} (hv : ‖(v : TotalSpace F E).snd‖ < 1) :
    thomSpaceCollapse j x = thomSpaceπ F E v ↔ x = j v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hj.thomSpaceCollapse_apply v⟩
  have hvS : (v : TotalSpace F E) ∉ sphereBundle F E := fun h ↦ hv.ne (mem_sphereBundle.1 h)
  by_cases hx : x ∈ range j
  · obtain ⟨w, rfl⟩ := hx
    rw [hj.thomSpaceCollapse_apply, thomSpaceπ_eq_iff] at h
    exact congrArg j (h.resolve_right fun h ↦ hvS h.2)
  · rw [thomSpaceCollapse_of_notMem_range hx] at h
    exact absurd ((thomSpaceπ_eq_basepoint_iff F E v).1 h.symm) hvS

/-- Collapsing in a larger space restricts to the collapse in the smaller one. In particular the
collapse from the one-point compactification of `X` restricts to the collapse from `X`. -/
theorem _root_.Function.Injective.thomSpaceCollapse_comp_apply {Y : Type*} {g : X → Y}
    (hg : Injective g) (hj : Injective j) (x : X) :
    thomSpaceCollapse (g ∘ j) (g x) = thomSpaceCollapse j x := by
  unfold thomSpaceCollapse
  rw [hj.extend_comp hg, hg.extend_apply, comp_def]

/-- The Thom collapse from the one-point compactification sends infinity to the basepoint. -/
@[simp]
theorem thomSpaceCollapse_infty : thomSpaceCollapse (fun v ↦ (j v : OnePoint X)) ∞ =
    thomSpaceBasepoint F E :=
  thomSpaceCollapse_of_notMem_range fun ⟨_, h⟩ ↦ OnePoint.coe_ne_infty _ h

variable [TopologicalSpace X]

/-- **The Thom collapse is continuous** when `j` is a closed embedding of the disc bundle for which
the image of the open disc bundle is open. -/
theorem _root_.Topology.IsClosedEmbedding.continuous_thomSpaceCollapse (hj : IsClosedEmbedding j)
    (hopen : IsOpen (j '' {v | ‖(v : TotalSpace F E).snd‖ < 1})) :
    Continuous (thomSpaceCollapse j) := by
  -- The collapse is continuous on the closed image of `D(E)`, and constant on the closed
  -- complement of the image of the open disc bundle.
  have hrange : ContinuousOn (thomSpaceCollapse j) (range j) := by
    rw [← image_univ, hj.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact (thomSpaceπ F E).hom.continuous.congr fun v ↦
      (hj.injective.thomSpaceCollapse_apply v).symm
  have hcompl : ContinuousOn (thomSpaceCollapse j)
      (j '' {v | ‖(v : TotalSpace F E).snd‖ < 1})ᶜ :=
    continuousOn_const.congr fun _ hx ↦ hj.injective.thomSpaceCollapse_eq_basepoint_iff.2 hx
  rw [← continuousOn_univ]
  refine (hrange.union_of_isClosed hcompl hj.isClosed_range hopen.isClosed_compl).mono fun x _ ↦ ?_
  by_cases hx : x ∈ range j
  · exact Or.inl hx
  · exact Or.inr fun h ↦ hx (image_subset_range _ _ h)

/-! ### Tubes -/

section Tube

variable {Φ : TotalSpace F E → X}

/-- **The Thom collapse of a tube.** For an open embedding `Φ` of the total space of a bundle with
compact unit disc bundle and continuous fibre norm into a Hausdorff space `X`, the collapse of the
complement of the open disc bundle is a continuous map `X → Th(E)`. -/
theorem _root_.Topology.IsOpenEmbedding.continuous_thomSpaceCollapse [ContinuousFiberNorm F E]
    [CompactSpace (discBundle F E)] [T2Space X] (hΦ : IsOpenEmbedding Φ) :
    Continuous (thomSpaceCollapse fun v : discBundle F E ↦ Φ v) :=
  (hΦ.continuous.isClosedEmbedding_comp_val_discBundle hΦ.injective).continuous_thomSpaceCollapse
    hΦ.isOpenMap.isOpen_image_norm_lt_one

/-- **The Thom collapse from the one-point compactification.** An open embedding `Φ` of the total
space of a bundle with compact unit disc bundle and continuous fibre norm into a Hausdorff space `X`
gives a continuous map `OnePoint X → Th(E)`, which sends infinity to the basepoint. The space `X`
need not be locally compact, so `OnePoint X` need not be Hausdorff. -/
theorem _root_.Topology.IsOpenEmbedding.continuous_thomSpaceCollapse_onePoint
    [ContinuousFiberNorm F E] [CompactSpace (discBundle F E)] [T2Space X] (hΦ : IsOpenEmbedding Φ) :
    Continuous (thomSpaceCollapse fun v : discBundle F E ↦ (Φ v : OnePoint X)) := by
  have hj := hΦ.continuous.isClosedEmbedding_comp_val_discBundle hΦ.injective
  refine IsClosedEmbedding.continuous_thomSpaceCollapse (.of_continuous_injective_isClosedMap
    (OnePoint.continuous_coe.comp hj.continuous) (OnePoint.coe_injective.comp hj.injective)
    fun s hs ↦ ?_) (OnePoint.isOpenEmbedding_coe.comp hΦ).isOpenMap.isOpen_image_norm_lt_one
  rw [← image_image (fun x : X ↦ (x : OnePoint X)) fun v : discBundle F E ↦ Φ v,
    OnePoint.isClosed_image_coe]
  exact ⟨hj.isClosedMap s hs, hs.isCompact.image hj.continuous⟩

end Tube

end TauCeti
