/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Continuity and discontinuities of monotone functions

If a monotone function on a linearly ordered space with an order-closed topology takes the same
value at two points surrounding `y`, then it is constant on an open interval around `y` and hence
continuous at `y`. Consequently, a monotone function can be discontinuous at at most two points
within any single fiber, and a monotone function into a locally finite order has only finitely many
discontinuities on each closed bounded interval (without assuming right- or left-continuity).

A function `f` into a dense order that is strictly increasing on a set `s` is continuous at each
interior point of `s` whose value is an interior point of `f '' s`. So `f` has only finitely many
discontinuities on `s` if all but finitely many points of `s` and of `f '' s` are interior points.

On a dense order, a monotone function is strictly increasing as soon as it is so on a dense set
(`Dense.strictMono_of_monotone`). For a countable dense set this makes strict monotonicity a
countable condition. A continuous function is monotone, or antitone, as soon as it is so on a dense
set (`Dense.monotone_of_continuous`, `Dense.antitone_of_continuous`).
-/

public section

open Filter Set
open scoped Topology

/-- On a dense order, a monotone function that is strictly increasing on a dense set is strictly
increasing. No continuity is required. -/
theorem Dense.strictMono_of_monotone {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [DenselyOrdered α] [Preorder β] {f : α → β} {s : Set α} (hs : Dense s)
    (hf : Monotone f) (hfs : StrictMonoOn f s) : StrictMono f := by
  intro a b hab
  obtain ⟨p, hp, hap, hpb⟩ := hs.exists_between hab
  obtain ⟨q, hq, hpq, hqb⟩ := hs.exists_between hpb
  exact (hf hap.le).trans_lt ((hfs hp hq hpq).trans_le (hf hqb.le))

/-- A continuous function on a linearly ordered space is monotone if it is monotone on a dense set.
The order of the space need not be dense. -/
theorem Dense.monotone_of_continuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [Preorder β] [TopologicalSpace β] [OrderClosedTopology β] {f : α → β}
    {s : Set α} (hs : Dense s) (hf : Continuous f) (hfs : MonotoneOn f s) : Monotone f := by
  refine monotone_iff_forall_lt.2 fun a b hab ↦ ?_
  have : (𝓝[s ×ˢ s] (a, b)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hs.prod hs (a, b))
  refine le_of_tendsto_of_tendsto (b := 𝓝[s ×ˢ s] (a, b))
    (((hf.comp continuous_fst).tendsto (a, b)).mono_left nhdsWithin_le_nhds)
    (((hf.comp continuous_snd).tendsto (a, b)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_snd).mem_nhds hab)]
    with p hp hlt
  exact hfs hp.1 hp.2 hlt.le

/-- A continuous function on a linearly ordered space is antitone if it is antitone on a dense
set. -/
theorem Dense.antitone_of_continuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [Preorder β] [TopologicalSpace β] [OrderClosedTopology β] {f : α → β}
    {s : Set α} (hs : Dense s) (hf : Continuous f) (hfs : AntitoneOn f s) : Antitone f :=
  hs.monotone_of_continuous (β := βᵒᵈ) hf hfs

namespace Monotone

/-- If a monotone function on a linearly ordered space with an order-closed topology takes equal
values strictly to the left and right of `y`, then it is continuous at `y`. -/
theorem continuousAt_of_lt_of_eq {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [PartialOrder β] [TopologicalSpace β] {f : α → β}
    (hf : Monotone f) {x y z : α} (hxy : x < y) (hyz : y < z) (hxz : f x = f z) :
    ContinuousAt f y := by
  have hxy' : f x = f y := le_antisymm (hf hxy.le) (hxz ▸ hf hyz.le)
  refine (continuousAt_const (y := f y)).congr ?_
  filter_upwards [Ioo_mem_nhds hxy hyz] with w hw
  exact le_antisymm (hxy'.symm.trans_le (hf hw.1.le))
    ((hf hw.2.le).trans_eq (hxz.symm.trans hxy'))

/-- A monotone function on a linearly ordered space with an order-closed topology has only finitely
many discontinuities (in fact at most two) in each fiber `f ⁻¹' {c}`. -/
theorem finite_setOf_not_continuousAt_and_eq {α β : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [PartialOrder β]
    [TopologicalSpace β] {f : α → β} (hf : Monotone f) (c : β) :
    {x | ¬ ContinuousAt f x ∧ f x = c}.Finite := by
  let S := {x | ¬ ContinuousAt f x ∧ f x = c}
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · simp [S, hS]
  · have hL : (S ∩ Iio x₀).Subsingleton := fun u hu v hv ↦ by
      by_contra huv
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact hv.1.1 (hf.continuousAt_of_lt_of_eq hlt hv.2 (hu.1.2.trans hx₀.2.symm))
      · exact hu.1.1 (hf.continuousAt_of_lt_of_eq hlt hu.2 (hv.1.2.trans hx₀.2.symm))
    have hR : (S ∩ Ioi x₀).Subsingleton := fun u hu v hv ↦ by
      by_contra huv
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact hu.1.1 (hf.continuousAt_of_lt_of_eq hu.2 hlt (hx₀.2.trans hv.1.2.symm))
      · exact hv.1.1 (hf.continuousAt_of_lt_of_eq hv.2 hlt (hx₀.2.trans hu.1.2.symm))
    refine ((hL.finite.union hR.finite).insert x₀).subset fun u hu ↦ ?_
    rcases lt_trichotomy u x₀ with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨hu, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hu, hgt⟩)

/-- A monotone function into a locally finite order has only finitely many discontinuities on each
closed bounded interval. Right continuity is not required. -/
theorem finite_Icc_not_continuousAt {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [PartialOrder β] [LocallyFiniteOrder β] [TopologicalSpace β]
    {f : α → β} (hf : Monotone f) (a b : α) :
    {x ∈ Icc a b | ¬ ContinuousAt f x}.Finite := by
  rcases le_or_gt a b with _ | hba
  · refine ((Set.finite_Icc (f a) (f b)).biUnion fun c _ ↦
        hf.finite_setOf_not_continuousAt_and_eq c).subset ?_
    rintro x ⟨hx, hnc⟩
    exact mem_biUnion ⟨hf hx.1, hf hx.2⟩ ⟨hnc, rfl⟩
  · simp [Icc_eq_empty_of_lt hba]

end Monotone

/-- If `f` is strictly increasing on `s`, and all but finitely many points of `s` and of `f '' s`
are interior points, then `f` is continuous at all but finitely many points of `s`. -/
theorem StrictMonoOn.finite_setOf_not_continuousAt {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] {f : α → β} {s : Set α} (hf : StrictMonoOn f s)
    (hs : (s \ interior s).Finite) (hfs : (f '' s \ interior (f '' s)).Finite) :
    {x ∈ s | ¬ ContinuousAt f x}.Finite := by
  have hpre : (s ∩ f ⁻¹' (f '' s \ interior (f '' s))).Finite :=
    .of_finite_image (hfs.subset (image_subset_iff.2 inter_subset_right))
      (hf.injOn.mono inter_subset_left)
  refine (hs.union hpre).subset fun x ⟨hx, hcont⟩ => ?_
  by_contra h
  simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_preimage, not_or, not_and, not_not] at h
  exact hcont <| hf.continuousAt_of_image_mem_nhds (mem_interior_iff_mem_nhds.1 (h.1 hx))
    (mem_interior_iff_mem_nhds.1 (h.2 hx (mem_image_of_mem f hx)))
