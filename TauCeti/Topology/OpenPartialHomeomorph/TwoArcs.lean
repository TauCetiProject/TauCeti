/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas


/-!
# A chart from two arcs meeting at a point

Let `α` and `β` be continuous paths in a Hausdorff space `Y` starting at the same point
`p = α 0 = β 0`, injective on `[0, 1/2]` and meeting nowhere else on that interval. Running along
`β` backwards and then along `α` is a continuous injection of `[-1/2, 1/2]` into `Y`, hence an
embedding, since the interval is compact. Suppose that the images of `(0, 1/2)` are open and that
the images of `[0, 1/2)` together form a neighbourhood of `p`. Then the image of `(-1/2, 1/2)` is
open, so `p` has an open neighbourhood homeomorphic to an open interval: it lies in the source of
an open partial homeomorphism from `Y` to `ℝ`
(`TauCeti.exists_openPartialHomeomorph_real_mem_source_of_arcs`).

This is how a point at which two one-dimensional pieces of a space end is recognised as an
interior point of a one-dimensional manifold, as at the corners of the boundary of a compactified
space of Morse trajectories of index difference three, where two faces meet.
-/

public section

open Set Topology

namespace TauCeti

/-- A path running along `β` backwards on `t ≤ 0` and along `α` on `t > 0` is injective on
`[-1/2, 1/2]` when `α` and `β` are injective on `[0, 1/2]`, start at the same point and meet
nowhere else there. -/
private theorem injOn_Icc_of_arcs {Y : Type*} {α β g : ℝ → Y} (hgn : ∀ t ≤ 0, g t = β (-t))
    (hgp : ∀ t, 0 < t → g t = α t) (h0 : β 0 = α 0) (hαi : InjOn α (Icc 0 (1 / 2)))
    (hβi : InjOn β (Icc 0 (1 / 2)))
    (hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t) :
    InjOn g (Icc (-(1 / 2)) (1 / 2)) := by
  -- A point of `β` that is a point of `α` is their common start.
  have hβα {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
      (hst : β s = α t) : s = 0 ∧ t = 0 := by
    rcases hs.1.eq_or_lt with rfl | hs₀
    · exact ⟨rfl, (hαi ⟨le_rfl, by norm_num⟩ ht (h0.symm.trans hst)).symm⟩
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact absurd (hβi ⟨le_rfl, by norm_num⟩ hs (h0.trans hst.symm)) hs₀.ne
    · exact absurd hst.symm (hαβ t ⟨ht₀, ht.2⟩ s ⟨hs₀, hs.2⟩)
  intro s hs t ht hst
  rcases le_or_gt s 0 with hs₀ | hs₀ <;> rcases le_or_gt t 0 with ht₀ | ht₀
  · rw [hgn s hs₀, hgn t ht₀] at hst
    exact neg_injective (hβi ⟨by linarith, by linarith [hs.1]⟩ ⟨by linarith, by linarith [ht.1]⟩
      hst)
  · rw [hgn s hs₀, hgp t ht₀] at hst
    exact absurd (hβα ⟨by linarith, by linarith [hs.1]⟩ ⟨ht₀.le, ht.2⟩ hst).2 ht₀.ne'
  · rw [hgp s hs₀, hgn t ht₀] at hst
    exact absurd (hβα ⟨by linarith, by linarith [ht.1]⟩ ⟨hs₀.le, hs.2⟩ hst.symm).2 hs₀.ne'
  · rw [hgp s hs₀, hgp t ht₀] at hst
    exact hαi ⟨hs₀.le, hs.2⟩ ⟨ht₀.le, ht.2⟩ hst

/-- **Two arcs meeting at an endpoint form a chart.** Let `α` and `β` be continuous paths in a
Hausdorff space `Y` with `β 0 = α 0`, injective on `[0, 1/2]`, such that `α s ≠ β t` for
`s, t ∈ (0, 1/2]`. If the images of `(0, 1/2)` under `α` and `β` are open, and the images of
`[0, 1/2)` together form a neighbourhood of `α 0`, then `α 0` lies in the source of an open partial
homeomorphism from `Y` to `ℝ`. Its inverse runs along `β` backwards on `(-1/2, 0]` and along `α` on
`[0, 1/2)`. -/
theorem exists_openPartialHomeomorph_real_mem_source_of_arcs {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {α β : ℝ → Y} (hα : Continuous α) (hβ : Continuous β) (h0 : β 0 = α 0)
    (hαi : InjOn α (Icc 0 (1 / 2))) (hβi : InjOn β (Icc 0 (1 / 2)))
    (hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t)
    (hαo : IsOpen (α '' Ioo 0 (1 / 2))) (hβo : IsOpen (β '' Ioo 0 (1 / 2)))
    (hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0)) :
    ∃ e : OpenPartialHomeomorph Y ℝ, α 0 ∈ e.source := by
  classical
  -- The glued path: `β` backwards on `t ≤ 0`, then `α`.
  let g : ℝ → Y := fun t ↦ if t ≤ 0 then β (-t) else α t
  have hgn {t : ℝ} (ht : t ≤ 0) : g t = β (-t) := by simp [g, ht]
  have hgp {t : ℝ} (ht : 0 < t) : g t = α t := by simp [g, ht.not_ge]
  have hgc : Continuous g :=
    Continuous.if_le (hβ.comp continuous_neg) hα continuous_id continuous_const
      fun t ht ↦ by rw [show t = 0 from ht]; simp [h0]
  -- It is injective on `[-1/2, 1/2]`: the two arcs meet only at their common start.
  have hgi := injOn_Icc_of_arcs (fun _ ↦ hgn) (fun _ ↦ hgp) h0 hαi hβi hαβ
  -- So it is an embedding of the compact interval, and of the open interval inside it.
  have hG : IsEmbedding ((Icc (-(1 / 2) : ℝ) (1 / 2)).domRestrict g) :=
    (hgc.comp continuous_subtypeVal).isClosedEmbedding (injOn_iff_injective.1 hgi) |>.isEmbedding
  have hG' : IsEmbedding ((Ioo (-(1 / 2) : ℝ) (1 / 2)).domRestrict g) :=
    hG.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)
  -- Its image of the open interval is open: away from `0` it is an open piece of one arc, and
  -- at `0` it contains the given neighbourhood of `α 0`.
  have hαI : α '' Ico 0 (1 / 2) ⊆ g '' Ioo (-(1 / 2)) (1 / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, (hgn le_rfl).trans (by rw [neg_zero, h0])⟩
    · exact ⟨t, ⟨by linarith, ht.2⟩, hgp ht₀⟩
  have hβI : β '' Ico 0 (1 / 2) ⊆ g '' Ioo (-(1 / 2)) (1 / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hgn (by linarith [ht.1])).trans
      (by rw [neg_neg])⟩
  have hopen : IsOpen (g '' Ioo (-(1 / 2)) (1 / 2)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_trichotomy t 0 with ht₀ | rfl | ht₀
    · rw [hgn ht₀.le]
      exact Filter.mem_of_superset (hβo.mem_nhds ⟨-t, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩)
        ((image_mono Ioo_subset_Ico_self).trans hβI)
    · rw [hgn le_rfl, neg_zero, h0]
      exact Filter.mem_of_superset hn (union_subset hαI hβI)
    · rw [hgp ht₀]
      exact Filter.mem_of_superset (hαo.mem_nhds ⟨t, ⟨ht₀, ht.2⟩, rfl⟩)
        ((image_mono Ioo_subset_Ico_self).trans hαI)
  have hO : IsOpenEmbedding ((Ioo (-(1 / 2) : ℝ) (1 / 2)).domRestrict g) :=
    ⟨hG', by rwa [range_domRestrict]⟩
  have : Nonempty (Ioo (-(1 / 2) : ℝ) (1 / 2)) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine ⟨(hO.toOpenPartialHomeomorph _).symm.trans
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]
  exact ⟨⟨0, by norm_num, by norm_num⟩, (hgn le_rfl).trans (by rw [neg_zero, h0])⟩

end TauCeti
