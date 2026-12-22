/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.Interval.Basic

/-!
# Paths read linearly in a real coordinate

Let `g : X → ℝ` restrict to an embedding of a set `W` into `ℝ`, as a local coordinate of a
one-dimensional space does on its domain. Then every closed interval `[a, b]` in the image
`g '' W` is crossed by a path in `W` along which `g` is affine in the parameter
(`Topology.IsEmbedding.exists_path_apply_eq`): the inverse of `g` on `[a, b]`. When the embedding
is open, so that `g '' W` is open, a nonempty compact preconnected subset of `W` is crossed by
such a path running from below to above it in the coordinate
(`Topology.IsOpenEmbedding.exists_path_forall_lt_and_lt`).

## Main results

* `Topology.IsEmbedding.exists_path_apply_eq`: a path in `W` along which the coordinate runs
  linearly across `[a, b]`.
* `Topology.IsOpenEmbedding.exists_path_forall_lt_and_lt`: a path in `W` crossing a compact
  preconnected subset of `W` upwards in the coordinate.
-/

public section

open Set unitInterval

namespace Topology

variable {X : Type*} [TopologicalSpace X] {W : Set X} {g : X → ℝ}

/-- If `g` restricts to an embedding of `W` into `ℝ` whose image contains `[a, b]`, then `[a, b]`
is crossed by a path in `W` read linearly in `g`: `g (γ t) = a + t * (b - a)`. -/
theorem IsEmbedding.exists_path_apply_eq (hj : IsEmbedding (W.domRestrict g)) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ g '' W) :
    ∃ γ : C(I, X), (∀ t, γ t ∈ W) ∧ ∀ t : I, g (γ t) = a + t * (b - a) := by
  have hmem (t : I) : a + t * (b - a) ∈ range (W.domRestrict g) := by
    rw [range_domRestrict]
    refine hsub ⟨?_, ?_⟩ <;> nlinarith [t.property.1, t.property.2]
  let γW : C(I, W) := ⟨fun t ↦ hj.toHomeomorph.symm ⟨_, hmem t⟩, by fun_prop⟩
  refine ⟨⟨fun t ↦ (γW t : X), by fun_prop⟩, fun t ↦ (γW t).property, fun t ↦ ?_⟩
  have h := congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨_, hmem t⟩)
  rwa [IsEmbedding.toHomeomorph_apply_coe, domRestrict_apply] at h

/-- If `g` restricts to an open embedding of `W` into `ℝ`, a nonempty compact preconnected subset
`K` of `W` is crossed by a path in `W` running from below to above all of `K` in `g`. -/
theorem IsOpenEmbedding.exists_path_forall_lt_and_lt (hj : IsOpenEmbedding (W.domRestrict g))
    {K : Set X} (hK : IsCompact K) (hKp : IsPreconnected K) (hKne : K.Nonempty) (hKW : K ⊆ W) :
    ∃ γ : C(I, X), (∀ t, γ t ∈ W) ∧ ∀ y ∈ K, g (γ 0) < g y ∧ g y < g (γ 1) := by
  have hg : ContinuousOn g W := continuousOn_iff_continuous_domRestrict.2 hj.continuous
  have himg : IsOpen (g '' W) := range_domRestrict (s := W) g ▸ hj.isOpen_range
  have hgK : IsCompact (g '' K) := hK.image_of_continuousOn (hg.mono hKW)
  obtain ⟨a, ha, haL⟩ := hgK.exists_isLeast (hKne.image g)
  obtain ⟨b, hb, hbG⟩ := hgK.exists_isGreatest (hKne.image g)
  have hab : a ≤ b := haL hb
  have hIcc : uIcc a b ⊆ g '' W := by
    rw [uIcc_of_le hab]
    exact ((hKp.image g (hg.mono hKW)).Icc_subset ha hb).trans (image_mono hKW)
  -- Enlarge `[a, b]` inside the open set `g '' W` to an interval `[c, d]` with `c < a`, `b < d`.
  obtain ⟨c₀, d₀, habcd, hcdW⟩ := himg.exists_Ioo_subset_of_uIcc_subset hIcc
  obtain ⟨c, d, hKcd, hcd⟩ := hgK.exists_Icc_between (hKne.image g) fun y hy ↦
    habcd (by rw [uIcc_of_le hab]; exact ⟨haL hy, hbG hy⟩)
  obtain ⟨γ, hγ, hγg⟩ :=
    hj.isEmbedding.exists_path_apply_eq ((hKcd ha).1.trans (hKcd ha).2).le (hcd.trans hcdW)
  refine ⟨γ, hγ, fun y hy ↦ ?_⟩
  rw [hγg, hγg]
  simpa using hKcd (mem_image_of_mem g hy)

end Topology
