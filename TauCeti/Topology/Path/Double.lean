/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.GlueData.Double
import Mathlib.Topology.Order.IntermediateValue

/-!
# No arc joins the two copies of a point of a linear order

Let `X` be a linearly ordered space whose topology makes the order relation closed
(`OrderClosedTopology`), and let `D` be the double of `X` along an open subset `U`, that is, two
copies of `X` glued along `U` by the identity (`TauCeti.doubleGlueData`). No arc of `D`, that is, no
injective path, joins the two copies of a point of `X`. In the line with two origins, for example,
no arc joins the two origins, although a path does. In particular the theorem that a path between
distinct points contains an arc between them, `Path.exists_injective_path_range_subset`, needs its
separation hypothesis.

An arc that changes copies does so over a point of `U`, where the fold map `D → X` is injective.
Since the folded arc is a loop in a linear order, the intermediate value theorem makes it pass twice
over some point of `U`.

## Main results

* `Path.not_injective_doubleGlueData`: in the double of a linearly ordered space with closed order
  relation, no arc joins two copies of the same point.
-/

public section

open Function Set TopologicalSpace Topology unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {U : Opens X} {x : X}

/-- **In the double of a linearly ordered space, no arc joins two copies of the same point.** The
topology is assumed to make the order relation closed. For the double of the real line along the
complement of `0` this is the statement that no arc joins the origins of the line with two
origins. -/
theorem _root_.Path.not_injective_doubleGlueData [LinearOrder X] [OrderClosedTopology X]
    {i j : (doubleGlueData X U).J}
    (δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j x)) :
    ¬ Injective δ := by
  intro hδ
  have hij : i ≠ j := by
    rintro rfl
    exact zero_ne_one (hδ (δ.source.trans δ.target.symm))
  have hγ : Continuous fun t ↦ doubleFold U (δ t) := (doubleFold U).continuous.comp δ.continuous
  have h0 : doubleFold U (δ 0) = x := by simp
  have h1 : doubleFold U (δ 1) = x := by simp
  -- The folded path passes at most once over each point of `U`.
  have huniq {s t : I} (ht : doubleFold U (δ t) ∈ U)
      (hst : doubleFold U (δ s) = doubleFold U (δ t)) : s = t :=
    hδ (injOn_doubleFold (mem_preimage.2 (hst ▸ ht)) ht hst)
  have hx : x ∉ U := fun hx ↦ zero_ne_one (huniq (h1.symm ▸ hx) (h0.trans h1.symm))
  -- The path `δ` changes copies, so it passes over a point of `U`, at a parameter `c`.
  obtain ⟨c, ⟨(y : X), hy⟩, (z : X), hz⟩ := nonempty_inter
    (((doubleGlueData X U).ι_isOpenEmbedding i).isOpen_range.preimage δ.continuous)
    (((doubleGlueData X U).ι_isOpenEmbedding j).isOpen_range.preimage δ.continuous)
    (by rw [← preimage_union, doubleGlueData_range_ι_union_range_ι hij, preimage_univ])
    ⟨0, x, δ.source.symm⟩ ⟨1, x, δ.target.symm⟩
  have hc : doubleFold U (δ c) ∈ U := by
    rw [← hy, doubleFold_ι]
    exact (doubleGlueData_ι_eq_iff.1 (hy.trans hz.symm)).2.resolve_left hij
  have hc0 : 0 < c := unitInterval.pos_iff_ne_zero.2 (by rintro rfl; exact hx (h0 ▸ hc))
  -- It stays over `U` on an interval `[a, c]` with `a < c`.
  obtain ⟨l, hl, hlc⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hc0).1
    (mem_nhdsWithin_of_mem_nhds ((U.isOpen.preimage hγ).mem_nhds hc))
  obtain ⟨a, hla, hac⟩ := exists_between (mem_Iio.1 hl)
  have hU {t : I} (ht : t ∈ uIcc a c) : doubleFold U (δ t) ∈ U := by
    rw [uIcc_of_le hac.le] at ht
    exact hlc ⟨hla.trans_le ht.1, ht.2⟩
  -- One of `x` and the points below the parameters `a` and `c` lies between the other two. In each
  -- case the intermediate value theorem gives a second parameter over a point of `U`, or `x ∈ U`.
  have hivt (s t : I) := intermediate_value_uIcc (a := s) (b := t) hγ.continuousOn
  have hbetween : x ∈ uIcc (doubleFold U (δ a)) (doubleFold U (δ c)) ∨
      doubleFold U (δ c) ∈ uIcc (doubleFold U (δ 0)) (doubleFold U (δ a)) ∨
      doubleFold U (δ a) ∈ uIcc (doubleFold U (δ c)) (doubleFold U (δ 1)) := by
    rw [h0, h1]
    simp only [mem_uIcc]
    grind
  rcases hbetween with h | h | h
  · obtain ⟨t, ht, htx⟩ := hivt a c h
    exact hx (htx ▸ hU ht)
  · obtain ⟨t, ht, htc⟩ := hivt 0 a h
    rw [uIcc_of_le nonneg', huniq hc htc] at ht
    exact hac.not_ge ht.2
  · obtain ⟨t, ht, hta⟩ := hivt c 1 h
    rw [uIcc_of_le le_one', huniq (hU left_mem_uIcc) hta] at ht
    exact hac.not_ge ht.1

end TauCeti
