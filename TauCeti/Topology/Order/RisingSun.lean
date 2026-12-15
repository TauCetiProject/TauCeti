/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Riesz's rising sun lemma

Let `G` be a continuous function on a closed interval `[a, b]`. A point `x ∈ (a, b)` is
*shadowed* if some `y ∈ (x, b]` has `G x < G y`: seen from a sun rising at the far right, the
graph at `x` lies in the shadow of the graph at `y`. F. Riesz's rising sun lemma says that the set
`E` of shadowed points is open, and that on every interval `(c, d) ⊆ E` with `c < d` whose
endpoints are not in `E` one has `G c ≤ G d`, with `G c = G d` when `a < c`.

The statements hold for functions from a densely ordered linear order with an order-closed
topology, on a compact closed interval, to a linear order in which the closed rays are closed sets;
the classical case is `ℝ → ℝ`. The maximum property holds for a preordered codomain and under the
weaker assumption `G x ≤ G y` on the shadowing point, and the openness of the shadowed set only
needs `G` to be upper semicontinuous.

## Main results

* `UpperSemicontinuousOn.isOpen_setOf_mem_and_exists_mem_lt_and_lt`: for `G` upper
  semicontinuous on an open set `s`, the points `x ∈ s` with `G x < G y` for some `y ∈ t` with
  `x < y` form an open set; in particular the set of shadowed points is open.
* `ContinuousOn.isMaxOn_Icc_of_forall_exists_mem_Ioc_le`: if `[c, d]` is compact, `G` is
  continuous on `[c, d]`, every point `x` of `(c, d)` has a point `y ∈ (x, b]` with
  `G x ≤ G y`, and `G y ≤ G d` for every `y ∈ (d, b]`, then `G x ≤ G d` for every `x ∈ [c, d]`.
* `ContinuousOn.risingSun`: **the rising sun lemma**.

## References

* F. Riesz, *Sur un théorème de maximum de MM. Hardy et Littlewood*, J. London Math. Soc. 7
  (1932), 10–13.
* E. M. Stein and R. Shakarchi, *Real Analysis: Measure Theory, Integration, and Hilbert Spaces*,
  Princeton Lectures in Analysis III, Princeton University Press, 2005, Lemma 3.5, p. 121, and
  Corollary 3.6, p. 122.

The proof of the maximum property is adapted from `CKMA/Analysis/Real/RisingSun.lean` of
B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>).
-/

public section

namespace ContinuousOn

open Set Filter Topology

/-- If `G` is upper semicontinuous on an open set `s`, then the set of points `x ∈ s` with
`G x < G y` for some `y ∈ t` with `x < y` is open. For `s = (a, b)` and `t = (-∞, b]` these are
the points of `(a, b)` shadowed in the rising sun lemma. -/
theorem _root_.UpperSemicontinuousOn.isOpen_setOf_mem_and_exists_mem_lt_and_lt {α β : Type*}
    [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] [Preorder β] {G : α → β}
    {s t : Set α} (hs : IsOpen s) (hG : UpperSemicontinuousOn G s) :
    IsOpen {x ∈ s | ∃ y ∈ t, x < y ∧ G x < G y} := by
  have hset : {x ∈ s | ∃ y ∈ t, x < y ∧ G x < G y} = ⋃ y ∈ t, s ∩ G ⁻¹' Iio (G y) ∩ Iio y := by
    ext x
    simp only [mem_ofPred, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio, exists_prop,
      and_assoc, and_left_comm]
    exact ⟨fun ⟨hx, y, hxy, hy, h⟩ => ⟨y, h, hx, hy, hxy⟩,
      fun ⟨y, h, hx, hy, hxy⟩ => ⟨hx, y, hxy, hy, h⟩⟩
  rw [hset]
  refine isOpen_biUnion fun y _ => ?_
  obtain ⟨u, hu, hsu⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hG (G y)
  rw [hsu]
  exact (hs.inter hu).inter isOpen_Iio

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [DenselyOrdered α] [TopologicalSpace β]

/-- If `[c, d]` is compact, `G` is continuous on `[c, d]`, every point `x` of `(c, d)` has a point
`y ∈ (x, b]` with `G x ≤ G y`, and `G y ≤ G d` for every `y ∈ (d, b]`, then `G ≤ G d` on
`[c, d]`. -/
theorem isMaxOn_Icc_of_forall_exists_mem_Ioc_le [Preorder β] [ClosedIicTopology β]
    [ClosedIciTopology β] {G : α → β} {b c d : α} (hK : IsCompact (Icc c d))
    (hG : ContinuousOn G (Icc c d))
    (hU : ∀ x ∈ Ioo c d, ∃ y ∈ Ioc x b, G x ≤ G y) (hd : ∀ y ∈ Ioc d b, G y ≤ G d) :
    IsMaxOn G (Icc c d) d := by
  rw [isMaxOn_iff]
  rcases le_or_gt d c with hdc | hcd
  · intro x hx
    rw [le_antisymm hx.2 (hdc.trans hx.1)]
  have hopen : ∀ x ∈ Ioo c d, G x ≤ G d := by
    intro x hx
    -- The last point `m` of `[x, d]` with `G x ≤ G m`.
    have hsub : Icc x d ⊆ Icc c d := Icc_subset_Icc_left hx.1.le
    obtain ⟨m, hmS, hmub⟩ := ((hK.of_isClosed_subset isClosed_Icc hsub).inter_preimage
      (hG.mono hsub) isClosed_Ici).exists_isGreatest ⟨x, left_mem_Icc.2 hx.2.le, le_refl (G x)⟩
    have hxm : G x ≤ G m := hmS.2
    rcases hmS.1.2.eq_or_lt with hmd | hmd
    · exact hmd ▸ hxm
    -- If `m < d`, a point `y > m` with `G m ≤ G y` cannot lie in `(m, d]`, so `G y ≤ G d`.
    obtain ⟨y, hy, hGy⟩ := hU m ⟨hx.1.trans_le hmS.1.1, hmd⟩
    rcases Ioc_subset_Ioc_union_Ioc (b := d) hy with hy' | hy'
    · exact absurd (hmub ⟨⟨hmS.1.1.trans hy'.1.le, hy'.2⟩, hxm.trans hGy⟩) hy'.1.not_ge
    · exact (hxm.trans hGy).trans (hd y hy')
  -- The bound extends to `c`: the least point `m` of `[c, d]` with `G m ≤ G d` is `c`, since
  -- every point of `(c, m)` would be a smaller one.
  obtain ⟨m, hmS, hmlb⟩ := (hK.inter_preimage hG isClosed_Iic).exists_isLeast
    ⟨d, right_mem_Icc.2 hcd.le, le_refl (G d)⟩
  have hmc : m = c := by
    refine hmS.1.1.eq_or_lt.elim Eq.symm fun hcm => ?_
    obtain ⟨z, hcz, hzm⟩ := exists_between hcm
    exact absurd (hmlb ⟨⟨hcz.le, hzm.le.trans hmS.1.2⟩, hopen z ⟨hcz, hzm.trans_le hmS.1.2⟩⟩)
      hzm.not_ge
  intro x hx
  rcases hx.1.eq_or_lt with hcx | hcx
  · rw [← hcx, ← hmc]
    exact hmS.2
  rcases hx.2.eq_or_lt with hxd | hxd
  · rw [hxd]
  · exact hopen x ⟨hcx, hxd⟩

/-- **The rising sun lemma** (F. Riesz). Let `[a, b]` be compact, let `G` be continuous on `[a, b]`
and let `E` be the set
of points `x ∈ (a, b)` with `G x < G y` for some `y ∈ (x, b]`. Then `E` is open, and for every
interval `(c, d) ⊆ E` with `c < d` whose endpoints are not in `E` one has `G c ≤ G d`, with
`G c = G d` when `a < c`. -/
theorem risingSun [LinearOrder β] [ClosedIicTopology β] [ClosedIciTopology β] {G : α → β}
    {a b : α} (hK : IsCompact (Icc a b)) (hG : ContinuousOn G (Icc a b)) (E : Set α)
    (hE : E = {x ∈ Ioo a b | ∃ y ∈ Ioc x b, G x < G y}) :
    IsOpen E ∧ ∀ c d, c < d → Ioo c d ⊆ E → c ∉ E → d ∉ E →
      G c ≤ G d ∧ (a < c → G c = G d) := by
  subst hE
  have hset : {x ∈ Ioo a b | ∃ y ∈ Ioc x b, G x < G y} =
      {x ∈ Ioo a b | ∃ y ∈ Iic b, x < y ∧ G x < G y} := by
    ext x
    simp only [mem_ofPred, mem_Ioc, mem_Iic, and_assoc, and_left_comm]
  -- Continuity gives upper semicontinuity, as `Iio (G y)` is a neighbourhood of `G x < G y`.
  have hG' : UpperSemicontinuousOn G (Ioo a b) := fun x hx _ hy =>
    hG.mono Ioo_subset_Icc_self x hx (Iio_mem_nhds hy)
  refine ⟨hset ▸ hG'.isOpen_setOf_mem_and_exists_mem_lt_and_lt isOpen_Ioo,
    fun c d hcd hsub hc hd => ?_⟩
  obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).1 fun x hx => (hsub hx).1
  -- As `d` is not shadowed, nothing in `(d, b]` rises above `G d`.
  have hd' : ∀ y ∈ Ioc d b, G y ≤ G d := fun y hy => not_lt.1 fun hlt =>
    hd ⟨⟨hac.trans_lt hcd, hy.1.trans_le hy.2⟩, y, hy, hlt⟩
  have hmax := (hG.mono (Icc_subset_Icc hac hdb)).isMaxOn_Icc_of_forall_exists_mem_Ioc_le
    (hK.of_isClosed_subset isClosed_Icc (Icc_subset_Icc hac hdb))
    (fun x hx => (hsub hx).2.imp fun y hy => ⟨hy.1, hy.2.le⟩) hd'
  have hcd' : G c ≤ G d := isMaxOn_iff.1 hmax c (left_mem_Icc.2 hcd.le)
  -- If `a < c`, then `c ∈ (a, b)` is not shadowed, in particular not by `d`.
  exact ⟨hcd', fun hac' => le_antisymm hcd' <| not_lt.1 fun hlt =>
    hc ⟨⟨hac', hcd.trans_le hdb⟩, d, ⟨hcd, hdb⟩, hlt⟩⟩

end ContinuousOn
