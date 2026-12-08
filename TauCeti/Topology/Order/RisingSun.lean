/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Order.DenselyOrdered

/-!
# Riesz's rising sun lemma

Let `G` be a continuous function on a closed interval `[a, b]`. A point `x ∈ (a, b)` is
*shadowed* if some `y ∈ (x, b]` has `G x < G y`: seen from a sun rising at the far right, the
graph at `x` lies in the shadow of the graph at `y`. F. Riesz's rising sun lemma says that the set
`E` of shadowed points is open, and that on every interval `(c, d) ⊆ E` whose endpoints are not
in `E` one has `G c ≤ G d`, with equality unless `c = a`.

The statements hold for functions from a densely ordered linear order with the order topology
and compact closed intervals to a linear order in which the closed rays are closed sets; the
classical case is `ℝ → ℝ`. The maximum property holds for a preordered codomain and under the
weaker assumption `G x ≤ G y` on the shadowing point.

## Main results

* `TauCeti.isOpen_setOf_mem_Ioo_and_exists_mem_Ioc_lt`: the set of shadowed points is open.
* `TauCeti.isMaxOn_Icc_of_forall_exists_mem_Ioc_le`: if `G` is continuous on `[c, d]`, every
  point `x` of `(c, d)` has a point `y ∈ (x, b]` with `G x ≤ G y`, and no point of `(d, b]` has a
  value larger than `G d`, then `G` attains its maximum over `[c, d]` at `d`.
* `TauCeti.risingSun`: **the rising sun lemma**.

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

namespace TauCeti

open Set Filter Topology

/-- The set of points `x ∈ (a, b)` that are shadowed, that is, with `G x < G y` for some
`y ∈ (x, b]`, is open when `G` is continuous on `(a, b)`. -/
theorem isOpen_setOf_mem_Ioo_and_exists_mem_Ioc_lt {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [LinearOrder β] [TopologicalSpace β]
    [ClosedIciTopology β] {G : α → β} {a b : α} (hG : ContinuousOn G (Ioo a b)) :
    IsOpen {x ∈ Ioo a b | ∃ y ∈ Ioc x b, G x < G y} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, y, hy, hxy⟩
  have hlt : ∀ᶠ z in 𝓝 x, G z < G y :=
    (hG.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.eventually (Iio_mem_nhds hxy)
  filter_upwards [hlt, isOpen_Ioo.mem_nhds hx, Iio_mem_nhds hy.1] with z hz hzab hzy
  exact ⟨hzab, y, ⟨hzy, hy.2⟩, hz⟩

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [CompactIccSpace α] [TopologicalSpace β]

/-- If `G` is continuous on `[c, d]`, every point `x` of `(c, d)` has a point `y ∈ (x, b]` with
`G x ≤ G y`, and no point of `(d, b]` has a value larger than `G d`, then `G ≤ G d` on
`[c, d]`. -/
theorem isMaxOn_Icc_of_forall_exists_mem_Ioc_le [Preorder β] [ClosedIicTopology β]
    [ClosedIciTopology β] {G : α → β} {b c d : α} (hG : ContinuousOn G (Icc c d))
    (hU : ∀ x ∈ Ioo c d, ∃ y ∈ Ioc x b, G x ≤ G y) (hd : ∀ y ∈ Ioc d b, G y ≤ G d) :
    IsMaxOn G (Icc c d) d := by
  rw [isMaxOn_iff]
  rcases le_or_gt d c with hdc | hcd
  · intro x hx
    rw [le_antisymm hx.2 (hdc.trans hx.1)]
  have hopen : ∀ x ∈ Ioo c d, G x ≤ G d := by
    intro x hx
    -- The last point `m` of `[x, d]` with `G x ≤ G m`.
    have hSclosed : IsClosed (Icc x d ∩ G ⁻¹' Ici (G x)) :=
      (hG.mono (Icc_subset_Icc_left hx.1.le)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    obtain ⟨m, hmS, hmub⟩ := (isCompact_Icc.of_isClosed_subset hSclosed
      inter_subset_left).exists_isGreatest ⟨x, left_mem_Icc.2 hx.2.le, le_refl (G x)⟩
    have hxm : G x ≤ G m := hmS.2
    rcases hmS.1.2.eq_or_lt with hmd | hmd
    · exact hmd ▸ hxm
    -- If `m < d`, a point `y > m` with `G m ≤ G y` cannot lie in `(m, d]`, so `G y ≤ G d`.
    obtain ⟨y, hy, hGy⟩ := hU m ⟨hx.1.trans_le hmS.1.1, hmd⟩
    rcases le_or_gt y d with hyd | hdy
    · exact absurd (hmub ⟨⟨hmS.1.1.trans hy.1.le, hyd⟩, hxm.trans hGy⟩) hy.1.not_ge
    · exact (hxm.trans hGy).trans (hd y ⟨hdy, hy.2⟩)
  -- The bound extends from `(c, d)` to its closure `[c, d]`.
  have hclosed : IsClosed (Icc c d ∩ G ⁻¹' Iic (G d)) :=
    hG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo c d ⊆ Icc c d ∩ G ⁻¹' Iic (G d) := fun x hx =>
    ⟨Ioo_subset_Icc_self hx, hopen x hx⟩
  have hcl := closure_minimal hsub hclosed
  rw [closure_Ioo hcd.ne] at hcl
  exact fun x hx => (hcl hx).2

/-- **The rising sun lemma** (F. Riesz). Let `G` be continuous on `[a, b]` and let `E` be the set
of points `x ∈ (a, b)` with `G x < G y` for some `y ∈ (x, b]`. Then `E` is open, and for every
interval `(c, d) ⊆ E` with `c < d` whose endpoints are not in `E` one has `G c ≤ G d`, with
`G c = G d` when `a < c`. -/
theorem risingSun [LinearOrder β] [ClosedIicTopology β] [ClosedIciTopology β] {G : α → β}
    {a b : α} (hG : ContinuousOn G (Icc a b)) (E : Set α)
    (hE : E = {x ∈ Ioo a b | ∃ y ∈ Ioc x b, G x < G y}) :
    IsOpen E ∧ ∀ c d, c < d → Ioo c d ⊆ E → c ∉ E → d ∉ E →
      G c ≤ G d ∧ (a < c → G c = G d) := by
  subst hE
  refine ⟨isOpen_setOf_mem_Ioo_and_exists_mem_Ioc_lt (hG.mono Ioo_subset_Icc_self),
    fun c d hcd hsub hc hd => ?_⟩
  have hIcc : Icc c d ⊆ Icc a b := by
    rw [← closure_Ioo hcd.ne]
    exact closure_minimal (fun x hx => Ioo_subset_Icc_self (hsub hx).1) isClosed_Icc
  have hac : a ≤ c := (hIcc (left_mem_Icc.2 hcd.le)).1
  have hdb : d ≤ b := (hIcc (right_mem_Icc.2 hcd.le)).2
  -- As `d` is not shadowed, nothing in `(d, b]` rises above `G d`.
  have hd' : ∀ y ∈ Ioc d b, G y ≤ G d := fun y hy => not_lt.1 fun hlt =>
    hd ⟨⟨hac.trans_lt hcd, hy.1.trans_le hy.2⟩, y, hy, hlt⟩
  have hmax := isMaxOn_Icc_of_forall_exists_mem_Ioc_le (hG.mono hIcc)
    (fun x hx => (hsub hx).2.imp fun y hy => ⟨hy.1, hy.2.le⟩) hd'
  have hcd' : G c ≤ G d := isMaxOn_iff.1 hmax c (left_mem_Icc.2 hcd.le)
  -- If `a < c`, then `c ∈ (a, b)` is not shadowed, in particular not by `d`.
  exact ⟨hcd', fun hac' => le_antisymm hcd' <| not_lt.1 fun hlt =>
    hc ⟨⟨hac', hcd.trans_le hdb⟩, d, ⟨hcd, hdb⟩, hlt⟩⟩

end TauCeti
