/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Topology.Connected.EMetricSpace
import TauCeti.Topology.EMetricSpace.Compact

/-!
# Lipschitz bounds on compact sets

A locally Lipschitz map between extended pseudometric spaces has one Lipschitz constant at one
scale on every compact subset of its domain
(`LocallyLipschitzOn.exists_forall_lipschitzOnWith_eball_inter`), and one Lipschitz bound on every
compact preconnected subset
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact_isPreconnected`).
-/

public section

open Set
open scoped NNReal

/-- **One Lipschitz constant at one scale on a compact set.** A map locally Lipschitz on a compact
set `K` is Lipschitz with one constant `L` on the part in `K` of the ball of one radius `δ > 0`
about every point of `K`. The map need not be Lipschitz on `K`, since its values at points of `K`
further apart may be at infinite distance. -/
theorem LocallyLipschitzOn.exists_forall_lipschitzOnWith_eball_inter {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {K : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn K f) (hK : IsCompact K) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ L : ℝ≥0, ∀ x ∈ K, LipschitzOnWith L f (Metric.eball x δ ∩ K) :=
  hK.exists_forall_eball_of_forall_exists_nhds (r := (· ≤ ·))
    (p := fun L T ↦ LipschitzOnWith L f (T ∩ K)) (fun _ _ hL _ hf ↦ hf.weaken hL)
    (fun _ _ _ hST hf ↦ hf.mono (inter_subset_inter_left _ hST)) fun x hx ↦ by
      obtain ⟨L, t, ht, hL⟩ := hf hx
      obtain ⟨T, hT, hTt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
      exact ⟨T, hT, L, hL.mono hTt⟩

/-- A locally Lipschitz map on a compact preconnected subset of an extended
pseudometric space is Lipschitz on that subset. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_of_compact_isPreconnected
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {s : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn s f) (hs : IsCompact s) (hc : IsPreconnected s) :
    ∃ K, LipschitzOnWith K f s := by
  have hc' : IsPreconnected (f '' s) := hc.image f hf.continuousOn
  let _ : PseudoMetricSpace s := PseudoEMetricSpace.toPseudoMetricSpace fun p q ↦
    hc.edist_ne_top' p.property q.property
  let _ : PseudoMetricSpace (f '' s) := PseudoEMetricSpace.toPseudoMetricSpace fun p q ↦
    hc'.edist_ne_top' p.property q.property
  let fm : s → f '' s := (mapsTo_image f s).restrict f s (f '' s)
  have hm : LocallyLipschitz fm := by
    intro p
    obtain ⟨K, U, hU, hK⟩ := hf.restrict p
    exact ⟨K, U, hU, fun _ hx _ hy ↦ hK hx hy⟩
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  obtain ⟨K, hK⟩ := hm.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := (univ : Set s)) isCompact_univ
  exact ⟨K, (mapsTo_image f s).lipschitzOnWith_iff_restrict.2 fun p q ↦
    hK (mem_univ p) (mem_univ q)⟩
