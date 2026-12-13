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

/-!
# Lipschitz bounds on compact preconnected sets

A locally Lipschitz map between extended pseudometric spaces has one
Lipschitz bound on every compact preconnected subset of its domain.
-/

public section

open Set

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
