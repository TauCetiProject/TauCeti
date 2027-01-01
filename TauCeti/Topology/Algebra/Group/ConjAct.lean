/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The topology of the conjugation-action copy of a group

The type synonym `ConjAct G`, through which a group `G` acts by conjugation, carries the topology of
`G`. It is a topological group when `G` is, and it is compact, locally compact, σ-compact or
nonarchimedean when `G` is. A topological group acts continuously on itself by conjugation.

## Main results

* `TauCeti.instTopologicalSpaceConjAct`: the topology of `ConjAct G`.
* `TauCeti.instIsTopologicalGroupConjAct`: `ConjAct G` is a topological group when `G` is.
* `TauCeti.instCompactSpaceConjAct`: `ConjAct G` is compact when `G` is.
* `TauCeti.instLocallyCompactSpaceConjAct`, `TauCeti.instSigmaCompactSpaceConjAct`,
  `TauCeti.instNonarchimedeanGroupConjAct`: the same for these properties.
* `TauCeti.instContinuousSMulConjAct`: the action of `ConjAct G` on `G` is continuous.
-/

public section

namespace TauCeti

variable {G : Type*} [topG : TopologicalSpace G]

/-- The conjugation-action copy of a topological space carries the original topology. -/
instance instTopologicalSpaceConjAct : TopologicalSpace (ConjAct G) := topG

/-- The conjugation-action copy of a topological group is a topological group. -/
instance instIsTopologicalGroupConjAct [Group G] [IsTopologicalGroup G] :
    IsTopologicalGroup (ConjAct G) :=
  -- The topology and the group law of `ConjAct G` are by definition those of `G`.
  inferInstanceAs (IsTopologicalGroup G)

/-- The conjugation-action copy of a compact space is compact. -/
instance instCompactSpaceConjAct [CompactSpace G] : CompactSpace (ConjAct G) :=
  inferInstanceAs (CompactSpace G)

/-- The conjugation-action copy of a locally compact space is locally compact. -/
instance instLocallyCompactSpaceConjAct [LocallyCompactSpace G] : LocallyCompactSpace (ConjAct G) :=
  inferInstanceAs (LocallyCompactSpace G)

/-- The conjugation-action copy of a σ-compact space is σ-compact. -/
instance instSigmaCompactSpaceConjAct [SigmaCompactSpace G] : SigmaCompactSpace (ConjAct G) :=
  inferInstanceAs (SigmaCompactSpace G)

/-- The conjugation-action copy of a nonarchimedean group is a nonarchimedean group. -/
instance instNonarchimedeanGroupConjAct [Group G] [NonarchimedeanGroup G] :
    NonarchimedeanGroup (ConjAct G) :=
  inferInstanceAs (NonarchimedeanGroup G)

/-- A topological group acts continuously on itself by conjugation. -/
instance instContinuousSMulConjAct [Group G] [IsTopologicalGroup G] :
    ContinuousSMul (ConjAct G) G where
  continuous_smul := by
    -- the topology of `ConjAct G` is by definition that of `G`
    have h : Continuous (ConjAct.ofConjAct : ConjAct G → G) := continuous_id
    simp only [ConjAct.smul_def]
    exact ((h.comp continuous_fst).mul continuous_snd).mul (h.comp continuous_fst).inv

end TauCeti
