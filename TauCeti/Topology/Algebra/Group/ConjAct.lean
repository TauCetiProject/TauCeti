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
`G`. It is a topological group when `G` is, and compact, locally compact, σ-compact, second
countable or nonarchimedean when `G` is.

## Main results

* `TauCeti.instTopologicalSpaceConjAct`: the topology of `ConjAct G`.
* `TauCeti.instIsTopologicalGroupConjAct`: `ConjAct G` is a topological group when `G` is.
* `TauCeti.instCompactSpaceConjAct`: `ConjAct G` is compact when `G` is.
* `TauCeti.instSigmaCompactSpaceConjAct`, `TauCeti.instNonarchimedeanGroupConjAct`: the same for
  σ-compact and for nonarchimedean groups.
* `TauCeti.instContinuousSMulConjAct`: a topological group acts continuously on itself by
  conjugation.
* `TauCeti.instContinuousConstSMulConjActProd`: conjugation in a product of two groups is continuous
  when it is in both factors.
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

/-- The conjugation-action copy of a second countable space is second countable. -/
instance instSecondCountableTopologyConjAct [SecondCountableTopology G] :
    SecondCountableTopology (ConjAct G) :=
  inferInstanceAs (SecondCountableTopology G)

/-- Conjugation by a fixed element of a product of two groups is continuous when conjugation by a
fixed element is continuous in both factors. -/
instance instContinuousConstSMulConjActProd {K : Type*} [TopologicalSpace K] [Group G] [Group K]
    [ContinuousConstSMul (ConjAct G) G] [ContinuousConstSMul (ConjAct K) K] :
    ContinuousConstSMul (ConjAct (G × K)) (G × K) where
  continuous_const_smul g := by
    have h (x : G × K) : g • x = (ConjAct.toConjAct (ConjAct.ofConjAct g).1 • x.1,
        ConjAct.toConjAct (ConjAct.ofConjAct g).2 • x.2) := by
      simp [Prod.ext_iff, ConjAct.smul_def]
    simp only [h]
    exact (continuous_fst.const_smul (ConjAct.toConjAct (ConjAct.ofConjAct g).1)).prodMk
      (continuous_snd.const_smul (ConjAct.toConjAct (ConjAct.ofConjAct g).2))

/-- The identification of the conjugation-action copy of `G` with `G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofConjAct [Group G] : Continuous (ConjAct.ofConjAct : ConjAct G → G) :=
  -- The topology of `ConjAct G` is by definition that of `G`.
  continuous_id

/-- A topological group acts continuously on itself by conjugation. -/
instance instContinuousSMulConjAct [Group G] [IsTopologicalGroup G] :
    ContinuousSMul (ConjAct G) G where
  continuous_smul := by
    simp only [ConjAct.smul_def]
    fun_prop

end TauCeti
