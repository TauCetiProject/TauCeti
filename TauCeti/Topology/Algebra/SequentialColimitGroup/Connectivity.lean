/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.SequentialColimitGroup.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.SequentialColimit

/-!
# Connectivity of sequential colimits of topological groups

For a sequential colimit `TauCeti.SequentialColimitGroup φ` of `T₁` spaces along closed embeddings,
stagewise `d`-connectivity of the transition homomorphisms `φ k` (`n ≤ k`) descends to the
stage inclusion `TauCeti.SequentialColimitGroup.of φ n`
(`TauCeti.SequentialColimitGroup.isNConnected_of`), via
`TauCeti.TopCat.isNConnected_ι_of_forall_succ`.

## Main results

* `TauCeti.SequentialColimitGroup.isNConnected_of`: when the stages are `T₁` and the transition
  maps are closed embeddings, stagewise `d`-connectivity descends to `of φ n`.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w

namespace TauCeti.SequentialColimitGroup

variable {G : ℕ → Type w} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
  [∀ n, UCompactlyGeneratedSpace.{w} (G n)] [∀ n, IsTopologicalGroup (G n)]
  (φ : ∀ n, G n →ₜ* G (n + 1))

/-- When the stages are `T₁` and the transition maps are closed embeddings, stagewise
`d`-connectivity from stage `n` onward descends to the stage inclusion `of φ n`. -/
theorem isNConnected_of [∀ n, T1Space (G n)] (hφ : ∀ n, IsClosedEmbedding (φ n))
    (n d : ℕ) (hd : ∀ k, n ≤ k → (φ k).toContinuousMap.IsNConnected d) :
    (of φ n).toContinuousMap.IsNConnected d := by
  rw [toContinuousMap_of]
  refine TopCat.isNConnected_ι_of_forall_succ (isColimitTopCocone φ)
    (fun m ↦ coe_of φ m ▸ (isClosedEmbedding_of φ hφ m).isEmbedding) n d fun k hnk ↦ ?_
  rw [show ((topDiagram φ).map (homOfLE k.le_succ)).hom = (φ k).toContinuousMap from
    ContinuousMap.ext (topDiagram_map_succ φ k)]
  exact hd k hnk

end TauCeti.SequentialColimitGroup
