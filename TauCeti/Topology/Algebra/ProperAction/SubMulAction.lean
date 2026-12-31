/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Proper actions on invariant subsets

A proper action of a group on a space restricts to a proper action on every invariant subset,
closed or not. This file states that for the bundled invariant subsets `SubMulAction G X`, as an
instance.

## Main results

* `SubMulAction.properSMul`: a proper action is proper on every invariant subset.
-/

public section

/-- **A proper action is proper on every invariant subset.** -/
@[to_additive /-- **A proper additive action is proper on every invariant subset.** -/]
instance SubMulAction.properSMul {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    [TopologicalSpace X] [ProperSMul G X] (S : SubMulAction G X) : ProperSMul G S :=
  Topology.IsEmbedding.subtypeVal.properSMul SubMulAction.val_smul
