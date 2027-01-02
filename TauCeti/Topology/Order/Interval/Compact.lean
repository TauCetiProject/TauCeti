/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact

/-!
# Compactness of lower rays

In a preorder with a least element and compact closed intervals, such as `[0, 1]` or `[0, ∞)`,
the lower ray `Iic a` is the closed interval `[⊥, a]`, hence compact.

## Main declarations

* `TauCeti.isCompact_Iic`: the lower rays `Iic a` are compact.
* `TauCeti.compactSpace_Iic`: the instance form, for the subtype `Iic a`. It makes the continuous
  functions on `[0, a]` a metric space.
-/

public section

open Set

namespace TauCeti

/-- In a preorder with a least element and compact closed intervals, the lower ray `Iic a` is
compact, being the closed interval `[⊥, a]`. -/
theorem isCompact_Iic {X : Type*} [Preorder X] [OrderBot X] [TopologicalSpace X]
    [CompactIccSpace X] {a : X} : IsCompact (Iic a) :=
  Icc_bot (a := a) ▸ isCompact_Icc

/-- In a preorder with a least element and compact closed intervals, the lower ray `Iic a` is a
compact space. -/
instance compactSpace_Iic {X : Type*} [Preorder X] [OrderBot X] [TopologicalSpace X]
    [CompactIccSpace X] (a : X) : CompactSpace (Iic a) :=
  isCompact_iff_compactSpace.1 isCompact_Iic

end TauCeti
