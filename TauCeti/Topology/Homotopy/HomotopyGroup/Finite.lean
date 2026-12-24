/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.GroupTheory.Index

/-!
# Finiteness criteria for homotopy groups

In an exact sequence of homotopy groups in positive degree, the middle group is finite
if its two neighbours are finite.
-/

public section

open Set
open scoped Topology Topology.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In positive degrees, the source homotopy group is finite if the target group is finite
and the kernel of the induced map is contained in the image of a finite type.
The map into the source group need not be a homomorphism. -/
theorem HomotopyGroup.finite_of_exact {N A : Type*} {x : X} {y : Y} [Nonempty N] [Finite A]
    [Finite (HomotopyGroup N Y y)] (g : A → HomotopyGroup N X x) (f : C(X, Y)) (hf : f x = y)
    (hex : ∀ a, HomotopyGroup.map f hf a = (⟦GenLoop.const⟧ : HomotopyGroup N Y y) →
      a ∈ range g) : Finite (HomotopyGroup N X x) := by
  classical
  let φ := HomotopyGroup.mapHom (N := N) f hf
  refine φ.finite_iff_finite_ker_range.mpr ⟨finite_coe_iff.mpr ((finite_range g).subset ?_),
    inferInstance⟩
  intro a ha
  apply hex
  simpa only [φ, HomotopyGroup.mapHom_apply, HomotopyGroup.one_def] using
    (MonoidHom.mem_ker.mp ha : φ a = 1)
