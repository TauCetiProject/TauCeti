/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Algebra.Group.End

/-!
# Homeomorphisms of a discrete space

Every bijection of a discrete space is a homeomorphism (`Equiv.toHomeomorphOfDiscrete`), so the
group of self-homeomorphisms of a discrete space is its full permutation group
(`Homeomorph.mulEquivPermOfDiscreteTopology`). This is the topological counterpart of
`Diffeomorph.mulEquivPermOfDiscreteTopology`.

## Main definitions

* `Homeomorph.mulEquivPermOfDiscreteTopology`: the homeomorphism group of a discrete space is its
  permutation group.
-/

public section

namespace Homeomorph

variable (X : Type*) [TopologicalSpace X] [DiscreteTopology X]

/-- **The homeomorphism group of a discrete space is its permutation group**: every bijection of
a discrete space is a homeomorphism (`Equiv.toHomeomorphOfDiscrete`). -/
def mulEquivPermOfDiscreteTopology : (X ≃ₜ X) ≃* Equiv.Perm X where
  toFun := Homeomorph.toEquiv
  invFun := Equiv.toHomeomorphOfDiscrete
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {X}

@[simp]
theorem mulEquivPermOfDiscreteTopology_apply (f : X ≃ₜ X) :
    mulEquivPermOfDiscreteTopology X f = f.toEquiv :=
  (rfl)

@[simp]
theorem mulEquivPermOfDiscreteTopology_symm_apply (e : Equiv.Perm X) :
    (mulEquivPermOfDiscreteTopology X).symm e = e.toHomeomorphOfDiscrete :=
  (rfl)

end Homeomorph
