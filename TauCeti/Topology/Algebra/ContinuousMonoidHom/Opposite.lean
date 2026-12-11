/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The continuous map underlying a continuous anti-homomorphism

A continuous anti-homomorphism of topological monoids `φ : G → G'`, `φ (g * h) = φ h * φ g`, is
bundled as a continuous monoid homomorphism `G →ₜ* G'ᵐᵒᵖ`. This file records the continuous map
`G → G'` underlying it, `g ↦ (φ g).unop`.

## Main definitions

* `ContinuousMonoidHom.unopContinuousMap φ`: the continuous map underlying an anti-homomorphism.
-/

public section

namespace ContinuousMonoidHom

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [Monoid G'] [TopologicalSpace G']

/-- The continuous map `G → G'` underlying a continuous anti-homomorphism `G →ₜ* G'ᵐᵒᵖ`. -/
def unopContinuousMap (φ : G →ₜ* G'ᵐᵒᵖ) : C(G, G') :=
  MulOpposite.opHomeomorph.symm.toContinuousMap.comp φ.toContinuousMap

@[simp]
theorem unopContinuousMap_apply (φ : G →ₜ* G'ᵐᵒᵖ) (g : G) :
    φ.unopContinuousMap g = (φ g).unop :=
  (rfl)

end ContinuousMonoidHom
