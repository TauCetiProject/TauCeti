/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Realification.Basic
import TauCeti.Topology.Grassmannian.Orthonormal
import TauCeti.Topology.Grassmannian.Plucker

/-!
# The closed embedding of complex Grassmannians into real Grassmannians

Compactness of the complex Grassmannian and the Hausdorff property of the real Grassmannian
show that scalar forgetting is a closed embedding.
-/

public section

namespace TauCeti.finiteGrassmannian

variable {r N : ℕ}

/-- Forgetting scalars embeds the complex Grassmannian as a closed subspace of the real one. -/
theorem isClosedEmbedding_realify :
    Topology.IsClosedEmbedding (realify : finiteGrassmannian ℂ r N → _) :=
  continuous_realify.isClosedEmbedding realify_injective

end TauCeti.finiteGrassmannian
