/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic

/-!
# Compactness of the disc and sphere bundles

For a finite-rank vector bundle over a compact base, whose fibres carry inner products with norm
continuous on the total space, the unit disc bundle is compact, since it is proper over the base
(`TauCeti.isProperMap_discBundle_proj`), and so is the unit sphere bundle, a closed subset of it.

## Main results

* `TauCeti.compactSpace_discBundle`: the disc bundle over a compact base is compact.
* `TauCeti.compactSpace_sphereBundle`: the sphere bundle over a compact base is compact.
-/

public section

open Bundle

universe w

namespace TauCeti

variable (𝕜 : Type*) [RCLike 𝕜] {B : Type w} [TopologicalSpace B] [CompactSpace B] (F : Type*)
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (E : B → Type w)
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E]

include 𝕜

/-- **The unit disc bundle over a compact base is compact**, for a finite-rank real or complex
vector bundle whose fibres carry inner products with norm continuous on the total space. -/
theorem compactSpace_discBundle : CompactSpace (discBundle F E) :=
  isCompact_univ_iff.1 (by
    simpa using (isProperMap_discBundle_proj 𝕜 F E).isCompact_preimage (isCompact_univ (X := B)))

/-- **The unit sphere bundle over a compact base is compact**, for a finite-rank real or complex
vector bundle whose fibres carry inner products with norm continuous on the total space. -/
theorem compactSpace_sphereBundle : CompactSpace (sphereBundle F E) :=
  isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 (compactSpace_discBundle 𝕜 F E)).of_isClosed_subset
      (isClosed_sphereBundle F E) (sphereBundle_subset_discBundle F E))

end TauCeti
