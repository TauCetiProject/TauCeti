/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Convergence of maps into a compact space through an injective map

On a compact space `X`, convergence in `C(X, F)` for a uniform space `F` is uniform convergence
(`ContinuousMap.tendsto_iff_tendstoUniformly`). A compact space `M` carries no uniform structure
of its own here, but an injective continuous map `e : M → F` into a Hausdorff uniform space, such
as an embedding of a closed manifold into a Euclidean space, is then a closed embedding, so
convergence of maps `X → M` in `C(X, M)` is uniform convergence after `e`.

## Main results

* `ContinuousMap.tendsto_iff_tendstoUniformly_comp`: for compact `X` and `M` and an injective
  continuous `e : M → F` into a Hausdorff uniform space, `g i → γ` in `C(X, M)` exactly when
  `e ∘ g i → e ∘ γ` uniformly.
-/

public section

open Filter Topology

namespace ContinuousMap

variable {ι X M F : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M]
  [CompactSpace M] [UniformSpace F] [T2Space F]

/-- **Convergence in `C(X, M)` through an injective map.** For compact `X` and `M`, and an injective
continuous map `e : M → F` into a Hausdorff uniform space, a family `g i` of continuous maps
converges to `γ` in `C(X, M)` exactly when the maps `e ∘ g i` converge uniformly to `e ∘ γ`. -/
theorem tendsto_iff_tendstoUniformly_comp {e : M → F} (he : Continuous e)
    (he_inj : Function.Injective e) {l : Filter ι} {g : ι → C(X, M)} {γ : C(X, M)} :
    Tendsto g l (𝓝 γ) ↔ TendstoUniformly (fun i x => e (g i x)) (e ∘ γ) l := by
  rw [(isInducing_postcomp ⟨e, he⟩ (he.isClosedEmbedding he_inj).isInducing).tendsto_nhds_iff,
    tendsto_iff_tendstoUniformly]
  simp [Function.comp_def]

end ContinuousMap
