/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Convergence of maps through an inducing map into a uniform space

On a compact space `X`, convergence in `C(X, F)` for a uniform space `F` is uniform convergence
(`ContinuousMap.tendsto_iff_tendstoUniformly`). A space `M` need carry no uniform structure of its
own, but if `e : M → F` is an inducing map into a uniform space, such as an embedding of a manifold
into a Euclidean space, then convergence of maps `X → M` in `C(X, M)` is uniform convergence after
`e`.

## Main results

* `ContinuousMap.tendsto_iff_tendstoUniformly_comp`: for compact `X` and an inducing
  `e : M → F` into a uniform space, `g i → γ` in `C(X, M)` exactly when `e ∘ g i → e ∘ γ`
  uniformly.
-/

public section

open Filter Topology

namespace ContinuousMap

variable {ι X M F : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M]
  [UniformSpace F]

/-- **Convergence in `C(X, M)` through an inducing map.** For compact `X` and an inducing map
`e : M → F` into a uniform space, a family `g i` of continuous maps converges to `γ` in `C(X, M)`
exactly when the maps `e ∘ g i` converge uniformly to `e ∘ γ`. -/
theorem tendsto_iff_tendstoUniformly_comp {e : M → F} (he : IsInducing e) {l : Filter ι}
    {g : ι → C(X, M)} {γ : C(X, M)} :
    Tendsto g l (𝓝 γ) ↔ TendstoUniformly (fun i x => e (g i x)) (e ∘ γ) l := by
  rw [(isInducing_postcomp ⟨e, he.continuous⟩ he).tendsto_nhds_iff, tendsto_iff_tendstoUniformly]
  simp [Function.comp_def]

end ContinuousMap
