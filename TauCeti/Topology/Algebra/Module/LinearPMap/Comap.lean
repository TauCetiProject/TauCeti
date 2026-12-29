/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Comap
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

/-!
# Pullbacks of closed partial linear maps

The pullback `A.comap a c` (`LinearPMap.comap`) of a closed partial linear map along continuous
linear maps, `c` injective, is closed: its graph is the preimage of the graph of `A` under the
continuous map `a × c`. For an operator `A` on `F` and an injective continuous linear map
`X : E → F`, the pullback `A.comap X X` is the largest operator on `E` that `X` intertwines with
`A`, in the sense of `LinearPMap.Intertwines`.

## Main results

* `LinearPMap.IsClosed.comap`: pullbacks of closed partial linear maps are closed.
* `LinearPMap.le_comap_iff_intertwines`: `X` intertwines `T` with `A` exactly when `A.comap X X`
  extends `T`.
* `LinearPMap.intertwines_comap`: `X` intertwines `A.comap X X` with `A`.
-/

public section

namespace LinearPMap

/-- The pullback of a closed partial linear map along continuous linear maps, the second one
injective, is closed. -/
theorem IsClosed.comap {R E F E' F' : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [AddCommGroup E'] [Module R E'] [TopologicalSpace E']
    [AddCommGroup F'] [Module R F'] [TopologicalSpace F']
    {A : E' →ₗ.[R] F'} (hA : A.IsClosed) (a : E →L[R] E') {c : F →L[R] F'}
    (hc : Function.Injective c) :
    (A.comap (a : E →ₗ[R] E') (c : F →ₗ[R] F')).IsClosed := by
  rw [LinearPMap.IsClosed, graph_comap _ _ hc, Submodule.comap_coe]
  exact hA.preimage (a.continuous.prodMap c.continuous)

section Intertwines

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  {T : E →ₗ.[𝕜] E} {A : F →ₗ.[𝕜] F} {X : E →L[𝕜] F}

/-- An injective continuous linear map `X` intertwines `T` with `A` exactly when the pullback of
`A` along `X` extends `T`. -/
theorem le_comap_iff_intertwines (hX : Function.Injective X) :
    T ≤ A.comap (X : E →ₗ[𝕜] F) (X : E →ₗ[𝕜] F) ↔ T.Intertwines A X := by
  rw [le_comap_iff hX, intertwines_iff_forall_mem_graph]
  refine ⟨fun h p hp ↦ ?_, fun h x ↦ h _ (T.mem_graph x)⟩
  obtain ⟨x, rfl⟩ := T.mem_graph_iff'.1 hp
  exact h x

/-- An injective continuous linear map intertwines the pullback of `A` along it with `A`. -/
theorem intertwines_comap (A : F →ₗ.[𝕜] F) (hX : Function.Injective X) :
    (A.comap (X : E →ₗ[𝕜] F) (X : E →ₗ[𝕜] F)).Intertwines A X :=
  (le_comap_iff_intertwines hX).1 le_rfl

end Intertwines

end LinearPMap
