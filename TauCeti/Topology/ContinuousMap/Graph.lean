/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Neighbourhoods of the graph of a continuous map

Let `f : X → Y` be a continuous map from a compact space to a Hausdorff space. An open neighbourhood
of the graph of `f` in `X × Y` contains the graphs of all maps which are close to `f`, where
closeness is measured by a neighbourhood of the diagonal of `Y`.

## Main results

* `ContinuousMap.setOf_forall_prodMk_mem_mem_nhdsSet_diagonal`: a neighbourhood of the graph of a
  continuous map gives a neighbourhood of the diagonal of the target.
-/

public section

open Set Topology

namespace ContinuousMap

/-- Let `W` be an open neighbourhood of the graph of a continuous map `f` from a compact space to a
Hausdorff space. The pairs `(z, y)` such that `(x, z) ∈ W` for all `x` with `f x = y` form a
neighbourhood of the diagonal. -/
theorem setOf_forall_prodMk_mem_mem_nhdsSet_diagonal {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) {W : Set (X × Y)}
    (hW : IsOpen W) (hf : ∀ x, (x, f x) ∈ W) :
    {q : Y × Y | ∀ x, f x = q.2 → (x, q.1) ∈ W} ∈ 𝓝ˢ (diagonal Y) := by
  -- The complement is the projection of a closed subset of `X × (Y × Y)`.
  have hC : IsClosed {p : X × (Y × Y) | f p.1 = p.2.2 ∧ (p.1, p.2.1) ∈ Wᶜ} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (hW.isClosed_compl.preimage (f := fun p : X × (Y × Y) ↦ (p.1, p.2.1)) (by fun_prop))
  refine mem_nhdsSet_iff_exists.2 ⟨_, (isClosedMap_snd_of_compactSpace _ hC).isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, z⟩ (hyz : y = z) ⟨⟨x, _⟩, ⟨hx, hxW⟩, rfl⟩
    exact hxW ((hx.trans hyz.symm : f x = y) ▸ hf x)
  · intro q hq x hx
    by_contra hxW
    exact hq ⟨(x, q), ⟨hx, hxW⟩, rfl⟩

end ContinuousMap
