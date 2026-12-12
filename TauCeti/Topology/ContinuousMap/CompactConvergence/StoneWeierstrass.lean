/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Stone–Weierstrass theorem for density on compact sets

A point-separating real subalgebra of `C(X, ℝ)` on any topological space `X` is dense on compact
sets: for every compact `K ⊆ X`, restricting the subalgebra to `K` produces a point-separating
subalgebra of `C(K, ℝ)`, to which Mathlib's real Stone–Weierstrass theorem applies.

## Main results

* `TauCeti.denseOnCompacts_of_separatesPoints`: a point-separating subalgebra of `C(X, ℝ)` is
  dense on compact sets.
-/

public section

namespace TauCeti

/-- **Stone–Weierstrass for density on compact sets.** A point-separating real subalgebra of
continuous functions on any topological space is dense on compact sets. -/
theorem denseOnCompacts_of_separatesPoints {X : Type*} [TopologicalSpace X]
    {A : Subalgebra ℝ C(X, ℝ)} (hA : A.SeparatesPoints) :
    DenseOnCompacts ((fun g : C(X, ℝ) => (g : X → ℝ)) '' (A : Set C(X, ℝ))) := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
  let restrict : C(X, ℝ) →⋆ₐ[ℝ] C(K, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtypeVal⟩
  let AK : Subalgebra ℝ C(K, ℝ) := A.map restrict.toAlgHom
  have hsep : AK.SeparatesPoints := by
    intro x y hxy
    obtain ⟨_, ⟨g, hgA, rfl⟩, hne⟩ := hA (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨restrict g, ⟨restrict g, Subalgebra.mem_map.mpr ⟨g, hgA, rfl⟩, rfl⟩, hne⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨⟨gK, hgK⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints AK hsep
      (K.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  obtain ⟨g, hgA, rfl⟩ := Subalgebra.mem_map.mp hgK
  refine ⟨g, ⟨g, hgA, rfl⟩, fun x hx => ?_⟩
  simpa [Real.dist_eq, abs_sub_comm, restrict] using hnear ⟨x, hx⟩

end TauCeti
