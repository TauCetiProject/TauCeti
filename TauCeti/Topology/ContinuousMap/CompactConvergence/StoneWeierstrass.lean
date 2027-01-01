/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense

/-!
# The Stone–Weierstrass theorem on compact sets

An algebra `A` of continuous real functions on a topological space `X`, containing the constants and
separating the points of `X`, approximates every function continuous on a compact set `K`, uniformly
on `K`. The space `X` need not be compact, and the function need not extend continuously to `X`.
Mathlib has the case of a function continuous on all of `X`
(`ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints`).
-/

public section

open Set TauCeti

/-- **Stone–Weierstrass theorem on compact sets.** A subalgebra of `C(X, ℝ)` that separates the
points of `X` approximates every real function continuous on a compact set, uniformly on that
set. -/
theorem Subalgebra.SeparatesPoints.denseOnCompacts {X : Type*} [TopologicalSpace X]
    {A : Subalgebra ℝ C(X, ℝ)} (hA : A.SeparatesPoints) :
    DenseOnCompacts ((⇑) '' (A : Set C(X, ℝ))) := by
  refine denseOnCompacts_iff.2 fun K hK f hf ε hε ↦ ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- The restrictions to `K` of the functions of `A`.
  let AK := A.map (ContinuousMap.compRightAlgHom ℝ ℝ ⟨((↑) : K → X), continuous_subtypeVal⟩)
  have hAK : AK.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨_, ⟨g, hg, rfl⟩, hgxy⟩ := hA (Subtype.coe_ne_coe.2 hxy)
    exact ⟨_, ⟨_, Subalgebra.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩, by simpa using hgxy⟩
  obtain ⟨⟨_, g, hg, rfl⟩, h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints AK hAK
      (K.domRestrict f) (continuousOn_iff_continuous_domRestrict.1 hf) ε hε
  refine ⟨g, mem_image_of_mem _ hg, fun x hx ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  simpa using h ⟨x, hx⟩
