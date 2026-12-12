/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Postcomposition of contractible free loops
-/

public section

namespace TauCeti

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous map sends contractible free loops to contractible free loops. -/
theorem comp_mem_contractibleLoops (g : C(M, N)) {γ : C(Circle, M)}
    (hγ : γ ∈ contractibleLoops M) : g.comp γ ∈ contractibleLoops N := by
  obtain ⟨p, hp⟩ := mem_contractibleLoops_iff.mp hγ
  refine mem_contractibleLoops_iff.mpr ⟨g p, ?_⟩
  have h := hp.map (ContinuousMap.continuous_postcomp g)
  have heq : g.comp (ContinuousMap.const Circle p) = ContinuousMap.const Circle (g p) := by
    ext
    rfl
  rwa [heq] at h

/-- Postcomposition as a continuous map of contractible free-loop spaces. -/
noncomputable def mapContractibleLoops (g : C(M, N)) :
    C(contractibleLoops M, contractibleLoops N) where
  toFun γ := ⟨g.comp γ.val, comp_mem_contractibleLoops g γ.property⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp g).comp continuous_subtypeVal).subtype_mk _

/-- The underlying loop of the image is the composite with the given continuous map. -/
@[simp]
theorem coe_mapContractibleLoops (g : C(M, N)) (γ : contractibleLoops M) :
    (mapContractibleLoops g γ : C(Circle, N)) = g.comp γ.val := by
  simp [mapContractibleLoops]

/-- Mapping a constant loop gives the constant loop at the image point. -/
@[simp]
theorem mapContractibleLoops_constContractibleLoop (g : C(M, N)) (x : M) :
    mapContractibleLoops g (constContractibleLoop x) = constContractibleLoop (g x) := by
  apply Subtype.ext
  ext z
  simp

end TauCeti
