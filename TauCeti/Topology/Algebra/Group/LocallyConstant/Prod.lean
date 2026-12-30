/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Locally constant functions of two variables on a compact group

A locally constant function on `G × G`, for a compact topological group `G`, is invariant under
right translation by a single open subgroup of `G` in both variables. This is the uniform
invariance `TauCeti.isOpen_rightTranslationStabilizer` for the compact group `G × G`.

## Main results

* `TauCeti.exists_openSubgroup_apply_mul_mul_eq`: a locally constant function of two variables in a
  compact group is uniformly invariant under translation in both variables.
-/

public section

namespace TauCeti

/-- A locally constant function of two variables in a compact group is invariant under right
translation by an open subgroup in both variables. -/
theorem exists_openSubgroup_apply_mul_mul_eq {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {c : G → G → X}
    (hc : IsLocallyConstant (Function.uncurry c)) :
    ∃ V : OpenSubgroup G, ∀ x y, ∀ u ∈ V, ∀ v ∈ V, c (x * u) (y * v) = c x y := by
  let S : OpenSubgroup (G × G) :=
    ⟨rightTranslationStabilizer (Function.uncurry c), isOpen_rightTranslationStabilizer hc⟩
  refine ⟨S.comap (MonoidHom.inl G G) (Continuous.prodMk_left 1) ⊓
      S.comap (MonoidHom.inr G G) (Continuous.prodMk_right 1),
    fun x y u hu v hv ↦ ?_⟩
  have h : (u, v) ∈ rightTranslationStabilizer (Function.uncurry c) := by
    have h := mul_mem (OpenSubgroup.mem_comap.1 hu.1) (OpenSubgroup.mem_comap.1 hv.2)
    rwa [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] at h
  exact mem_rightTranslationStabilizer.1 h (x, y)

end TauCeti
