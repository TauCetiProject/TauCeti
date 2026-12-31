/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic
import TauCeti.Topology.LiftTendstoCofinite

/-!
# Lifting maps out of Tate modules

Let `π : N → N'` be an open surjective continuous linear map of Hausdorff linearly topologized
modules, where `N` is complete and first countable. We show that every continuous linear map from a
Tate module `M` to `N'` lifts to `N`. So Tate modules are projective with respect to these maps, as
projective modules are among discrete modules.

By passing to a retract this is reduced to two cases. If `M` is discrete and free, then every linear
lift is continuous. If `M` is the dual of a free module with basis `J`, then a continuous linear map
out of `M` is the same as a family indexed by `J` which tends to zero, and such families can be
lifted along `π`.

## Main results

* `IsOpenMap.exists_comp_eq_of_isTate`: continuous linear maps out of Tate modules lift.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
-/

public section

open ContinuousLinearMap Filter Topology

namespace TauCeti

variable {R M N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [UniformSpace N]
  [IsUniformAddGroup N] [IsLinearTopology R N] [CompleteSpace N] [T2Space N]
  [(𝓝 (0 : N)).IsCountablyGenerated] [AddCommGroup N'] [Module R N'] [TopologicalSpace N']
  [T2Space N']

/-- **Tate modules are projective.** Let `π : N → N'` be a surjective open continuous linear map of
Hausdorff topological modules, where `N` is complete, first countable and linearly topologized. Then
every continuous linear map from a Tate module to `N'` lifts to a continuous linear map to `N`. -/
theorem _root_.IsOpenMap.exists_comp_eq_of_isTate [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTate R M] {π : N →L[R] N'} (hπ : IsOpenMap π) (hs : Function.Surjective π) (f : M →L[R] N') :
    ∃ g : M →L[R] N, π ∘L g = f := by
  obtain ⟨I, J, _, _, i, r, h⟩ := IsTate.exists_free_retract R M
  obtain ⟨g₁, hg₁⟩ := Module.projective_lifting_property π.toLinearMap
    (f ∘L r ∘L .inl R (I →₀ R) (DiscreteDual R (J →₀ R))).toLinearMap hs
  let f₂ := f ∘L r ∘L .inr R (I →₀ R) (DiscreteDual R (J →₀ R))
  have hmap : map π (𝓝 0) = 𝓝 0 := by
    simpa using hπ.map_nhds_eq (x := 0) π.continuous.continuousAt
  obtain ⟨d, hd, hd0⟩ := exists_lift_tendsto_cofinite_nhds_of_map_eq π hmap _ (fun _ ↦ hs _)
    ((f₂.continuous.tendsto' 0 0 (map_zero _)).comp
      (DiscreteDual.tendsto_coord_cofinite (R := R) (J := J)))
  have hg₂ : π ∘L DiscreteDual.ofNullFamily d hd0 = f₂ :=
    DiscreteDual.continuousLinearMap_ext_coord fun j ↦ by simp [hd]
  refine ⟨(ContinuousLinearMap.coprod ⟨g₁, continuous_of_discreteTopology⟩
    (DiscreteDual.ofNullFamily d hd0)) ∘L i, ?_⟩
  ext m
  have h₁ : π (g₁ (i m).1) = f (r ((i m).1, 0)) := by simpa using LinearMap.congr_fun hg₁ (i m).1
  have h₂ : π (DiscreteDual.ofNullFamily d hd0 (i m).2) = f (r (0, (i m).2)) := by
    simpa [f₂] using congr($hg₂ (i m).2)
  have hri : r (i m) = m := ContinuousLinearMap.leftInverse_of_comp h m
  simp only [comp_apply, coprod_apply, coe_mk', map_add, h₁, h₂]
  simp [← map_add, hri]

end TauCeti
