/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.Module.LinearMap.End
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Endomorphisms and linear maps of derived complete modules

Let `I` be an ideal of a commutative ring `R`, and let `M` be a derived `I`-complete `R`-module.
This file develops the basic properties of linear maps into `M` and endomorphisms of `M`:

* For any `R`-module `N`, the module `N →ₗ[R] M` of `R`-linear maps into `M` is again derived
  `I`-complete (`TauCeti.IsDerivedComplete.linearMap`), because the telescope map on `N →ₗ[R] M`
  acts pointwise on `M`. In particular, `Module.End R M` is derived `I`-complete.
* For every `f ∈ I` and every endomorphism `W : Module.End R M`, the operator `1 - f • W` is
  bijective (`TauCeti.IsDerivedComplete.bijective_one_sub_smul`), hence a unit of `Module.End R M`
  (`TauCeti.IsDerivedComplete.isUnit_one_sub_smul`). Injectivity follows by applying the telescope
  map to the orbit `n ↦ W^[n] x`, and surjectivity follows from successive approximation
  (`TauCeti.IsDerivedComplete.subset_range_of_subset_range_add_smul`).
* Consequently, for every `f ∈ I`, the scalar endomorphism `algebraMap R (Module.End R M) f` lies
  in the Jacobson radical of `Module.End R M`
  (`TauCeti.IsDerivedComplete.algebraMap_mem_jacobson_end`), generalizing
  `TauCeti.IsDerivedComplete.le_jacobson` from the ring `R` to an arbitrary derived `I`-complete
  module `M`.
* More generally, bijectivity of an `R`-linear map `u : M →ₗ[R] N` is preserved under perturbations
  by `f • w` for `f ∈ I` (`TauCeti.IsDerivedComplete.bijective_sub_smul`,
  `TauCeti.IsDerivedComplete.bijective_add_smul`,
  `TauCeti.IsDerivedComplete.bijective_iff_of_sub_eq_smul`), with no completeness assumption on `N`.

## Main results

* `TauCeti.IsDerivedComplete.linearMap`: `N →ₗ[R] M` is derived `I`-complete whenever `M` is.
* `TauCeti.IsDerivedComplete.bijective_one_sub_smul`: `1 - f • W` is bijective for `f ∈ I` and
  `W : Module.End R M`.
* `TauCeti.IsDerivedComplete.isUnit_one_sub_smul`,
  `TauCeti.IsDerivedComplete.isUnit_one_add_smul`: `1 - f • W` and `1 + f • W` are units in
  `Module.End R M`.
* `TauCeti.IsDerivedComplete.algebraMap_mem_jacobson_end`: `algebraMap R (Module.End R M) f` lies
  in `Ring.jacobson (Module.End R M)` for every `f ∈ I`.
* `TauCeti.IsDerivedComplete.bijective_sub_smul`,
  `TauCeti.IsDerivedComplete.bijective_add_smul`,
  `TauCeti.IsDerivedComplete.bijective_iff_of_sub_eq_smul`: bijectivity of linear maps out of `M`
  is invariant under perturbations by `f • w` with `f ∈ I`.

## References

* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), Tags 091N and 091P.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`
(`New.Variety.IsCompleteTorsionFree.bijective_one_sub_smul`).
-/

public section

open Function
open scoped Pointwise

namespace TauCeti.IsDerivedComplete

variable {R : Type*} [CommRing R] {I : Ideal R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If `M` is derived `I`-complete, then `N →ₗ[R] M` is derived `I`-complete for every `R`-module
`N`. In particular, `Module.End R M` is derived `I`-complete. -/
theorem linearMap (hM : IsDerivedComplete I M) : IsDerivedComplete I (N →ₗ[R] M) := by
  refine isDerivedComplete_iff.mpr fun f hf ↦
    ⟨fun φ ψ hφψ ↦ funext fun n ↦ LinearMap.ext fun x ↦ ?_, fun ψ ↦ ?_⟩
  · have h : telescope M f (fun k ↦ φ k x) = telescope M f (fun k ↦ ψ k x) :=
      funext fun k ↦ by simpa [telescope_apply] using LinearMap.congr_fun (congrFun hφψ k) x
    exact congrFun ((hM.bijective hf).injective h) n
  · choose z hz using fun x : N ↦ (hM.bijective hf).surjective fun k ↦ ψ k x
    have hadd (x y : N) : z (x + y) = z x + z y :=
      (hM.bijective hf).injective <| by rw [map_add, hz, hz, hz]; ext k; simp
    have hsmul (r : R) (x : N) : z (r • x) = r • z x :=
      (hM.bijective hf).injective <| by rw [map_smul, hz, hz]; ext k; simp
    refine ⟨fun n ↦
      { toFun := fun x ↦ z x n
        map_add' := fun x y ↦ congrFun (hadd x y) n
        map_smul' := fun r x ↦ congrFun (hsmul r x) n },
      funext fun n ↦ LinearMap.ext fun x ↦ ?_⟩
    simpa [telescope_apply] using congrFun (hz x) n

/-- **Neumann invertibility on derived complete modules.** If `M` is derived `I`-complete and
`f ∈ I`, then `1 - f • W` is bijective for every `R`-linear endomorphism `W` of `M`. -/
theorem bijective_one_sub_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    (W : Module.End R M) : Bijective (1 - f • W : Module.End R M) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have htel : telescope M f (fun n ↦ (W ^ n) x) = 0 := funext fun n ↦ by
      rw [telescope_apply, Pi.zero_apply, pow_succ, mul_apply_eq_comp, ← map_smul, ← map_sub]
      have hx' : x - f • W x = 0 := by simpa using hx
      rw [hx', map_zero]
    have hzero : (fun n ↦ (W ^ n) x) = 0 := (map_eq_zero_iff _ (hM.bijective hf).injective).mp htel
    simpa using congrFun hzero 0
  · have hsub : (Set.univ : Set M) ⊆ (LinearMap.range (1 - f • W) : Set M) + f • Set.univ := by
      intro y _
      exact ⟨(1 - f • W) y, ⟨y, rfl⟩, f • W y, Set.smul_mem_smul_set trivial, by simp⟩
    exact hM.subset_range_of_subset_range_add_smul hM hf (1 - f • W) hsub trivial

/-- If `M` is derived `I`-complete and `f ∈ I`, then `1 - f • W` is a unit of `Module.End R M` for
every `W : Module.End R M`. -/
theorem isUnit_one_sub_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    (W : Module.End R M) : IsUnit (1 - f • W) :=
  (Module.End.isUnit_iff _).mpr (hM.bijective_one_sub_smul hf W)

/-- If `M` is derived `I`-complete and `f ∈ I`, then `1 + f • W` is a unit of `Module.End R M` for
every `W : Module.End R M`. -/
theorem isUnit_one_add_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    (W : Module.End R M) : IsUnit (1 + f • W) := by
  simpa [sub_neg_eq_add] using hM.isUnit_one_sub_smul hf (-W)

/-- If `M` is derived `I`-complete and `f ∈ I`, then the scalar endomorphism
`algebraMap R (Module.End R M) f` lies in the Jacobson radical of `Module.End R M`. -/
theorem algebraMap_mem_jacobson_end (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) :
    algebraMap R (Module.End R M) f ∈ Ring.jacobson (Module.End R M) := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun W ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact hM.isUnit_one_add_smul hf W

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u : M →ₗ[R] N` is bijective, then `u - f • w` is
bijective for every `w : M →ₗ[R] N`. No completeness assumption on `N` is needed. -/
theorem bijective_sub_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u - f • w) := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective u hu
  have hcomp : u - f • w = e.toLinearMap ∘ₗ (1 - f • (e.symm.toLinearMap ∘ₗ w)) := by
    ext x
    simp [e]
  rw [hcomp]
  exact e.bijective.comp (hM.bijective_one_sub_smul hf (e.symm.toLinearMap ∘ₗ w))

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u : M →ₗ[R] N` is bijective, then `u + f • w` is
bijective for every `w : M →ₗ[R] N`. No completeness assumption on `N` is needed. -/
theorem bijective_add_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u + f • w) := by
  simpa [sub_neg_eq_add] using hM.bijective_sub_smul hf hu (-w)

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u - v = f • w` for linear maps
`u, v, w : M →ₗ[R] N`, then `u` is bijective if and only if `v` is bijective. -/
theorem bijective_iff_of_sub_eq_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {u v w : M →ₗ[R] N} (h : u - v = f • w) : Bijective u ↔ Bijective v := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hv : v = u - f • w := (sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp h ▸ add_comm _ _)).symm
    exact hv ▸ hM.bijective_sub_smul hf hu w
  · have hu : u = v + f • w := by rw [← h, add_sub_cancel]
    exact hu ▸ hM.bijective_add_smul hf hv w

end TauCeti.IsDerivedComplete
