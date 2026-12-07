/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.LinearMap.End
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Endomorphisms, algebras, and linear maps of derived complete modules

Let `I` be an ideal of a commutative ring `R`, and let `M` be a derived `I`-complete `R`-module.
This file develops the basic properties of linear maps into `M`, endomorphisms of `M`, and
`R`-algebras that are derived `I`-complete as `R`-modules:

* For any `R`-module `N`, the module `N →ₗ[R] M` of `R`-linear maps into `M` is again derived
  `I`-complete (`TauCeti.IsDerivedComplete.linearMap`), because the telescope map on `N →ₗ[R] M`
  acts pointwise on `M`. In particular, `Module.End R M` is derived `I`-complete.
* For every `f ∈ I` and every endomorphism `W : Module.End R M`, the operator `1 - f • W` is
  bijective (`TauCeti.IsDerivedComplete.bijective_one_sub_smul`). Injectivity follows by applying
  the telescope map to the orbit `n ↦ (W ^ n) x`, and surjectivity follows from successive
  approximation (`TauCeti.IsDerivedComplete.subset_range_of_subset_range_add_smul`).
* For any (not necessarily commutative) `R`-algebra `A` that is derived `I`-complete as an
  `R`-module, applying bijectivity to left and right multiplication shows that `1 - f • a` and
  `1 + f • a` are units of `A` for all `f ∈ I` and `a : A`
  (`TauCeti.IsDerivedComplete.isUnit_one_sub_smul`,
  `TauCeti.IsDerivedComplete.isUnit_one_add_smul`), and hence `I.map (algebraMap R A)` lies in the
  Jacobson radical `Ring.jacobson A` (`TauCeti.IsDerivedComplete.map_le_jacobson`). Specializing
  to `A = R` and `A = Module.End R M` (via `linearMap`) yields
  `TauCeti.IsDerivedComplete.le_jacobson` and `TauCeti.IsDerivedComplete.map_le_jacobson_end`.
* More generally, bijectivity of an `R`-linear map `u : M →ₗ[R] N` is preserved under perturbations
  by `f • w` for `f ∈ I` (`TauCeti.IsDerivedComplete.bijective_sub_smul`,
  `TauCeti.IsDerivedComplete.bijective_add_smul`,
  `TauCeti.IsDerivedComplete.bijective_iff_of_sub_eq_smul`), with no completeness assumption on `N`.

## Main results

* `TauCeti.IsDerivedComplete.linearMap`: `N →ₗ[R] M` is derived `I`-complete whenever `M` is.
* `TauCeti.IsDerivedComplete.bijective_one_sub_smul`: `1 - f • W` is bijective for `f ∈ I` and
  `W : Module.End R M`.
* `TauCeti.IsDerivedComplete.isUnit_one_sub_smul`,
  `TauCeti.IsDerivedComplete.isUnit_one_add_smul`: `1 - f • a` and `1 + f • a` are units in any
  derived `I`-complete `R`-algebra `A`.
* `TauCeti.IsDerivedComplete.map_le_jacobson`, `TauCeti.IsDerivedComplete.algebraMap_mem_jacobson`:
  `I.map (algebraMap R A) ≤ Ring.jacobson A` for any derived `I`-complete `R`-algebra `A`.
* `TauCeti.IsDerivedComplete.le_jacobson`, `TauCeti.IsDerivedComplete.map_le_jacobson_end`:
  specializations to `A = R` and `A = Module.End R M`.
* `IsAdicComplete.map_le_of_isMaximal`: every maximal ideal of an `I`-adically complete `R`-algebra
  contains `I.map (algebraMap R A)`.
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
  {M : Type*} [AddCommGroup M] [Module R M]

/-- If `M` is derived `I`-complete, then `N →ₗ[R] M` is derived `I`-complete for every `R`-module
`N`. In particular, `Module.End R M` is derived `I`-complete. -/
theorem linearMap {N : Type*} [AddCommMonoid N] [Module R N] (hM : IsDerivedComplete I M) :
    IsDerivedComplete I (N →ₗ[R] M) := by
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
      calc telescope M f (fun n ↦ (W ^ n) x) n
          = (W ^ n) ((1 - f • W) x) := by simp [telescope_apply, pow_succ]
        _ = 0 := by rw [hx, map_zero]
    have hzero : (fun n ↦ (W ^ n) x) = 0 := (map_eq_zero_iff _ (hM.bijective hf).injective).mp htel
    simpa using congrFun hzero 0
  · have hsub : (Set.univ : Set M) ⊆ (LinearMap.range (1 - f • W) : Set M) + f • Set.univ := by
      intro y _
      exact ⟨(1 - f • W) y, ⟨y, rfl⟩, f • W y, Set.smul_mem_smul_set trivial, by simp⟩
    exact hM.subset_range_of_subset_range_add_smul hM hf (1 - f • W) hsub trivial

/-- **Neumann invertibility in derived complete algebras.** If an `R`-algebra `A` is derived
`I`-complete as an `R`-module and `f ∈ I`, then `1 - f • a` is a unit of `A` for every `a : A`. -/
theorem isUnit_one_sub_smul {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) (a : A) : IsUnit (1 - f • a) := by
  obtain ⟨b, hb⟩ := (hA.bijective_one_sub_smul hf (LinearMap.mulLeft R a)).surjective 1
  obtain ⟨c, hc⟩ := (hA.bijective_one_sub_smul hf (LinearMap.mulRight R a)).surjective 1
  have hb' : (1 - f • a) * b = 1 := by simpa [sub_mul, smul_mul_assoc] using hb
  have hc' : c * (1 - f • a) = 1 := by simpa [mul_sub, mul_smul_comm] using hc
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨b, hb'⟩, ⟨c, hc'⟩⟩

/-- If an `R`-algebra `A` is derived `I`-complete as an `R`-module and `f ∈ I`, then `1 + f • a` is
a unit of `A` for every `a : A`. -/
theorem isUnit_one_add_smul {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) (a : A) : IsUnit (1 + f • a) := by
  simpa [sub_neg_eq_add] using hA.isUnit_one_sub_smul hf (-a)

/-- If an `R`-algebra `A` is derived `I`-complete as an `R`-module, then the extension of `I` to `A`
lies in the Jacobson radical of `A`. -/
theorem map_le_jacobson {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A) :
    I.map (algebraMap R A) ≤ Ring.jacobson A :=
  Ideal.map_le_iff_le_comap.mpr fun f hf ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun a ↦ by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hA.isUnit_one_add_smul hf a

/-- If an `R`-algebra `A` is derived `I`-complete as an `R`-module and `f ∈ I`, then
`algebraMap R A f` lies in the Jacobson radical of `A`. -/
theorem algebraMap_mem_jacobson {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) : algebraMap R A f ∈ Ring.jacobson A :=
  hA.map_le_jacobson (Ideal.mem_map_of_mem _ hf)

/-- **Derived completeness puts the ideal in the Jacobson radical.** If `R` is derived
`I`-complete, then `I` lies in the Jacobson radical of `R`. -/
theorem le_jacobson (h : IsDerivedComplete I R) : I ≤ Ring.jacobson R := by
  simpa using h.map_le_jacobson

/-- If `M` is derived `I`-complete, then the extension of `I` to `Module.End R M` lies in the
Jacobson radical of `Module.End R M`. -/
theorem map_le_jacobson_end (hM : IsDerivedComplete I M) :
    I.map (algebraMap R (Module.End R M)) ≤ Ring.jacobson (Module.End R M) :=
  hM.linearMap.map_le_jacobson

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u : M →ₗ[R] N` is bijective, then `u - f • w` is
bijective for every `w : M →ₗ[R] N`. No completeness assumption on `N` is needed. -/
theorem bijective_sub_smul {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u - f • w) := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective u hu
  have hcomp : u - f • w = e.toLinearMap ∘ₗ (1 - f • (e.symm.toLinearMap ∘ₗ w)) := by
    ext x
    simp [e]
  rw [hcomp]
  exact e.bijective.comp (hM.bijective_one_sub_smul hf (e.symm.toLinearMap ∘ₗ w))

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u : M →ₗ[R] N` is bijective, then `u + f • w` is
bijective for every `w : M →ₗ[R] N`. No completeness assumption on `N` is needed. -/
theorem bijective_add_smul {N : Type*} [AddCommMonoid N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u + f • w) := by
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  simpa [sub_neg_eq_add] using hM.bijective_sub_smul hf hu (-w)

/-- If `M` is derived `I`-complete, `f ∈ I`, and `u - v = f • w` for linear maps
`u, v, w : M →ₗ[R] N`, then `u` is bijective if and only if `v` is bijective. -/
theorem bijective_iff_of_sub_eq_smul {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {u v w : M →ₗ[R] N} (h : u - v = f • w) : Bijective u ↔ Bijective v := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hv : v = u - f • w := by rw [← h, sub_sub_cancel]
    rw [hv]
    exact hM.bijective_sub_smul hf hu w
  · have hu : u = v + f • w := by rw [← h, add_sub_cancel]
    rw [hu]
    exact hM.bijective_add_smul hf hv w

end TauCeti.IsDerivedComplete

namespace IsAdicComplete

variable {R : Type*} [CommRing R] (I : Ideal R) {A : Type*} [Ring A] [Algebra R A]

/-- **Maximal ideals of a complete algebra contain the ideal.** Every maximal left ideal of an
`I`-adically complete `R`-algebra `A` contains the extension of `I`, since that extension lies in
the Jacobson radical of `A`. -/
theorem map_le_of_isMaximal [IsAdicComplete I A] (𝔫 : Ideal A) [𝔫.IsMaximal] :
    I.map (algebraMap R A) ≤ 𝔫 :=
  (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := A)).map_le_jacobson.trans
    (Ring.jacobson_le_of_isMaximal 𝔫)

end IsAdicComplete
