/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

/-!
# Interaction between exponents and `U`-operators

Let `ρ` be a smooth representation of a topological group `G` (with separately continuous
multiplication) on a module `V` over a commutative ring `A`, let `C` be a compact subgroup of `G`
whose pro-order is invertible in `A`, and let
`e_C = Representation.smoothAverage (ρ.comp C.subtype) hC` be the averaging projector onto `V^C`.

This file records the interaction between exponents (`Representation.IsExponent`) and the
`U`-operators (`Representation.uOperator`, `Representation.invariantsUOperator`):

* Any exponent `ℓ` for `(T, ξ)` is a `ξ`-eigenfunctional for `U_t` on `V^C` (and after `e_C` on all
  of `V`).
* **Kernel-shifted exponents**: if `S : V →ₗ[A] W'` satisfies the exponent identity for
  `η : T →* A` on `ker ℓ` (which automatically implies `S (e_C v) = S v`), and `w ∈ T` satisfies
  `U_w ∘ U_t = U_t ∘ U_w` on `V^C` for all `t ∈ T`, then `S ∘ (ρ w ∘ e_C - ξ w • id)` is an
  exponent for `(T, η)`. This is the step used when exchanging adjacent roots of an exponent via
  an intertwining operator on the kernel of `ℓ`.
* **Eigenvalue compatibility under conjugation**: if `t ∈ T` normalises `C`, `t * g = g * s`, and
  `ρ s v = a • v`, then `ξ t • ℓ (ρ g v) = a • ℓ (ρ g v)`, so `ξ t = a` or `ℓ (ρ g v) = 0`
  whenever `NoZeroSMulDivisors A W`.

## Main results

* `Representation.IsExponent.map_uOperator_smoothAverage`:
  `ℓ (U_t (e_C v)) = ξ t • ℓ v` for all `t : T` and `v : V`.
* `Representation.IsExponent.map_uOperator_apply`:
  `ℓ (U_t v) = ξ t • ℓ v` for all `t : T` and `v ∈ V^C`.
* `Representation.IsExponent.map_invariantsUOperator`:
  `ℓ (invariantsUOperator t v) = ξ t • ℓ v` for all `t : T` and `v : V^C`.
* `Representation.IsExponent.comp_sub_smul`:
  `S ∘ (ρ w ∘ e_C - ξ w • id)` is an exponent for `η` whenever `S` satisfies the `η`-exponent
  identity on `ker ℓ` and `U_w` commutes with `U_t` on `V^C` for all `t : T`.
* `Representation.IsExponent.smul_map_apply_eq_of_conj_mem`:
  `ξ t • ℓ (ρ g v) = a • ℓ (ρ g v)` when `t` normalises `C`, `t * g = g * s`, and `ρ s v = a • v`.
* `Representation.IsExponent.apply_eq_or_map_apply_eq_zero_of_conj_mem`:
  under `NoZeroSMulDivisors A W`, `ξ t = a ∨ ℓ (ρ g v) = 0`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(`New.IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero`, the kernel-shifted exponent
construction in `New.IsExponent.exists_sorted`, and the `U`-operator eigenfunctional step in
`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`), generalised from pro-`p` Iwahori exponents
of `GL_N(F)` to an arbitrary compact subgroup `C` of invertible pro-order and submonoid `T`.
-/

public section

namespace Representation

variable {A G V W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ξ η : T →* A} {ℓ : V →ₗ[A] W}

/-- An exponent `ℓ` for `(T, ξ)` satisfies `ℓ (U_t (e_C v)) = ξ t • ℓ v` for every `t ∈ T` and
`v ∈ V`. -/
theorem IsExponent.map_uOperator_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) (v : V) :
    ℓ (ρ.uOperator C hC t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v := by
  rw [uOperator_apply, hℓ.map_smoothAverage, hℓ.apply]

/-- On `C`-invariant vectors `v ∈ V^C`, an exponent `ℓ` for `(T, ξ)` is a `ξ`-eigenfunctional for
the `U`-operators: `ℓ (U_t v) = ξ t • ℓ v` for every `t ∈ T`. -/
theorem IsExponent.map_uOperator_apply (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ℓ (ρ.uOperator C hC t v) = ξ t • ℓ v := by
  have h := hℓ.map_uOperator_smoothAverage t v
  rwa [smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hv] at h

/-- On `V^C`, an exponent `ℓ` for `(T, ξ)` satisfies `ℓ (invariantsUOperator t v) = ξ t • ℓ v` for
every `t ∈ T` and `v : V^C`. -/
theorem IsExponent.map_invariantsUOperator (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T)
    (v : invariants (ρ.comp C.subtype)) :
    ℓ (ρ.invariantsUOperator C hC t v) = ξ t • ℓ v := by
  rw [coe_invariantsUOperator_apply, hℓ.map_uOperator_apply t v.property]

/-- **Kernel-shifted exponent.** Let `ℓ : V →ₗ[A] W` be an exponent for `(T, ξ)` and let
`S : V →ₗ[A] W'` satisfy the exponent identity for `η : T →* A` on `ker ℓ`. If `w ∈ T` is such
that `U_w` commutes with `U_t` on `V^C` for every `t ∈ T`, then `S ∘ (ρ w ∘ e_C - ξ w • id)` is
an exponent for `(T, η)`. -/
theorem IsExponent.comp_sub_smul (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v)) :
    IsExponent ρ C hC T η
      (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id)) := by
  rw [isExponent_iff]
  intro t v
  set eC := smoothAverage (ρ.comp C.subtype) hC
  let L : V →ₗ[A] V := ρ w ∘ₗ eC - ξ w • LinearMap.id
  have hSC (u : V) : S (eC u) = S u := by
    have hz : ℓ (u - eC u) = 0 := by simp [eC, hℓ.map_smoothAverage]
    have he : eC (u - eC u) = 0 := by
      rw [map_sub, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC
        (smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC u), sub_self]
    have h0 : S u - S (eC u) = 0 := by simpa [he] using (hS 1 (u - eC u) hz).symm
    exact (sub_eq_zero.mp h0).symm
  have hv : eC v ∈ invariants (ρ.comp C.subtype) :=
    smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC v
  have hker : ℓ (L v) = 0 := by
    simp [L, eC, hℓ.apply]
  have hswap : S (ρ w (eC (ρ t (eC v)))) = S (ρ t (eC (ρ w (eC v)))) := by
    calc
      S (ρ w (eC (ρ t (eC v))))
          = S (ρ.uOperator C hC w (ρ.uOperator C hC t (eC v))) := by
            rw [← hSC, uOperator_apply, uOperator_apply]
      _ = S (ρ.uOperator C hC t (ρ.uOperator C hC w (eC v))) := by
            rw [hcomm t _ hv]
      _ = S (ρ t (eC (ρ w (eC v)))) := by
            rw [uOperator_apply, uOperator_apply, hSC]
  calc
    (S ∘ₗ L) (ρ t (eC v))
        = S (ρ w (eC (ρ t (eC v)))) - ξ w • S (ρ t (eC v)) := by
          simp [L]
    _ = S (ρ t (eC (L v))) := by
          rw [hswap]
          simp [L]
    _ = η t • (S ∘ₗ L) v :=
          hS t _ hker

/-- If `ℓ` is an exponent for `(T, ξ)`, `t ∈ T` normalises `C`, `t * g = g * s`, and
`ρ s v = a • v`, then `ξ t • ℓ (ρ g v) = a • ℓ (ρ g v)`. -/
theorem IsExponent.smul_map_apply_eq_of_conj_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C) {g s : G} (hgs : (t : G) * g = g * s)
    {v : V} {a : A} (hv : ρ s v = a • v) :
    ξ t • ℓ (ρ g v) = a • ℓ (ρ g v) := by
  calc
    ξ t • ℓ (ρ g v) = ℓ (ρ t (ρ g v)) := (hℓ.map_apply_of_conj_mem ht (ρ g v)).symm
    _ = ℓ (ρ g (ρ s v)) := by
          rw [← mul_apply_eq_comp, ← map_mul, hgs, map_mul, mul_apply_eq_comp]
    _ = a • ℓ (ρ g v) := by rw [hv, map_smul, map_smul]

/-- Under `NoZeroSMulDivisors A W`, if `ℓ` is an exponent for `(T, ξ)`, `t ∈ T` normalises `C`,
`t * g = g * s`, and `ρ s v = a • v`, then either `ξ t = a` or `ℓ (ρ g v) = 0`. -/
theorem IsExponent.apply_eq_or_map_apply_eq_zero_of_conj_mem [NoZeroSMulDivisors A W]
    (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T} (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C)
    {g s : G} (hgs : (t : G) * g = g * s) {v : V} {a : A} (hv : ρ s v = a • v) :
    ξ t = a ∨ ℓ (ρ g v) = 0 := by
  have h : (ξ t - a) • ℓ (ρ g v) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hℓ.smul_map_apply_eq_of_conj_mem ht hgs hv
  exact (eq_zero_or_eq_zero_of_smul_eq_zero h).imp_left sub_eq_zero.mp

end Representation
