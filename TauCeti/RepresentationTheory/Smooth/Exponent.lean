/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Exponents of smooth representations at a compact subgroup

Let `ρ` be a smooth representation of a topological group `G` (with separately continuous
multiplication) on a module `V` over a commutative ring `A`, let `C` be a compact subgroup of `G`
whose pro-order is invertible in `A`, and let `e_C` be the averaging projector
`Representation.smoothAverage (ρ.comp C.subtype) hC` onto `V^C`. Given a submonoid `T` of `G` and
a monoid homomorphism `ξ : T →* A`, a linear map `ℓ : V →ₗ[A] W` is an **exponent** for `ξ`
(`Representation.IsExponent`) if `ℓ (ρ t (e_C v)) = ξ t • ℓ v` for every `t ∈ T` and `v ∈ V`.

Evaluating at `t = 1` shows that `ℓ ∘ e_C = ℓ` and hence `ℓ` is `C`-invariant. Whenever every
`c ∈ C` factors as `c = a * b` with `t a t⁻¹ ∈ C` and `ρ b v = v` (in particular whenever `t`
normalises `C`, such as a diagonal matrix with unit entries normalising the pro-`p` Iwahori
subgroup `I₁` of `GL_N`), the linear map `z ↦ ℓ (ρ t z)` is constant on the `C`-orbit of `v`, so
the averaging projector `e_C` drops out and `ℓ (ρ t v) = ξ t • ℓ v`.

## Main definitions

* `Representation.IsExponent`: `ℓ (ρ t (e_C v)) = ξ t • ℓ v` for all `t ∈ T` and `v ∈ V`.

## Main results

* `Representation.isExponent_iff`, `Representation.IsExponent.apply`:
  characterization and elimination of the exponent identity `ℓ (ρ t (e_C v)) = ξ t • ℓ v`.
* `Representation.IsExponent.map_eq_zero_of_map_apply_pow_smoothAverage_eq_zero`:
  if `ξ s` acts regularly on `W` and `ℓ (ρ (s ^ n) (e_C v)) = 0` for some `n`, then `ℓ v = 0`.
* `Representation.IsExponent.map_smoothAverage`, `Representation.IsExponent.comp_smoothAverage`:
  `ℓ (e_C v) = ℓ v` and `ℓ ∘ₗ e_C = ℓ`.
* `Representation.IsExponent.map_smoothAverage_of_ker`: if `S : V →ₗ[A] W'` satisfies
  `S (e_C z) = S z` on `ker ℓ`, then `S (e_C v) = S v` for all `v ∈ V`.
* `Representation.IsExponent.map_apply_of_mem`: `ℓ (ρ c v) = ℓ v` for `c ∈ C`.
* `Representation.IsExponent.map_apply_of_factor`: if every `c ∈ C` factors as `c = a * b` with
  `t a t⁻¹ ∈ C` and `ρ b v = v`, then `ℓ (ρ t v) = ξ t • ℓ v`.
* `Representation.IsExponent.map_apply_of_conj_mem`: if `t c t⁻¹ ∈ C` for every `c ∈ C`, then
  `ℓ (ρ t v) = ξ t • ℓ v` for every `v ∈ V`.
* `Representation.IsExponent.smul_map_apply_eq_of_conj_mem`:
  `ξ t • ℓ (ρ g v) = a • ℓ (ρ g v)` when `t` normalises `C`, `t * g = g * s`, and `ρ s v = a • v`.
* `Representation.IsExponent.apply_eq_or_map_apply_eq_zero_of_conj_mem`:
  under `NoZeroSMulDivisors A W`, `ξ t = a ∨ ℓ (ρ g v) = 0`.
* `Representation.IsExponent.smul_eq_self_of_mem`,
  `Representation.IsExponent.eq_zero_of_apply_ne_one`: `ξ t • ℓ v = ℓ v` for `t ∈ T` with
  `(t : G) ∈ C`, and under `NoZeroSMulDivisors A W`, `ξ t ≠ 1` forces `ℓ = 0`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).

Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` (`New.IsExponent.apply_compactMean`,
`New.IsExponent.apply_proIwahori`, `New.IsExponent.apply_diagGL_unit`) and
`src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(`New.IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero` and the averaging-invariance step
in `New.IsExponent.exists_sorted`) in grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC), generalised
from the pro-`p` Iwahori subgroup of `GL_N(F)` to an arbitrary compact subgroup `C` of invertible
pro-order and submonoid `T`.
-/

public section

namespace Representation

variable {A G V W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ξ : T →* A} {ℓ : V →ₗ[A] W}

/-- A linear map `ℓ : V →ₗ[A] W` is an **exponent** for a smooth representation `ρ` at a compact
subgroup `C` and submonoid `T` with character `ξ : T →* A` if `ℓ (ρ t (e_C v)) = ξ t • ℓ v` for
every `t ∈ T` and `v ∈ V`. -/
def IsExponent (ρ : Representation A G V) [IsSmooth ρ]
    (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)
    (T : Submonoid G) (ξ : T →* A) (ℓ : V →ₗ[A] W) : Prop :=
  ∀ (t : T) (v : V), ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v

/-- Characterization of `Representation.IsExponent`. -/
theorem isExponent_iff :
    IsExponent ρ C hC T ξ ℓ ↔
      ∀ (t : T) (v : V), ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v :=
  Iff.rfl

/-- Applying an exponent `ℓ` to `ρ t (e_C v)` scales `ℓ v` by `ξ t`. -/
theorem IsExponent.apply (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) (v : V) :
    ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v :=
  hℓ t v

/-- If `ℓ` is an exponent for `(C, T, ξ)` and `ξ s` acts regularly on `W`, then `ℓ v = 0` whenever
`ℓ (ρ (s ^ n) (e_C v)) = 0` for some `n : ℕ`. -/
theorem IsExponent.map_eq_zero_of_map_apply_pow_smoothAverage_eq_zero
    (hℓ : IsExponent ρ C hC T ξ ℓ) {s : T} (hs : IsSMulRegular W (ξ s)) {v : V} {n : ℕ}
    (h : ℓ (ρ ((s : G) ^ n) (smoothAverage (ρ.comp C.subtype) hC v)) = 0) :
    ℓ v = 0 := by
  rw [← SubmonoidClass.coe_pow, hℓ.apply (s ^ n) v, map_pow] at h
  exact hs.pow n (h.trans (smul_zero _).symm)

/-- An exponent `ℓ` is invariant under the averaging projector `e_C`: `ℓ (e_C v) = ℓ v`. -/
theorem IsExponent.map_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) (v : V) :
    ℓ (smoothAverage (ρ.comp C.subtype) hC v) = ℓ v := by
  simpa using hℓ.apply 1 v

/-- An exponent `ℓ` satisfies `ℓ ∘ e_C = ℓ` as linear maps. -/
theorem IsExponent.comp_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) :
    ℓ ∘ₗ smoothAverage (ρ.comp C.subtype) hC = ℓ :=
  LinearMap.ext hℓ.map_smoothAverage

/-- If `ℓ` is an exponent for `(T, ξ)` and `S : V →ₗ[A] W'` satisfies `S (e_C z) = S z` on
`ker ℓ` (in particular, if `S` satisfies an exponent identity on `ker ℓ`), then
`S (e_C v) = S v` for all `v ∈ V`. -/
theorem IsExponent.map_smoothAverage_of_ker (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ z : V, ℓ z = 0 → S (smoothAverage (ρ.comp C.subtype) hC z) = S z) (v : V) :
    S (smoothAverage (ρ.comp C.subtype) hC v) = S v := by
  have hz : ℓ (v - smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    simp [hℓ.map_smoothAverage]
  have he :
      smoothAverage (ρ.comp C.subtype) hC (v - smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    rw [map_sub, smoothAverage_smoothAverage, sub_self]
  have h0 : S v - S (smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    simpa [he] using (hS _ hz).symm
  exact (sub_eq_zero.mp h0).symm

/-- An exponent `ℓ` is invariant under the compact subgroup `C`: `ℓ (ρ c v) = ℓ v` for `c ∈ C`. -/
theorem IsExponent.map_apply_of_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {c : G} (hc : c ∈ C) (v : V) :
    ℓ (ρ c v) = ℓ v := by
  rw [← hℓ.map_smoothAverage (ρ c v), ← hℓ.map_smoothAverage v]
  exact congrArg ℓ (smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ v)

/-- If `t ∈ T` and every `c ∈ C` factors as `c = a * b` with `t a t⁻¹ ∈ C` and `ρ b v = v`, then
the averaging projector drops out of the exponent identity at `(t, v)`: `ℓ (ρ t v) = ξ t • ℓ v`. -/
theorem IsExponent.map_apply_of_factor (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T} {v : V}
    (ht : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ (t : G) * a * (t : G)⁻¹ ∈ C ∧ ρ b v = v) :
    ℓ (ρ t v) = ξ t • ℓ v := by
  rw [← hℓ.apply t v]
  exact (map_apply_smoothAverage_of_factor ρ C hC ℓ
    (fun c hc w ↦ hℓ.map_apply_of_mem hc w) ht).symm

/-- If `t ∈ T` conjugates `C` into `C` (`t c t⁻¹ ∈ C` for all `c ∈ C`), then `ℓ (ρ t v) = ξ t • ℓ v`
for every `v ∈ V`, without the averaging projector. -/
theorem IsExponent.map_apply_of_conj_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C) (v : V) :
    ℓ (ρ t v) = ξ t • ℓ v :=
  hℓ.map_apply_of_factor fun c hc ↦ ⟨c, 1, (mul_one c).symm, ht c hc, by simp⟩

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

/-- For an exponent `ℓ` of `(C, T, ξ)`, any `t ∈ T` lying in `C` satisfies `ξ t • ℓ v = ℓ v` for
all `v`. -/
theorem IsExponent.smul_eq_self_of_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : (t : G) ∈ C) (v : V) : ξ t • ℓ v = ℓ v := by
  have hfix : ρ t (smoothAverage (ρ.comp C.subtype) hC v) = smoothAverage (ρ.comp C.subtype) hC v :=
    apply_smoothAverage_apply (ρ.comp C.subtype) hC ⟨t, ht⟩ v
  rw [← hℓ.apply t v, hfix, hℓ.map_smoothAverage]

/-- Under `NoZeroSMulDivisors A W`, if `ξ` is nontrivial at some `t ∈ T` with `(t : G) ∈ C`, then
every exponent `ℓ : V →ₗ[A] W` for `(C, T, ξ)` is zero. -/
theorem IsExponent.eq_zero_of_apply_ne_one [NoZeroSMulDivisors A W] (hℓ : IsExponent ρ C hC T ξ ℓ)
    {t : T} (ht : (t : G) ∈ C) (hξ : ξ t ≠ 1) : ℓ = 0 := by
  ext v
  have h : (ξ t - 1) • ℓ v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hℓ.smul_eq_self_of_mem ht v
  exact (eq_zero_or_eq_zero_of_smul_eq_zero h).resolve_left (sub_ne_zero.mpr hξ)

end Representation
