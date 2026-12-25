/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.FractionalIdeal.Saturation
public import TauCeti.RingTheory.FractionalIdeal.Section

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Fractional ideal of a linear map between generic fibres

Let `R` be a domain with fraction field `K`, and let `φ : K ⊗ M → K ⊗ N` be a nonzero `K`-linear
map between the generic fibres of two `R`-modules. The scalars `a : K` for which `a • φ` sends the
image of `M` into the image of `N` form a fractional ideal, when `N` is finitely generated. It
measures how far `φ` is from an integral map: it contains `1` exactly when `φ` sends the image of
`M` into the image of `N`.

Let `R` be the ring of integers of a number field, and let `M` and `N` be lattices. Let `‖φ‖_𝔭` be
the operator norm of `φ` for the two lattices at a prime `𝔭`, and let `c_𝔭` be the multiplicity of
`𝔭` in the ideal `I_φ` of `φ`. By `TauCeti.FractionalIdeal.count_ofLinearMap_le_iff`, `𝔭^{-c_𝔭}` is
the smallest power of `𝔭` with `φ(M_𝔭) ⊆ 𝔭^{-c_𝔭} N_𝔭`. Then `log ‖φ‖_𝔭 = c_𝔭 * log N(𝔭)`. So
`log N(I_φ)` is the sum of `log ‖φ‖_𝔭` over all primes, the contribution of the finite places to the
height of `φ` before the division by the degree of the number field.

For the map `K ⊗ R → K ⊗ N` that sends `1` to a generic section `t` of a rank-one module, this is
the fractional ideal `TauCeti.FractionalIdeal.ofSection` of `t`.

## Main declarations

* `TauCeti.FractionalIdeal.ofLinearMap`: the fractional ideal of a nonzero linear map, with its
  membership criterion `TauCeti.FractionalIdeal.mem_ofLinearMap_iff`.
* `TauCeti.FractionalIdeal.ofLinearMap_ne_zero`: it is nonzero when `M` is finitely generated.
* `TauCeti.FractionalIdeal.ofLinearMap_smul`: scaling `φ` by `a` multiplies the ideal by `a⁻¹`.
* `TauCeti.FractionalIdeal.ofLinearMap_mul_ofLinearMap_le`: the product of the ideals of `ψ` and
  `φ` lies in the ideal of `ψ ∘ φ`.
* `TauCeti.FractionalIdeal.one_le_ofLinearMap_iff`: the ideal contains `1` exactly when `φ` is
  integral.
* `TauCeti.FractionalIdeal.count_ofLinearMap_le_iff`: over a Dedekind domain, the multiplicity of a
  prime `v` in the ideal is at most `a` exactly when `φ` maps the local lattice `M_v` into
  `v^{-a} N_v`.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti.FractionalIdeal

open IsDedekindDomain _root_.FractionalIdeal

variable {R K M N P : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

section Target

variable [Module.Finite R N]

/-- The fractional ideal of scalars `a` for which `a • φ` sends the image of `M` into the image of
`N`, where `φ` is a nonzero linear map between the generic fibres of `M` and `N` and `N` is finitely
generated. -/
def ofLinearMap (φ : K ⊗[R] M →ₗ[K] K ⊗[R] N) (hφ : φ ≠ 0) : FractionalIdeal R⁰ K :=
  ⟨⨅ x : M, (LinearMap.range (TensorProduct.mk R K N 1)).comap
      ((LinearMap.toSpanSingleton K (K ⊗[R] N) (φ (1 ⊗ₜ x))).restrictScalars R), by
    obtain ⟨x, hx⟩ : ∃ x : M, φ (1 ⊗ₜ x) ≠ 0 := by
      by_contra! h
      exact hφ (by ext x; simpa using h x)
    -- A functional with value one at `φ (1 ⊗ x)` embeds the scalars into the image of `N`.
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
    refine isFractional_of_le (J := ⟨LinearMap.range
      ((l.restrictScalars R).comp (TensorProduct.mk R K N 1)),
      isFractional_of_fg (Submodule.fg_range _)⟩) ((iInf_le _ x).trans ?_)
    rintro a ⟨y, hy⟩
    exact ⟨y, by simpa [hl] using congrArg l hy⟩⟩

/-- A scalar `a` is in the fractional ideal of `φ` exactly when `a • φ` sends the image of `M` into
the image of `N`. -/
theorem mem_ofLinearMap_iff {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) {a : K} :
    a ∈ ofLinearMap φ hφ ↔ ∀ x : M, ∃ y : N, a • φ (1 ⊗ₜ x) = 1 ⊗ₜ[R] y := by
  rw [← mem_coeToSubmodule, ofLinearMap, coeToSubmodule_mk, Submodule.mem_iInf]
  simp [eq_comm]

/-- The fractional ideal of a nonzero linear map out of a finitely generated module is nonzero, by
clearing the denominators of the images of the generators. -/
theorem ofLinearMap_ne_zero [Module.Finite R M] {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) :
    ofLinearMap φ hφ ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Submodule.FG.exists_smul_mem_of_le_span R⁰ (F := K)
    (M := (⊤ : Submodule R N).map (TensorProduct.mk R K N 1))
    (Submodule.fg_range ((φ.restrictScalars R).comp (TensorProduct.mk R K M 1)))
    (by rw [← Submodule.baseChange_eq_span, Submodule.baseChange_top]; simp)
  have hmem : algebraMap R K r ∈ ofLinearMap φ hφ := (mem_ofLinearMap_iff hφ).2 fun x ↦ by
    obtain ⟨y, -, hy⟩ := h _ ⟨x, rfl⟩
    exact ⟨y, by simpa using hy.symm⟩
  intro h0
  rw [h0, mem_zero_iff] at hmem
  exact (IsLocalization.map_units K (⟨r, hr⟩ : R⁰)).ne_zero hmem

/-- Scaling a linear map by a nonzero scalar multiplies its fractional ideal by the inverse
principal ideal. -/
theorem ofLinearMap_smul {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) {a : K} (ha : a ≠ 0) :
    ofLinearMap (a • φ) (smul_ne_zero ha hφ) = spanSingleton R⁰ a⁻¹ * ofLinearMap φ hφ := by
  ext b
  rw [mem_ofLinearMap_iff, mem_singleton_mul]
  constructor
  · intro h
    exact ⟨a * b, (mem_ofLinearMap_iff hφ).2 fun x ↦ by simpa [smul_smul, mul_comm] using h x,
      (inv_mul_cancel_left₀ ha b).symm⟩
  · rintro ⟨c, hc, rfl⟩ x
    simpa [smul_smul, mul_right_comm, ha] using (mem_ofLinearMap_iff hφ).1 hc x

/-- The fractional ideal of `φ` contains `1` exactly when `φ` sends the image of `M` into the image
of `N`. -/
theorem one_le_ofLinearMap_iff {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) :
    1 ≤ ofLinearMap φ hφ ↔ ∀ x : M, ∃ y : N, φ (1 ⊗ₜ x) = 1 ⊗ₜ[R] y := by
  simp [FractionalIdeal.one_le, mem_ofLinearMap_iff]

/-- The fractional ideal of the map `K ⊗ R → K ⊗ N` that sends `1 ⊗ 1` to a nonzero section `t` of
a rank-one generic fibre is the fractional ideal of `t`. -/
theorem ofLinearMap_toSpanSingleton_comp_rid (hN : Module.finrank K (K ⊗[R] N) = 1)
    {t : K ⊗[R] N} (ht : t ≠ 0) :
    ofLinearMap (R := R) _ (LinearMap.toSpanSingleton_comp_rid_eq_zero_iff.not.2 ht) =
      ofSection hN ht := by
  ext a
  rw [mem_ofLinearMap_iff, mem_ofSection_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun ⟨y, hy⟩ r ↦ ⟨r • y, ?_⟩⟩
  simp [← hy, smul_comm a r]

/-- The fractional ideal of `φ` after localization at a submonoid `S` of `R`: a scalar `c` has a
multiple `s • c` with `s ∈ S` in the ideal of `φ` exactly when `c • φ` sends the image of `M` into
the localized image of `N`. -/
theorem mem_saturation_ofLinearMap_iff [Module.Finite R M] {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N}
    (hφ : φ ≠ 0) (S : Submonoid R) {c : K} :
    c ∈ Submodule.saturation S (ofLinearMap φ hφ : Submodule R K) ↔
      ∀ x : M, c • φ (1 ⊗ₜ x) ∈
        Submodule.saturation S (LinearMap.range (TensorProduct.mk R K N 1)) := by
  simp only [Submodule.mem_saturation_iff, mem_coeToSubmodule, mem_ofLinearMap_iff, smul_assoc]
  refine ⟨fun ⟨s, hs, h⟩ x ↦ ⟨s, hs, (h x).imp fun _ hy ↦ hy.symm⟩, fun h ↦ ?_⟩
  -- One `s ∈ S` serves all generators of `M`, hence all of `M`.
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose s hs y hy using h
  refine ⟨∏ x ∈ T, s x, S.prod_mem fun x _ ↦ hs x, fun x ↦ ?_⟩
  have hle : (⊤ : Submodule R M) ≤ (LinearMap.range (TensorProduct.mk R K N 1)).comap
      ((∏ x ∈ T, s x) • (c • φ).restrictScalars R ∘ₗ TensorProduct.mk R K M 1) := by
    rw [← hT, Submodule.span_le]
    intro z hz
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s hz
    exact ⟨r • y z, by simp [hr, hy, mul_comm (s z), mul_smul]⟩
  obtain ⟨w, hw⟩ := hle (Submodule.mem_top (x := x))
  exact ⟨w, by simpa using hw.symm⟩

/-- **The multiplicity of a prime in the fractional ideal of a linear map.** Let `v` be a height-one
prime of a Dedekind domain `R`, and let `M_v ⊆ K ⊗ M` and `N_v ⊆ K ⊗ N` be the local lattices at
`v`, the elements with a multiple by some `s ∉ v` in the image of `M` and of `N`. The multiplicity
of `v` in the fractional ideal of `φ` is at most `a` exactly when `φ(M_v) ⊆ v^{-a} N_v`. -/
theorem count_ofLinearMap_le_iff [IsDedekindDomain R] [Module.Finite R M]
    {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) (v : HeightOneSpectrum R) {a : ℤ} :
    count K v (ofLinearMap φ hφ) ≤ a ↔
      (Submodule.saturation v.asIdeal.primeCompl
        (LinearMap.range (TensorProduct.mk R K M 1))).map (φ.restrictScalars R) ≤
      (((v.asIdeal : FractionalIdeal R⁰ K) ^ (-a) : FractionalIdeal R⁰ K) : Submodule R K) •
        Submodule.saturation v.asIdeal.primeCompl
          (LinearMap.range (TensorProduct.mk R K N 1)) := by
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  -- Multiplication by `v ^ a` and by `v ^ (-a)` are inverse to each other on `R`-submodules.
  have hcancel (b : ℤ) (P : Submodule R (K ⊗[R] N)) :
      (((v.asIdeal : FractionalIdeal R⁰ K) ^ b : FractionalIdeal R⁰ K) : Submodule R K) •
        (((v.asIdeal : FractionalIdeal R⁰ K) ^ (-b) : FractionalIdeal R⁰ K) : Submodule R K) • P =
          P := by
    rw [← Submodule.smul_assoc, smul_eq_mul, ← coeToSubmodule_mul, ← zpow_add₀ hv, add_neg_cancel,
      zpow_zero, coeToSubmodule_one, Submodule.one_smul]
  rw [count_le_iff_zpow_le_saturation v (ofLinearMap_ne_zero hφ)]
  constructor
  · intro h
    rw [← hcancel (-a) (Submodule.map _ _), neg_neg]
    refine Submodule.smul_mono le_rfl (Submodule.smul_le.2 ?_)
    rintro c hc _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, x, hx⟩ := Submodule.mem_saturation_iff.1 hy
    refine Submodule.mem_saturation_of_smul_mem dvd_rfl hs ?_
    rw [smul_comm, ← map_smul, ← hx]
    exact (mem_saturation_ofLinearMap_iff hφ _).1 (h hc) x
  · intro h c hc
    refine (mem_saturation_ofLinearMap_iff hφ _).2 fun x ↦ ?_
    rw [← hcancel a (Submodule.saturation _ _)]
    exact Submodule.smul_mem_smul hc
      (h ⟨_, Submodule.mem_saturation_of_mem ⟨x, rfl⟩, rfl⟩)

end Target

/-- The product of the fractional ideals of `ψ` and `φ` lies in the fractional ideal of the
composite `ψ ∘ φ`. -/
theorem ofLinearMap_mul_ofLinearMap_le [Module.Finite R N] [Module.Finite R P]
    {ψ : K ⊗[R] N →ₗ[K] K ⊗[R] P} {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hψ : ψ ≠ 0) (hφ : φ ≠ 0)
    (hψφ : ψ ∘ₗ φ ≠ 0) :
    ofLinearMap ψ hψ * ofLinearMap φ hφ ≤ ofLinearMap (ψ ∘ₗ φ) hψφ := by
  refine FractionalIdeal.mul_le.2 fun b hb a ha ↦ (mem_ofLinearMap_iff hψφ).2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (mem_ofLinearMap_iff hφ).1 ha x
  obtain ⟨z, hz⟩ := (mem_ofLinearMap_iff hψ).1 hb y
  exact ⟨z, by rw [LinearMap.comp_apply, mul_smul, ← map_smul, hy, hz]⟩

end TauCeti.FractionalIdeal
